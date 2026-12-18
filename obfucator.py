import argparse
import ast
import binascii
import builtins
import hashlib
import keyword
import marshal
import os
import random
import secrets
import shutil
import subprocess
import sys
import time
import types
import zlib

# === PASTE KODE LU DI SINI ===
KODE = r"""
def sapa(nama):
    pesan = f"Halo, {nama}!"
    print(pesan)

sapa("Dunia")
"""

# === PENGATURAN DEFAULT ===
LAYERS = 2
RENAME = True
OBF_STRINGS = True
INT_OBF = True
DEAD_CODE = True
CONTROL_FLOW = True
ANTI_TAMPER = True
ANTI_DEBUG = True
POLY_LAYER = True
USE_BYTECODE = False
KEEP_NAMES = set()
USE_GUI = True
AUTO_SAVE = True
AUTO_SAVE_NAME = "hasil_obfuscate.py"

_STD_B64 = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/="
_MAX_DEAD_PER_SCRIPT = 12


class _NameGen:
    def __init__(self, rng, exclude, length=12, vary=False):
        self.rng = rng
        self.length = length
        self.vary = vary
        self.used = set(exclude)

    def next(self):
        while True:
            ln = self.rng.randint(10, 18) if self.vary else self.length
            name = self.rng.choice("IlO") + "".join(self.rng.choices("IlO01", k=ln - 1))
            if name not in self.used and not keyword.iskeyword(name):
                self.used.add(name)
                return name


def _collect_names(tree):
    names = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            names.add(node.id)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            names.add(node.name)
        elif isinstance(node, ast.arg):
            names.add(node.arg)
        elif isinstance(node, ast.alias):
            names.add(node.asname or node.name.split(".")[0])
        elif isinstance(node, ast.ExceptHandler) and node.name:
            names.add(node.name)
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            names.update(node.names)
        else:
            for attr in ("name", "rest"):
                val = getattr(node, attr, None)
                if isinstance(val, str):
                    names.add(val)
    return names


def _find_shadowed(tree, targets):
    shadowed = set()

    def _mark_target(t):
        if isinstance(t, ast.Name) and t.id in targets:
            shadowed.add(t.id)
        elif isinstance(t, (ast.Tuple, ast.List)):
            for e in t.elts:
                _mark_target(e)
        elif isinstance(t, ast.Starred):
            _mark_target(t.value)

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name in targets:
                shadowed.add(node.name)
        elif isinstance(node, ast.arg) and node.arg in targets:
            shadowed.add(node.arg)
        elif isinstance(node, ast.Assign):
            for t in node.targets:
                _mark_target(t)
        elif isinstance(node, (ast.AnnAssign, ast.AugAssign)):
            _mark_target(node.target)
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.comprehension)):
            _mark_target(node.target)
        elif isinstance(node, ast.NamedExpr):
            _mark_target(node.target)
        elif isinstance(node, ast.With):
            for item in node.items:
                if item.optional_vars is not None:
                    _mark_target(item.optional_vars)
        elif isinstance(node, ast.ExceptHandler) and node.name in targets:
            shadowed.add(node.name)
        elif isinstance(node, ast.Import):
            for a in node.names:
                nm = a.asname or a.name.split(".")[0]
                if nm in targets:
                    shadowed.add(nm)
        elif isinstance(node, ast.ImportFrom):
            for a in node.names:
                nm = a.asname or a.name
                if nm in targets:
                    shadowed.add(nm)
        elif isinstance(node, ast.MatchAs) and getattr(node, "name", None) in targets:
            shadowed.add(node.name)
    return shadowed


class _StripDocs(ast.NodeTransformer):
    @staticmethod
    def _clean(body):
        if (body and isinstance(body[0], ast.Expr)
                and isinstance(body[0].value, ast.Constant)
                and isinstance(body[0].value.value, str)):
            return body[1:] if len(body) > 1 else [ast.Pass()]
        return body

    def visit_Module(self, node):
        self.generic_visit(node)
        node.body = self._clean(node.body)
        return node

    def visit_FunctionDef(self, node):
        self.generic_visit(node)
        node.body = self._clean(node.body)
        return node

    def visit_AsyncFunctionDef(self, node):
        self.generic_visit(node)
        node.body = self._clean(node.body)
        return node

    def visit_ClassDef(self, node):
        self.generic_visit(node)
        node.body = self._clean(node.body)
        return node


class _Reserved(ast.NodeVisitor):
    _DYNAMIC_FUNCS = {"eval", "exec", "locals", "vars"}

    def __init__(self, extra_keep):
        self.keep = (
            set(dir(builtins)) | set(keyword.kwlist)
            | set(getattr(keyword, "softkwlist", ()))
            | {"self", "cls", "__name__", "__main__", "__file__", "__doc__",
               "__package__", "__spec__", "__all__", "__annotations__"}
            | set(extra_keep)
        )
        self.has_star_import = False
        self.has_dynamic_lookup = False

    def _keep_target(self, target):
        if isinstance(target, ast.Name):
            self.keep.add(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for elt in target.elts:
                self._keep_target(elt)
        elif isinstance(target, ast.Starred):
            self._keep_target(target.value)

    def _keep_type_params(self, node):
        for tp in getattr(node, "type_params", ()):
            name = getattr(tp, "name", None)
            if name:
                self.keep.add(name)

    def _check_all(self, targets, value):
        if not any(isinstance(t, ast.Name) and t.id == "__all__" for t in targets):
            return
        if isinstance(value, (ast.List, ast.Tuple, ast.Set)):
            for elt in value.elts:
                if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                    self.keep.add(elt.value)

    def visit_Assign(self, node):
        self._check_all(node.targets, node.value)
        self.generic_visit(node)

    def visit_AnnAssign(self, node):
        if node.value is not None:
            self._check_all([node.target], node.value)
        self.generic_visit(node)

    def visit_Call(self, node):
        if isinstance(node.func, ast.Name) and node.func.id in self._DYNAMIC_FUNCS:
            self.has_dynamic_lookup = True
        self.generic_visit(node)

    def visit_Import(self, node):
        for a in node.names:
            self.keep.add(a.asname or a.name.split(".")[0])
        self.generic_visit(node)

    def visit_ImportFrom(self, node):
        for a in node.names:
            if a.name == "*":
                self.has_star_import = True
            else:
                self.keep.add(a.asname or a.name)
        self.generic_visit(node)

    def visit_Attribute(self, node):
        self.keep.add(node.attr)
        self.generic_visit(node)

    def visit_keyword(self, node):
        if node.arg is not None:
            self.keep.add(node.arg)
        self.generic_visit(node)

    def visit_Global(self, node):
        self.keep.update(node.names)

    def visit_Nonlocal(self, node):
        self.keep.update(node.names)

    def visit_ExceptHandler(self, node):
        if node.name:
            self.keep.add(node.name)
        self.generic_visit(node)

    def visit_ClassDef(self, node):
        self._keep_type_params(node)
        for stmt in node.body:
            if isinstance(stmt, ast.Assign):
                for t in stmt.targets:
                    self._keep_target(t)
            elif isinstance(stmt, ast.AnnAssign):
                self._keep_target(stmt.target)
            elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                self.keep.add(stmt.name)
        self.generic_visit(node)

    def visit_FunctionDef(self, node):
        self._keep_type_params(node)
        self.generic_visit(node)

    def visit_AsyncFunctionDef(self, node):
        self._keep_type_params(node)
        self.generic_visit(node)

    def visit_MatchAs(self, node):
        name = getattr(node, "name", None)
        if name:
            self.keep.add(name)
        self.generic_visit(node)

    def visit_MatchStar(self, node):
        name = getattr(node, "name", None)
        if name:
            self.keep.add(name)
        self.generic_visit(node)

    def visit_MatchMapping(self, node):
        rest = getattr(node, "rest", None)
        if rest:
            self.keep.add(rest)
        self.generic_visit(node)

    def visit_MatchClass(self, node):
        self.keep.update(getattr(node, "kwd_attrs", ()))
        self.generic_visit(node)

    def visit_TypeAlias(self, node):
        self._keep_type_params(node)
        name_node = getattr(node, "name", None)
        if isinstance(name_node, ast.Name):
            self.keep.add(name_node.id)
        self.generic_visit(node)


class _Renamer(ast.NodeTransformer):
    def __init__(self, keep, gen):
        self.keep = keep
        self.gen = gen
        self.map = {}

    def _m(self, name):
        if name in self.keep or name == "_" or name.startswith("__"):
            return name
        if name not in self.map:
            new_name = self.gen.next()
            while new_name in self.keep:
                new_name = self.gen.next()
            self.map[name] = new_name
        return self.map[name]

    def visit_Name(self, node):
        node.id = self._m(node.id)
        return node

    def visit_FunctionDef(self, node):
        node.name = self._m(node.name)
        return self.generic_visit(node)

    def visit_AsyncFunctionDef(self, node):
        node.name = self._m(node.name)
        return self.generic_visit(node)

    def visit_ClassDef(self, node):
        node.name = self._m(node.name)
        return self.generic_visit(node)

    def visit_arg(self, node):
        node.arg = self._m(node.arg)
        return self.generic_visit(node)


class _DeadCode(ast.NodeTransformer):
    def __init__(self, rng, gen, max_count=_MAX_DEAD_PER_SCRIPT):
        self.rng = rng
        self.gen = gen
        self.remaining = max_count

    def _make_opaque_if(self):
        k = self.rng.randint(100, 999_999)
        mode = self.rng.randint(0, 2)
        if mode == 0:
            test = ast.Compare(
                left=ast.BinOp(
                    left=ast.BinOp(left=ast.Constant(k), op=ast.Mult(),
                        right=ast.BinOp(left=ast.Constant(k), op=ast.Add(), right=ast.Constant(1))),
                    op=ast.BitAnd(), right=ast.Constant(1)),
                ops=[ast.Eq()], comparators=[ast.Constant(1)])
        elif mode == 1:
            test = ast.Compare(
                left=ast.BinOp(left=ast.Constant(k), op=ast.BitXor(), right=ast.Constant(k)),
                ops=[ast.NotEq()], comparators=[ast.Constant(0)])
        else:
            test = ast.Compare(
                left=ast.BinOp(left=ast.Constant(k), op=ast.BitOr(), right=ast.Constant(1)),
                ops=[ast.Eq()], comparators=[ast.Constant(0)])
        v1, v2 = self.gen.next(), self.gen.next()
        a, b, c = self.rng.randint(10, 99_999), self.rng.randint(10, 99_999), self.rng.randint(2, 999)
        body = [
            ast.Assign(targets=[ast.Name(id=v1, ctx=ast.Store())],
                value=ast.BinOp(left=ast.Constant(a), op=ast.BitXor(), right=ast.Constant(b))),
            ast.Assign(targets=[ast.Name(id=v2, ctx=ast.Store())],
                value=ast.BinOp(
                    left=ast.BinOp(left=ast.Name(id=v1, ctx=ast.Load()), op=ast.Mult(), right=ast.Constant(c)),
                    op=ast.Add(), right=ast.Constant(self.rng.randint(1, 999)))),
        ]
        return ast.If(test=test, body=body, orelse=[])

    def _inject(self, body, skip_future=False):
        if self.remaining <= 0 or not body:
            return body
        start = 0
        if skip_future:
            while start < len(body):
                st = body[start]
                if isinstance(st, ast.ImportFrom) and st.module == "__future__":
                    start += 1
                else:
                    break
        if start <= len(body) and self.rng.random() < 0.65:
            pos = self.rng.randint(start, len(body))
            body.insert(pos, self._make_opaque_if())
            self.remaining -= 1
        return body

    def visit_Module(self, node):
        self.generic_visit(node)
        node.body = self._inject(node.body, skip_future=True)
        return node

    def visit_FunctionDef(self, node):
        self.generic_visit(node)
        node.body = self._inject(node.body)
        return node

    def visit_AsyncFunctionDef(self, node):
        self.generic_visit(node)
        node.body = self._inject(node.body)
        return node


def _cf_skip(body):
    stack = list(body)
    while stack:
        node = stack.pop()
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            continue
        if isinstance(node, (ast.Yield, ast.YieldFrom, ast.Global, ast.Nonlocal)):
            return True
        stack.extend(ast.iter_child_nodes(node))
    return False


class _ControlFlow(ast.NodeTransformer):
    def __init__(self, rng, gen, min_stmts=3):
        self.rng = rng
        self.gen = gen
        self.min_stmts = min_stmts
        self.count = 0

    def _flatten(self, node):
        body = node.body
        if len(body) < self.min_stmts or _cf_skip(body):
            return node
        state = self.gen.next()
        ids = self.rng.sample(range(1000, 10_000_000), len(body) + 1)
        exit_id = ids[-1]
        order = list(range(len(body)))
        self.rng.shuffle(order)
        branches = []
        for idx in order:
            nxt = ids[idx + 1] if idx + 1 < len(body) else exit_id
            block = [body[idx], ast.Assign(targets=[ast.Name(id=state, ctx=ast.Store())], value=ast.Constant(nxt))]
            branches.append((ids[idx], block))
        root = None
        for sid, block in reversed(branches):
            test = ast.Compare(left=ast.Name(id=state, ctx=ast.Load()), ops=[ast.Eq()], comparators=[ast.Constant(sid)])
            root = ast.If(test=test, body=block, orelse=[ast.Break()] if root is None else [root])
        init = ast.Assign(targets=[ast.Name(id=state, ctx=ast.Store())], value=ast.Constant(ids[0]))
        node.body = [init, ast.While(test=ast.Constant(True), body=[root], orelse=[])]
        self.count += 1
        return node

    def visit_FunctionDef(self, node):
        self.generic_visit(node)
        return self._flatten(node)

    def visit_AsyncFunctionDef(self, node):
        self.generic_visit(node)
        return self._flatten(node)


def _roll_encode(raw, rng):
    key = rng.randint(1, 255)
    step = rng.randint(1, 255)
    mul = rng.randint(3, 255) | 1
    out = bytearray(len(raw))
    st = key
    for i, b in enumerate(raw):
        c = b ^ ((st + i * step) & 255)
        out[i] = c
        st = (st * mul + c + step) & 255
    return bytes(out), key, step, mul


class _StrObf(ast.NodeTransformer):
    def __init__(self, dec_b_name, dec_s_name, rng, fstring_ok=True):
        self.dec_b_name = dec_b_name
        self.dec_s_name = dec_s_name
        self.rng = rng
        self.fstring_ok = fstring_ok
        self.skip = 0
        self.used_bytes = False
        self.used_str = False

    def _enc_bytes(self, raw):
        enc, key, step, mul = _roll_encode(raw, self.rng)
        self.used_bytes = True
        return ast.Call(func=ast.Name(id=self.dec_b_name, ctx=ast.Load()),
            args=[ast.Constant(enc), ast.Constant(key), ast.Constant(step), ast.Constant(mul)], keywords=[])

    def _enc_str(self, text):
        enc, key, step, mul = _roll_encode(text.encode("utf-8"), self.rng)
        self.used_str = True
        self.used_bytes = True
        return ast.Call(func=ast.Name(id=self.dec_s_name, ctx=ast.Load()),
            args=[ast.Constant(enc), ast.Constant(key), ast.Constant(step), ast.Constant(mul)], keywords=[])

    def visit_JoinedStr(self, node):
        if self.skip > 0 or not self.fstring_ok:
            for v in node.values:
                if isinstance(v, ast.FormattedValue):
                    v.value = self.visit(v.value)
            return node
        parts = []
        for v in node.values:
            if isinstance(v, ast.Constant) and isinstance(v.value, str):
                if v.value:
                    parts.append(self._enc_str(v.value))
            elif isinstance(v, ast.FormattedValue):
                expr = self.visit(v.value)
                if v.conversion == 115:
                    expr = ast.Call(func=ast.Name("str", ast.Load()), args=[expr], keywords=[])
                elif v.conversion == 114:
                    expr = ast.Call(func=ast.Name("repr", ast.Load()), args=[expr], keywords=[])
                elif v.conversion == 97:
                    expr = ast.Call(func=ast.Name("ascii", ast.Load()), args=[expr], keywords=[])
                if v.format_spec is not None:
                    spec_node = self.visit(v.format_spec)
                    expr = ast.Call(func=ast.Name("format", ast.Load()), args=[expr, spec_node], keywords=[])
                elif v.conversion == -1:
                    expr = ast.Call(func=ast.Name("str", ast.Load()), args=[expr], keywords=[])
                parts.append(expr)
        if not parts:
            return ast.Constant("")
        return ast.Call(func=ast.Attribute(value=ast.Constant(""), attr="join", ctx=ast.Load()),
            args=[ast.List(elts=parts, ctx=ast.Load())], keywords=[])

    def visit_TypeAlias(self, node):
        return node

    def visit_Match(self, node):
        node.subject = self.visit(node.subject)
        for case in node.cases:
            self.skip += 1
            case.pattern = self.visit(case.pattern)
            self.skip -= 1
            if case.guard is not None:
                case.guard = self.visit(case.guard)
            case.body = [self.visit(s) for s in case.body]
        return node

    def visit_AnnAssign(self, node):
        node.target = self.visit(node.target)
        if node.value is not None:
            node.value = self.visit(node.value)
        return node

    def visit_arg(self, node):
        return node

    def visit_FunctionDef(self, node):
        node.decorator_list = [self.visit(d) for d in node.decorator_list]
        node.args = self.visit(node.args)
        node.body = [self.visit(s) for s in node.body]
        return node

    def visit_AsyncFunctionDef(self, node):
        return self.visit_FunctionDef(node)

    def visit_Constant(self, node):
        if self.skip == 0:
            if isinstance(node.value, str) and node.value:
                return self._enc_str(node.value)
            if isinstance(node.value, bytes) and node.value:
                return self._enc_bytes(node.value)
        return node


class _IntObf(ast.NodeTransformer):
    def __init__(self, rng):
        self.rng = rng
        self.skip = 0

    def visit_JoinedStr(self, node):
        for v in node.values:
            if isinstance(v, ast.FormattedValue):
                v.value = self.visit(v.value)
        return node

    def visit_TypeAlias(self, node):
        return node

    def visit_Match(self, node):
        node.subject = self.visit(node.subject)
        for case in node.cases:
            self.skip += 1
            case.pattern = self.visit(case.pattern)
            self.skip -= 1
            if case.guard is not None:
                case.guard = self.visit(case.guard)
            case.body = [self.visit(s) for s in case.body]
        return node

    def visit_AnnAssign(self, node):
        node.target = self.visit(node.target)
        if node.value is not None:
            node.value = self.visit(node.value)
        return node

    def visit_arg(self, node):
        return node

    def visit_FunctionDef(self, node):
        node.decorator_list = [self.visit(d) for d in node.decorator_list]
        node.args = self.visit(node.args)
        node.body = [self.visit(s) for s in node.body]
        return node

    def visit_AsyncFunctionDef(self, node):
        return self.visit_FunctionDef(node)

    def visit_Constant(self, node):
        if self.skip == 0 and type(node.value) is int and abs(node.value) <= 1_000_000_000:
            val = node.value
            mask = self.rng.randint(100, 999_999)
            mode = self.rng.randint(0, 5)
            if mode == 0:
                return ast.BinOp(left=ast.Constant(val ^ mask), op=ast.BitXor(), right=ast.Constant(mask))
            if mode == 1:
                return ast.BinOp(left=ast.Constant(val + mask), op=ast.Sub(), right=ast.Constant(mask))
            if mode == 2:
                return ast.BinOp(left=ast.Constant(val - mask), op=ast.Add(), right=ast.Constant(mask))
            if mode == 3:
                a = mask if self.rng.random() < 0.5 else -mask
                b = val - a
                return ast.BinOp(
                    left=ast.BinOp(left=ast.Constant(a), op=ast.BitAnd(), right=ast.Constant(b)),
                    op=ast.Add(),
                    right=ast.BinOp(left=ast.Constant(a), op=ast.BitOr(), right=ast.Constant(b)))
            if mode == 4:
                a = mask if self.rng.random() < 0.5 else -mask
                b = val - a
                return ast.BinOp(
                    left=ast.BinOp(left=ast.Constant(a), op=ast.BitXor(), right=ast.Constant(b)),
                    op=ast.Add(),
                    right=ast.BinOp(left=ast.Constant(2), op=ast.Mult(),
                        right=ast.BinOp(left=ast.Constant(a), op=ast.BitAnd(), right=ast.Constant(b))))
            return ast.BinOp(
                left=ast.UnaryOp(op=ast.USub(), operand=ast.UnaryOp(op=ast.Invert(), operand=ast.Constant(val))),
                op=ast.Sub(), right=ast.Constant(1))
        return node


def _insert_after_future(tree, stmts):
    idx = 0
    while idx < len(tree.body):
        n = tree.body[idx]
        if isinstance(n, ast.ImportFrom) and n.module == "__future__":
            idx += 1
        else:
            break
    for offset, st in enumerate(stmts):
        tree.body.insert(idx + offset, st)


def _ctr_xor(data, key):
    n = len(data)
    out = bytearray(n)
    pos = 0
    ctr = 0
    while pos < n:
        end = pos + 32
        if end > n:
            end = n
        sz = end - pos
        blk = hashlib.sha256(key + ctr.to_bytes(4, "big")).digest()
        out[pos:end] = (int.from_bytes(data[pos:end], "big") ^ int.from_bytes(blk[:sz], "big")).to_bytes(sz, "big")
        pos = end
        ctr += 1
    return bytes(out)


def _code_fp(co):
    h = hashlib.sha256()
    h.update(co.co_code)
    for x in co.co_names:
        h.update(x.encode("utf-8"))
        h.update(b"\x00")
    for x in co.co_consts:
        if x is None:
            h.update(b"N")
        elif x.__class__ is bool:
            h.update(b"T" if x else b"F")
        elif x.__class__ is int:
            h.update(b"I")
            h.update(str(x).encode("ascii"))
        elif x.__class__ is bytes:
            h.update(b"B")
            h.update(x)
        elif x.__class__ is str:
            h.update(b"S")
            h.update(x.encode("utf-8"))
        elif x.__class__ is tuple:
            h.update(b"P")
            for y in x:
                h.update(str(y).encode("utf-8"))
                h.update(b"\x01")
        h.update(b"\x02")
    h.update(co.co_flags.to_bytes(4, "big"))
    for x in co.co_varnames:
        h.update(x.encode("utf-8"))
        h.update(b"\x00")
    for x in co.co_freevars:
        h.update(x.encode("utf-8"))
        h.update(b"\x00")
    for x in co.co_cellvars:
        h.update(x.encode("utf-8"))
        h.update(b"\x00")
    h.update(co.co_name.encode("utf-8"))
    h.update(b"\x00")
    h.update(co.co_argcount.to_bytes(2, "big"))
    h.update(co.co_posonlyargcount.to_bytes(2, "big"))
    h.update(co.co_kwonlyargcount.to_bytes(2, "big"))
    h.update(co.co_nlocals.to_bytes(2, "big"))
    return h.digest()


def _wrap_layer(payload, is_bytecode, rng, gen, anti_tamper=True, anti_debug=True, poly_layer=True):
    ver = sys.version_info[:2]
    n = gen.next

    v_fn = n()
    p_ct, p_salt, p_wkey, p_ver, p_alpha = n(), n(), n(), n(), n()
    v_bi, v_sy, v_zl, v_ba, v_hl, v_ms = n(), n(), n(), n(), n(), n()
    v_bt, v_ty, v_sh, v_fl, v_flm, v_mn, v_gt, v_ti = n(), n(), n(), n(), n(), n(), n(), n()
    v_co, v_fp, v_x, v_y, v_t = n(), n(), n(), n(), n()
    v_ct, v_sl, v_wk, v_hct, v_k2 = n(), n(), n(), n(), n()
    v_km_b, v_n, v_buf, v_pos, v_end, v_sz, v_ctr, v_blk, v_raw, v_exe = (
        n(), n(), n(), n(), n(), n(), n(), n(), n(), n())

    params = [p_ct, p_salt, p_wkey, p_ver]
    if poly_layer:
        params.append(p_alpha)

    fl_seed = rng.getrandbits(32) if poly_layer else 0
    bit_pool = rng.sample(range(32), 20) if poly_layer else list(range(20))
    bit_cursor = [0]

    def _next_bit():
        b = 1 << bit_pool[bit_cursor[0]]
        bit_cursor[0] += 1
        return hex(b) if poly_layer else str(b)

    check_blocks = []

    if anti_tamper:
        specs = [
            [f'        if {v_bi} is not {v_sy}.modules["builtins"] or {v_bi}.__name__ != "builtins":',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.exec.__class__ is not {v_bt} or {v_bi}.exec.__name__ != "exec" or {v_bi}.exec.__self__ is not {v_bi}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.compile.__class__ is not {v_bt} or {v_bi}.compile.__name__ != "compile" or {v_bi}.compile.__self__ is not {v_bi}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.getattr.__class__ is not {v_bt} or {v_bi}.getattr.__name__ != "getattr" or {v_bi}.getattr.__self__ is not {v_bi}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.globals.__class__ is not {v_bt} or {v_bi}.globals.__name__ != "globals" or {v_bi}.globals.__self__ is not {v_bi}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.__import__.__class__ is not {v_bt} or {v_bi}.__import__.__name__ != "__import__" or {v_bi}.__import__.__self__ is not {v_bi}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.len.__name__ != "len" or {v_bi}.len.__self__ is not {v_bi}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_zl}.__name__ != "zlib" or {v_zl}.decompress.__class__ is not {v_bt} or {v_zl}.decompress.__name__ != "decompress" or {v_zl}.decompress.__self__ is not {v_zl}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_ba}.__name__ != "binascii" or {v_ba}.a2b_base64.__class__ is not {v_bt} or {v_ba}.a2b_base64.__name__ != "a2b_base64" or {v_ba}.a2b_base64.__self__ is not {v_ba}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_ms}.__name__ != "marshal" or {v_ms}.loads.__class__ is not {v_bt} or {v_ms}.loads.__name__ != "loads" or {v_ms}.loads.__self__ is not {v_ms}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_sh}.__class__ is not {v_bt} or {v_sh}.__module__ not in ("_hashlib", "_sha2", "_sha256") or {v_sh}.__name__ not in ("openssl_sha256", "sha256"):',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_sy}.__name__ != "sys" or {v_sy}.gettrace.__class__ is not {v_bt} or {v_sy}.gettrace.__name__ != "gettrace" or {v_sy}.gettrace.__self__ is not {v_sy}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_sy}.getprofile.__class__ is not {v_bt} or {v_sy}.getprofile.__name__ != "getprofile" or {v_sy}.getprofile.__self__ is not {v_sy}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.bytes.__class__ is not {v_ty} or {v_bi}.bytes.__name__ != "bytes" or {v_bi}.bytes.maketrans.__class__ is not {v_bt}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.bytearray.__class__ is not {v_ty} or {v_bi}.bytearray.__name__ != "bytearray" or {v_bi}.int.__class__ is not {v_ty} or {v_bi}.int.__name__ != "int" or {v_bi}.int.from_bytes.__class__ is not {v_bt}:',
             f"            {v_fl} |= {_next_bit()}"],
            [f'        if {v_bi}.str.__class__ is not {v_ty} or {v_bi}.str.__name__ != "str" or {v_bi}.bool.__class__ is not {v_ty} or {v_bi}.bool.__name__ != "bool" or {v_bi}.tuple.__class__ is not {v_ty} or {v_bi}.tuple.__name__ != "tuple":',
             f"            {v_fl} |= {_next_bit()}"],
        ]
        check_blocks.extend(specs)

    if anti_debug:
        b_hook = _next_bit()
        b_active = _next_bit()
        check_blocks.extend([
            [f"        if {v_sy}.gettrace() is not None:",
             f"            {v_fl} |= {_next_bit()}"],
            [f"        if {v_sy}.getprofile() is not None:",
             f"            {v_fl} |= {_next_bit()}"],
            [f'        {v_mn} = {v_bi}.getattr({v_sy}, "monitoring", None)',
             f"        if {v_mn} is not None:",
             f'            {v_gt} = {v_bi}.getattr({v_mn}, "get_tool", None)',
             f'            if {v_gt}.__class__ is not {v_bt} or {v_gt}.__name__ != "get_tool":',
             f"                {v_fl} |= {b_hook}",
             "            else:",
             f"                for {v_ti} in (0, 1, 2):",
             f"                    if {v_gt}({v_ti}) is not None:",
             f"                        {v_fl} |= {b_active}"],
        ])

    if poly_layer:
        rng.shuffle(check_blocks)

    lines = [
        f"def {v_fn}({', '.join(params)}):",
        f"    import builtins as {v_bi}, sys as {v_sy}, zlib as {v_zl}, binascii as {v_ba}, hashlib as {v_hl}, marshal as {v_ms}",
    ]

    if anti_tamper or is_bytecode:
        lines.extend([
            f"    if {v_sy}.version_info[:2] != {p_ver}:",
            f'        raise {v_bi}.RuntimeError("Python version mismatch")',
        ])

    lines.extend([
        "    try:",
        f"        {v_bt} = {v_bi}.len.__class__",
        f"        {v_ty} = (0).__class__.__class__",
        f"        {v_sh} = {v_hl}.sha256",
        f"        {v_fl} = 0",
    ])

    for blk in check_blocks:
        lines.extend(blk)

    if anti_tamper:
        lines.extend([
            f"        {v_co} = {v_fn}.__code__",
            f"        {v_fp} = {v_sh}()",
            f"        {v_fp}.update({v_co}.co_code)",
            f"        for {v_x} in {v_co}.co_names:",
            f'            {v_fp}.update({v_x}.encode("utf-8"))',
            f'            {v_fp}.update(b"\\x00")',
            f"        for {v_x} in {v_co}.co_consts:",
            f"            if {v_x} is None:",
            f'                {v_fp}.update(b"N")',
            f"            elif {v_x}.__class__ is {v_bi}.bool:",
            f'                {v_fp}.update(b"T" if {v_x} else b"F")',
            f"            elif {v_x}.__class__ is {v_bi}.int:",
            f'                {v_fp}.update(b"I")',
            f'                {v_fp}.update({v_bi}.str({v_x}).encode("ascii"))',
            f"            elif {v_x}.__class__ is {v_bi}.bytes:",
            f'                {v_fp}.update(b"B")',
            f'                {v_fp}.update({v_x})',
            f"            elif {v_x}.__class__ is {v_bi}.str:",
            f'                {v_fp}.update(b"S")',
            f'                {v_fp}.update({v_x}.encode("utf-8"))',
            f"            elif {v_x}.__class__ is {v_bi}.tuple:",
            f'                {v_fp}.update(b"P")',
            f"                for {v_y} in {v_x}:",
            f'                    {v_fp}.update({v_bi}.str({v_y}).encode("utf-8"))',
            f'                    {v_fp}.update(b"\\x01")',
            f'            {v_fp}.update(b"\\x02")',
            f'        {v_fp}.update({v_co}.co_flags.to_bytes(4, "big"))',
            f"        for {v_x} in {v_co}.co_varnames:",
            f'            {v_fp}.update({v_x}.encode("utf-8"))',
            f'            {v_fp}.update(b"\\x00")',
            f"        for {v_x} in {v_co}.co_freevars:",
            f'            {v_fp}.update({v_x}.encode("utf-8"))',
            f'            {v_fp}.update(b"\\x00")',
            f"        for {v_x} in {v_co}.co_cellvars:",
            f'            {v_fp}.update({v_x}.encode("utf-8"))',
            f'            {v_fp}.update(b"\\x00")',
            f'        {v_fp}.update({v_co}.co_name.encode("utf-8"))',
            f'        {v_fp}.update(b"\\x00")',
            f'        {v_fp}.update({v_co}.co_argcount.to_bytes(2, "big"))',
            f'        {v_fp}.update({v_co}.co_posonlyargcount.to_bytes(2, "big"))',
            f'        {v_fp}.update({v_co}.co_kwonlyargcount.to_bytes(2, "big"))',
            f'        {v_fp}.update({v_co}.co_nlocals.to_bytes(2, "big"))',
            f"        {v_fp} = {v_fp}.digest()",
        ])
    else:
        lines.append(f'        {v_fp} = b""')

    comp = zlib.compress(payload, level=9)
    k_master = bytes(rng.getrandbits(8) for _ in range(32))
    salt = bytes(rng.getrandbits(8) for _ in range(16))
    ct = _ctr_xor(comp, k_master)

    raw_b64 = binascii.b2a_base64(ct, newline=False)
    perm = None
    rot = 0
    b64_mode = 0
    if poly_layer:
        alpha = list(_STD_B64)
        rng.shuffle(alpha)
        perm = bytes(alpha)
        raw_b64 = raw_b64.translate(bytes.maketrans(_STD_B64, perm))
        b64_mode = rng.randint(0, 1)
        if b64_mode == 0:
            enc_b64 = raw_b64[::-1]
        else:
            rot = rng.randint(1, len(raw_b64) - 1) if len(raw_b64) > 2 else 0
            enc_b64 = raw_b64[rot:] + raw_b64[:rot]
        if b64_mode == 0:
            lines.append(f"        {v_t} = {p_ct}[::-1]")
        elif rot > 0:
            lines.append(f"        {v_t} = {p_ct}[-{rot}:] + {p_ct}[:-{rot}]")
        else:
            lines.append(f"        {v_t} = {p_ct}")
        lines.append(
            f"        {v_ct} = {v_ba}.a2b_base64({v_t}.translate({v_bi}.bytes.maketrans({p_alpha}, {_STD_B64!r})))")
    else:
        enc_b64 = raw_b64[::-1]
        lines.append(f"        {v_ct} = {v_ba}.a2b_base64({p_ct}[::-1])")

    load_expr = f"{v_ms}.loads({v_raw})" if is_bytecode else f'{v_bi}.compile({v_raw}, "<obf>", "exec")'
    fl_seed_lit = hex(fl_seed) if poly_layer else str(fl_seed)

    lines.extend([
        f"        {v_sl} = {v_ba}.a2b_base64({p_salt})",
        f"        {v_wk} = {v_ba}.a2b_base64({p_wkey})",
        f"        {v_hct} = {v_sh}({v_ct}).digest()",
        f"        {v_flm} = {v_fl} ^ {fl_seed_lit}",
        f'        {v_k2} = {v_sh}({v_sl} + {v_hct} + {v_fp} + {v_flm}.to_bytes(4, "big")).digest()',
        f'        {v_km_b} = ({v_bi}.int.from_bytes({v_wk}, "big") ^ {v_bi}.int.from_bytes({v_k2}, "big")).to_bytes(32, "big")',
        f"        {v_n} = {v_bi}.len({v_ct})",
        f"        {v_buf} = {v_bi}.bytearray({v_n})",
        f"        {v_pos} = 0",
        f"        {v_ctr} = 0",
        f"        while {v_pos} < {v_n}:",
        f"            {v_end} = {v_pos} + 32",
        f"            if {v_end} > {v_n}:",
        f"                {v_end} = {v_n}",
        f"            {v_sz} = {v_end} - {v_pos}",
        f'            {v_blk} = {v_sh}({v_km_b} + {v_ctr}.to_bytes(4, "big")).digest()',
        f'            {v_buf}[{v_pos}:{v_end}] = ({v_bi}.int.from_bytes({v_ct}[{v_pos}:{v_end}], "big") ^ {v_bi}.int.from_bytes({v_blk}[:{v_sz}], "big")).to_bytes({v_sz}, "big")',
        f"            {v_pos} = {v_end}",
        f"            {v_ctr} += 1",
        f"        {v_raw} = {v_zl}.decompress({v_buf})",
        f"        {v_buf}[:] = {v_bi}.bytes({v_n})",
        f"        {v_exe} = {load_expr}",
        f"        {v_raw} = None",
        f"        {v_km_b} = None",
        f"        {v_k2} = None",
        f"        {v_ct} = None",
        f"        {v_fp} = None",
        f"        {v_hct} = None",
        f"        {v_wk} = None",
        f"        {v_sl} = None",
    ])

    if anti_debug:
        lines.extend([
            f"        if {v_sy}.gettrace() is not None or {v_sy}.getprofile() is not None:",
            f'            raise {v_bi}.RuntimeError("Integrity check failed")',
            f"        if {v_mn} is not None and {v_gt}.__class__ is {v_bt}:",
            f"            for {v_ti} in (0, 1, 2):",
            f"                if {v_gt}({v_ti}) is not None:",
            f'                    raise {v_bi}.RuntimeError("Integrity check failed")',
        ])

    lines.extend([
        f"    except {v_bi}.Exception:",
        f'        raise {v_bi}.RuntimeError("Integrity check failed") from None',
        f"    {v_bi}.exec({v_exe}, {v_bi}.globals())",
    ])

    fn_src = "\n".join(lines) + "\n"

    if anti_tamper:
        mod_co = compile(fn_src, "<x>", "exec")
        fn_co = next(c for c in mod_co.co_consts if isinstance(c, types.CodeType) and c.co_name == v_fn)
        fp_digest = _code_fp(fn_co)
    else:
        fp_digest = b""

    h_ct = hashlib.sha256(ct).digest()
    k2 = hashlib.sha256(salt + h_ct + fp_digest + fl_seed.to_bytes(4, "big")).digest()
    wrapped_key = bytes(a ^ b for a, b in zip(k_master, k2))

    sl_b64 = binascii.b2a_base64(salt, newline=False).decode("ascii")
    wk_b64 = binascii.b2a_base64(wrapped_key, newline=False).decode("ascii")
    chunk_sz = rng.randint(52, 88) if poly_layer else 76
    chunks = ",\n        ".join(repr(enc_b64[i:i + chunk_sz]) for i in range(0, len(enc_b64), chunk_sz))

    extra_arg = f"    {perm!r},\n" if poly_layer else ""
    return (
        f"{fn_src}"
        f"{v_fn}(\n"
        f'    b"".join([\n'
        f"        {chunks}\n"
        f"    ]),\n"
        f"    {sl_b64!r},\n"
        f"    {wk_b64!r},\n"
        f"    {ver!r},\n"
        f"{extra_arg}"
        f")\n"
        f"del {v_fn}\n"
    )


def obfuscate_ex(
    source, layers=2, rename=True, obf_strings=True, int_obf=True, dead_code=True,
    control_flow=CONTROL_FLOW, anti_tamper=True, anti_debug=True, poly_layer=True,
    use_bytecode=False, keep_names=(), seed=None,
):
    if layers < 1:
        raise ValueError("LAYERS minimal 1.")

    t0 = time.perf_counter()
    rng = random.Random(seed) if seed is not None else secrets.SystemRandom()
    warnings = []

    tree = ast.parse(source)
    exclude = _collect_names(tree) | {x for x in keep_names if x}
    gen = _NameGen(rng, exclude, vary=poly_layer)
    tree = _StripDocs().visit(tree)

    if rename:
        res = _Reserved(keep_names)
        res.visit(tree)
        if res.has_star_import:
            warnings.append("star import terdeteksi (rename dilewati)")
        elif res.has_dynamic_lookup:
            warnings.append("eval/exec/locals/vars terdeteksi (rename dilewati)")
        else:
            tree = _Renamer(res.keep, gen).visit(tree)

    if dead_code:
        tree = _DeadCode(rng, gen).visit(tree)

    cf_count = 0
    if control_flow:
        cf = _ControlFlow(rng, gen)
        tree = cf.visit(tree)
        cf_count = cf.count

    if obf_strings:
        core_shadow = _find_shadowed(tree, {"bytes", "bytearray", "enumerate", "len"})
        if core_shadow:
            warnings.append(f"builtin {', '.join(sorted(core_shadow))} di-shadow (string obf dilewati)")
        else:
            f_shadow = _find_shadowed(tree, {"str", "repr", "ascii", "format"})
            if f_shadow:
                warnings.append("str/format di-shadow (literal f-string dilewati)")
            dec_b_name = gen.next()
            dec_s_name = gen.next()
            so = _StrObf(dec_b_name, dec_s_name, rng, fstring_ok=not f_shadow)
            tree = so.visit(tree)
            helper_stmts = []
            if so.used_bytes:
                pd, pk, ps, pm, po, pst, pi, pc = (gen.next() for _ in range(8))
                dec_b_src = (
                    f"def {dec_b_name}({pd}, {pk}, {ps}, {pm}):\n"
                    f"    {po} = bytearray(len({pd}))\n"
                    f"    {pst} = {pk}\n"
                    f"    for {pi}, {pc} in enumerate({pd}):\n"
                    f"        {po}[{pi}] = {pc} ^ (({pst} + {pi} * {ps}) & 255)\n"
                    f"        {pst} = ({pst} * {pm} + {pc} + {ps}) & 255\n"
                    f"    return bytes({po})\n"
                )
                helper_stmts.append(ast.parse(dec_b_src).body[0])
            if so.used_str:
                pd, pk, ps, pm = (gen.next() for _ in range(4))
                dec_s_src = (
                    f"def {dec_s_name}({pd}, {pk}, {ps}, {pm}):\n"
                    f'    return {dec_b_name}({pd}, {pk}, {ps}, {pm}).decode("utf-8")\n'
                )
                helper_stmts.append(ast.parse(dec_s_src).body[0])
            if helper_stmts:
                _insert_after_future(tree, helper_stmts)

    if int_obf:
        tree = _IntObf(rng).visit(tree)

    ast.fix_missing_locations(tree)
    code = ast.unparse(tree)
    payload = marshal.dumps(compile(code, "<obf>", "exec")) if use_bytecode else code.encode("utf-8")

    out = ""
    for idx in range(layers):
        cur = payload if idx == 0 else out.encode("utf-8")
        out = _wrap_layer(cur, use_bytecode and idx == 0, rng, gen,
            anti_tamper=anti_tamper, anti_debug=anti_debug, poly_layer=poly_layer)

    ast.parse(out)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    info = {
        "in_bytes": len(source.encode("utf-8")),
        "out_bytes": len(out.encode("utf-8")),
        "layers": layers,
        "elapsed_ms": elapsed_ms,
        "warnings": warnings,
        "control_flow": cf_count,
    }
    return out, info


def obfuscate(
    source, layers=2, rename=True, obf_strings=True, int_obf=True, dead_code=True,
    control_flow=CONTROL_FLOW, anti_tamper=True, anti_debug=True, poly_layer=True,
    use_bytecode=False, keep_names=(), seed=None,
):
    out, _ = obfuscate_ex(
        source, layers=layers, rename=rename, obf_strings=obf_strings, int_obf=int_obf,
        dead_code=dead_code, control_flow=control_flow, anti_tamper=anti_tamper,
        anti_debug=anti_debug, poly_layer=poly_layer, use_bytecode=use_bytecode,
        keep_names=keep_names, seed=seed,
    )
    return out


def _sys_copy(text):
    candidates = [
        ["termux-clipboard-set"], ["clip"], ["pbcopy"],
        ["wl-copy"], ["xclip", "-selection", "clipboard"], ["xsel", "--clipboard", "--input"],
    ]
    for cmd in candidates:
        if shutil.which(cmd[0]):
            try:
                subprocess.run(cmd, input=text.encode("utf-8"), check=True,
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=5)
                return True, cmd[0]
            except Exception:
                continue
    return False, None


def _auto_save(text):
    if not AUTO_SAVE:
        return None
    try:
        base = os.path.dirname(os.path.abspath(globals().get("__file__", os.getcwd())))
        path = os.path.join(base, AUTO_SAVE_NAME)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(text)
        return path
    except Exception:
        return None


def _run_gui(tk, root, initial_src):
    from tkinter import filedialog

    bg = "#0f172a"; panel = "#1e293b"; fg = "#e2e8f0"; muted = "#94a3b8"
    accent = "#2563eb"; ok_green = "#059669"

    root.title("Python Obfuscator + Control Flow")
    root.configure(bg=bg)
    sw = root.winfo_screenwidth(); sh = root.winfo_screenheight()
    if sw > 0 and sh > 0 and (sw <= 800 or sh > sw):
        w = max(240, sw); h = max(320, min(sh - 80, int(sh * 0.88)))
        root.geometry(f"{w}x{h}+0+0")
    else:
        root.geometry("780x720")
    root.minsize(1, 1)
    root.resizable(True, True)
    root.grid_columnconfigure(0, weight=1)
    root.grid_rowconfigure(0, weight=0)
    root.grid_rowconfigure(1, weight=1)
    root.grid_rowconfigure(2, weight=1)
    root.grid_rowconfigure(3, weight=0)

    state = {"out": "", "after_id": None}
    layers_var = tk.IntVar(value=max(1, LAYERS))
    seed_var = tk.StringVar(value="")
    rename_var = tk.BooleanVar(value=RENAME)
    str_var = tk.BooleanVar(value=OBF_STRINGS)
    int_var = tk.BooleanVar(value=INT_OBF)
    dead_var = tk.BooleanVar(value=DEAD_CODE)
    cf_var = tk.BooleanVar(value=CONTROL_FLOW)
    tamper_var = tk.BooleanVar(value=ANTI_TAMPER)
    debug_var = tk.BooleanVar(value=ANTI_DEBUG)
    poly_var = tk.BooleanVar(value=POLY_LAYER)
    bc_var = tk.BooleanVar(value=USE_BYTECODE)
    keep_var = tk.StringVar(value=",".join(sorted(KEEP_NAMES)))
    status_var = tk.StringVar(value="Siap.")

    top = tk.Frame(root, bg=bg, padx=6, pady=6)
    top.grid(row=0, column=0, sticky="ew")
    top.grid_columnconfigure(0, weight=1)
    tk.Label(top, text="Python Obfuscator", bg=bg, fg=fg, anchor="w",
        font=("TkDefaultFont", 11, "bold")).grid(row=0, column=0, sticky="w")

    opts = tk.Frame(top, bg=bg)
    opts.grid(row=1, column=0, sticky="ew", pady=(4, 0))
    opts.grid_columnconfigure(0, weight=1, uniform="opt")
    opts.grid_columnconfigure(1, weight=1, uniform="opt")

    layers_box = tk.Frame(opts, bg=bg)
    layers_box.grid(row=0, column=0, sticky="w", pady=(0, 2))
    tk.Label(layers_box, text="Layers:", bg=bg, fg=muted).pack(side="left")
    tk.Spinbox(layers_box, from_=1, to=5, width=3, textvariable=layers_var,
        bg=panel, fg=fg, insertbackground=fg, relief="flat",
        highlightthickness=1, highlightbackground="#334155").pack(side="left", padx=(4, 0))

    seed_box = tk.Frame(opts, bg=bg)
    seed_box.grid(row=0, column=1, sticky="w", pady=(0, 2))
    tk.Label(seed_box, text="Seed:", bg=bg, fg=muted).pack(side="left")
    tk.Entry(seed_box, width=8, textvariable=seed_var, bg=panel, fg=fg,
        insertbackground=fg, relief="flat", highlightthickness=1,
        highlightbackground="#334155").pack(side="left", padx=(4, 0))

    checks = [
        ("Rename", rename_var, 1, 0), ("Strings+", str_var, 1, 1),
        ("Ints (MBA)", int_var, 2, 0), ("Dead Code", dead_var, 2, 1),
        ("Control Flow", cf_var, 3, 0), ("Anti-Tamper", tamper_var, 3, 1),
        ("Anti-Debug", debug_var, 4, 0), ("Bytecode", bc_var, 4, 1),
        ("Poly Layer", poly_var, 5, 0),
    ]
    for label, var, r, c in checks:
        tk.Checkbutton(opts, text=label, variable=var, bg=bg, fg=fg,
            selectcolor=panel, activebackground=bg, activeforeground=fg,
            highlightthickness=0, bd=0, padx=2, pady=1, anchor="w").grid(row=r, column=c, sticky="w")

    keep_row = tk.Frame(top, bg=bg)
    keep_row.grid(row=2, column=0, sticky="ew", pady=(4, 0))
    keep_row.grid_columnconfigure(1, weight=1)
    tk.Label(keep_row, text="Keep:", bg=bg, fg=muted).grid(row=0, column=0, sticky="w")
    tk.Entry(keep_row, width=1, textvariable=keep_var, bg=panel, fg=fg,
        insertbackground=fg, relief="flat", highlightthickness=1,
        highlightbackground="#334155").grid(row=0, column=1, sticky="ew", padx=(6, 0))

    in_sec = tk.Frame(root, bg=bg, padx=6)
    in_sec.grid(row=1, column=0, sticky="nsew", pady=(2, 4))
    in_sec.grid_columnconfigure(0, weight=1)
    in_sec.grid_rowconfigure(1, weight=1)
    tk.Label(in_sec, text="Kode Asli", bg=bg, fg=muted, anchor="w").grid(row=0, column=0, sticky="w")
    in_frame = tk.Frame(in_sec, bg=panel)
    in_frame.grid(row=1, column=0, sticky="nsew", pady=(2, 0))
    in_frame.grid_rowconfigure(0, weight=1)
    in_frame.grid_columnconfigure(0, weight=1)
    in_vscroll = tk.Scrollbar(in_frame, orient="vertical")
    in_hscroll = tk.Scrollbar(in_frame, orient="horizontal")
    in_box = tk.Text(in_frame, width=1, height=6, wrap="none", bg=panel, fg=fg,
        insertbackground=fg, relief="flat", font=("TkFixedFont", 9),
        yscrollcommand=in_vscroll.set, xscrollcommand=in_hscroll.set)
    in_box.tag_configure("err_line", background="#7f1d1d", foreground="#fecaca")
    in_vscroll.config(command=in_box.yview)
    in_hscroll.config(command=in_box.xview)
    in_box.grid(row=0, column=0, sticky="nsew")
    in_vscroll.grid(row=0, column=1, sticky="ns")
    in_hscroll.grid(row=1, column=0, sticky="ew")

    out_sec = tk.Frame(root, bg=bg, padx=6)
    out_sec.grid(row=2, column=0, sticky="nsew", pady=(2, 4))
    out_sec.grid_columnconfigure(0, weight=1)
    out_sec.grid_rowconfigure(1, weight=1)
    tk.Label(out_sec, text="Hasil Obfuscate", bg=bg, fg=muted, anchor="w").grid(row=0, column=0, sticky="w")
    out_frame = tk.Frame(out_sec, bg=panel)
    out_frame.grid(row=1, column=0, sticky="nsew", pady=(2, 0))
    out_frame.grid_rowconfigure(0, weight=1)
    out_frame.grid_columnconfigure(0, weight=1)
    out_vscroll = tk.Scrollbar(out_frame, orient="vertical")
    out_box = tk.Text(out_frame, width=1, height=8, wrap="char", bg=panel, fg="#86efac",
        insertbackground=fg, relief="flat", font=("TkFixedFont", 9),
        yscrollcommand=out_vscroll.set, state="disabled")
    out_vscroll.config(command=out_box.yview)
    out_box.grid(row=0, column=0, sticky="nsew")
    out_vscroll.grid(row=0, column=1, sticky="ns")

    bottom = tk.Frame(root, bg=bg, padx=6, pady=6)
    bottom.grid(row=3, column=0, sticky="ew")
    bottom.grid_columnconfigure(0, weight=1)

    def set_output(text):
        out_box.config(state="normal")
        out_box.delete("1.0", "end")
        out_box.insert("1.0", text)
        out_box.config(state="disabled")

    def clear_err_tag():
        in_box.tag_remove("err_line", "1.0", "end")

    def reset_copy_btn():
        try:
            btn_copy.config(text="Copy Hasil", bg=accent)
        except tk.TclError:
            pass

    def do_obfuscate():
        clear_err_tag()
        src = in_box.get("1.0", "end-1c")
        if not src.strip():
            state["out"] = ""
            set_output("")
            status_var.set("Kode input masih kosong.")
            return
        try:
            n_layers = max(1, int(layers_var.get()))
        except (ValueError, tk.TclError):
            status_var.set("Layers harus angka minimal 1.")
            return
        seed_raw = seed_var.get().strip()
        seed_val = None
        if seed_raw:
            try:
                seed_val = int(seed_raw)
            except ValueError:
                seed_val = seed_raw
        keep = {x.strip() for x in keep_var.get().split(",") if x.strip()}
        try:
            res, info = obfuscate_ex(
                src, layers=n_layers, rename=rename_var.get(), obf_strings=str_var.get(),
                int_obf=int_var.get(), dead_code=dead_var.get(), control_flow=cf_var.get(),
                anti_tamper=tamper_var.get(), anti_debug=debug_var.get(),
                poly_layer=poly_var.get(), use_bytecode=bc_var.get(),
                keep_names=keep, seed=seed_val,
            )
        except SyntaxError as exc:
            ln = exc.lineno
            if ln:
                in_box.tag_add("err_line", f"{ln}.0", f"{ln}.end+1c")
                in_box.see(f"{ln}.0")
            status_var.set(f"SyntaxError baris {ln or '?'}: {exc.msg}")
            return
        except Exception as exc:
            status_var.set(f"Gagal: {exc}")
            return
        state["out"] = res
        set_output(res)
        msg = (f"Selesai ({info['in_bytes']} -> {info['out_bytes']} B, "
               f"{info['layers']} layer, {info['elapsed_ms']:.1f} ms, cf={info['control_flow']}).")
        if info["warnings"]:
            msg += " | Info: " + "; ".join(info["warnings"])
        saved = _auto_save(res)
        if saved:
            msg += f" | Auto-save: {os.path.basename(saved)}"
        status_var.set(msg)

    def do_paste():
        try:
            clip = root.clipboard_get()
        except tk.TclError:
            status_var.set("Clipboard kosong atau tidak bisa dibaca.")
            return
        in_box.delete("1.0", "end")
        in_box.insert("1.0", clip)
        do_obfuscate()

    def do_copy():
        if not state["out"]:
            status_var.set("Belum ada hasil untuk di-copy.")
            return
        copied = False
        try:
            root.clipboard_clear()
            root.clipboard_append(state["out"])
            root.update()
            copied = True
        except tk.TclError:
            pass
        if shutil.which("termux-clipboard-set"):
            ok, _ = _sys_copy(state["out"])
            copied = copied or ok
        elif not copied:
            copied, _ = _sys_copy(state["out"])
        if copied:
            btn_copy.config(text="Tersalin!", bg=ok_green)
            status_var.set(f"Berhasil di-copy ({len(state['out'].encode('utf-8'))} B).")
            if state["after_id"]:
                try:
                    root.after_cancel(state["after_id"])
                except tk.TclError:
                    pass
            state["after_id"] = root.after(1500, reset_copy_btn)
        else:
            status_var.set("Gagal copy otomatis — select teks hasil secara manual.")

    def do_open_file():
        try:
            path = filedialog.askopenfilename(title="Pilih file Python",
                filetypes=[("Python files", "*.py"), ("All files", "*.*")])
            if not path:
                return
            with open(path, "r", encoding="utf-8") as fh:
                content = fh.read()
        except Exception as exc:
            status_var.set(f"Gagal buka file: {exc}")
            return
        in_box.delete("1.0", "end")
        in_box.insert("1.0", content)
        do_obfuscate()

    def do_save_file():
        if not state["out"]:
            status_var.set("Belum ada hasil untuk disimpan.")
            return
        try:
            path = filedialog.asksaveasfilename(title="Simpan hasil obfuscate",
                defaultextension=".py", filetypes=[("Python files", "*.py"), ("All files", "*.*")])
            if not path:
                return
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(state["out"])
        except Exception as exc:
            status_var.set(f"Gagal simpan file: {exc}")
            return
        status_var.set(f"Tersimpan ke {path}.")

    def do_clear():
        clear_err_tag()
        in_box.delete("1.0", "end")
        state["out"] = ""
        set_output("")
        status_var.set("Dibersihkan.")

    btn_row = tk.Frame(bottom, bg=bg)
    btn_row.grid(row=0, column=0, sticky="ew")
    for col in range(3):
        btn_row.grid_columnconfigure(col, weight=1, uniform="btn")

    tk.Button(btn_row, text="Obfuscate", width=1, command=do_obfuscate,
        bg="#334155", fg=fg, activebackground="#475569", activeforeground=fg,
        font=("TkDefaultFont", 9), relief="flat", padx=2, pady=7).grid(
        row=0, column=0, sticky="ew", padx=(0, 3), pady=(0, 4))
    tk.Button(btn_row, text="Paste & Obf", width=1, command=do_paste,
        bg="#334155", fg=fg, activebackground="#475569", activeforeground=fg,
        font=("TkDefaultFont", 9), relief="flat", padx=2, pady=7).grid(
        row=0, column=1, sticky="ew", padx=3, pady=(0, 4))
    btn_copy = tk.Button(btn_row, text="Copy Hasil", width=1, command=do_copy,
        bg=accent, fg="#ffffff", activebackground="#1d4ed8", activeforeground="#ffffff",
        font=("TkDefaultFont", 9, "bold"), relief="flat", padx=2, pady=7)
    btn_copy.grid(row=0, column=2, sticky="ew", padx=(3, 0), pady=(0, 4))
    tk.Button(btn_row, text="Buka .py", width=1, command=do_open_file,
        bg="#1e293b", fg=fg, activebackground="#334155", activeforeground=fg,
        font=("TkDefaultFont", 9), relief="flat", padx=2, pady=5).grid(
        row=1, column=0, sticky="ew", padx=(0, 3))
    tk.Button(btn_row, text="Simpan .py", width=1, command=do_save_file,
        bg="#1e293b", fg=fg, activebackground="#334155", activeforeground=fg,
        font=("TkDefaultFont", 9), relief="flat", padx=2, pady=5).grid(
        row=1, column=1, sticky="ew", padx=3)
    tk.Button(btn_row, text="Clear", width=1, command=do_clear,
        bg="#1e293b", fg="#fca5a5", activebackground="#7f1d1d", activeforeground="#ffffff",
        font=("TkDefaultFont", 9), relief="flat", padx=2, pady=5).grid(
        row=1, column=2, sticky="ew", padx=(3, 0))

    status_lbl = tk.Label(bottom, textvariable=status_var, bg=bg, fg=muted,
        anchor="w", justify="left", wraplength=260)
    status_lbl.grid(row=1, column=0, sticky="ew", pady=(5, 0))
    bottom.bind("<Configure>",
        lambda e: status_lbl.config(wraplength=max(160, e.width - 12)) if e.widget is bottom else None)

    if initial_src.strip():
        in_box.insert("1.0", initial_src.strip("\n"))
        do_obfuscate()
    root.mainloop()


def _cli_fallback(reason=None, args=None):
    src = KODE
    out_path = None
    opts = {
        "layers": LAYERS, "rename": RENAME, "obf_strings": OBF_STRINGS, "int_obf": INT_OBF,
        "dead_code": DEAD_CODE, "control_flow": CONTROL_FLOW, "anti_tamper": ANTI_TAMPER,
        "anti_debug": ANTI_DEBUG, "poly_layer": POLY_LAYER, "use_bytecode": USE_BYTECODE,
        "keep_names": KEEP_NAMES, "seed": None,
    }
    if args is not None:
        if args.input:
            with open(args.input, "r", encoding="utf-8") as fh:
                src = fh.read()
        out_path = args.output
        keep = {x.strip() for x in args.keep.split(",") if x.strip()} if args.keep else set(KEEP_NAMES)
        opts.update({
            "layers": args.layers, "rename": not args.no_rename, "obf_strings": not args.no_strings,
            "int_obf": not args.no_ints, "dead_code": not args.no_dead_code,
            "control_flow": not args.no_control_flow,
            "anti_tamper": not args.no_anti_tamper, "anti_debug": not args.no_anti_debug,
            "poly_layer": not args.no_poly, "use_bytecode": args.bytecode,
            "keep_names": keep, "seed": args.seed,
        })

    hasil, info = obfuscate_ex(src, **opts)
    if out_path:
        with open(out_path, "w", encoding="utf-8") as fh:
            fh.write(hasil)
        note = (f"Tersimpan: {out_path} ({info['in_bytes']} -> {info['out_bytes']} B, "
                f"{info['layers']} layer, {info['elapsed_ms']:.1f} ms, cf={info['control_flow']})")
        if info["warnings"]:
            note += " | Info: " + "; ".join(info["warnings"])
        print(note)
        return

    ok, tool = _sys_copy(hasil)
    print(hasil)
    meta = f"{info['in_bytes']} -> {info['out_bytes']} B, {info['layers']} layer, {info['elapsed_ms']:.1f} ms, cf={info['control_flow']}"
    if info["warnings"]:
        meta += " | Info: " + "; ".join(info["warnings"])
    saved = _auto_save(hasil)
    if saved:
        meta += f" | Auto-save: {os.path.basename(saved)}"
    if ok and reason:
        print(f"# Auto-copied via {tool} ({meta}) | GUI tidak tersedia: {reason}")
    elif ok:
        print(f"# Auto-copied via {tool} ({meta})")
    elif reason:
        print(f"# GUI tidak tersedia ({reason}) | {meta} — copy output di atas manual.")
    else:
        print(f"# {meta}")


def _build_parser():
    p = argparse.ArgumentParser(description="Python Obfuscator + Control Flow")
    p.add_argument("input", nargs="?", help="Path file .py sumber (opsional)")
    p.add_argument("-o", "--output", help="Path file .py output")
    p.add_argument("-l", "--layers", type=int, default=LAYERS, help="Jumlah layer enkripsi")
    p.add_argument("--no-rename", action="store_true")
    p.add_argument("--no-strings", action="store_true")
    p.add_argument("--no-ints", action="store_true")
    p.add_argument("--no-dead-code", action="store_true")
    p.add_argument("--no-control-flow", action="store_true")
    p.add_argument("--no-anti-tamper", action="store_true")
    p.add_argument("--no-anti-debug", action="store_true")
    p.add_argument("--no-poly", action="store_true")
    p.add_argument("--bytecode", action="store_true")
    p.add_argument("--keep", default="", help="Nama yang tidak di-rename, pisah koma")
    p.add_argument("--seed", type=int, default=None, help="Seed untuk build reproducible")
    p.add_argument("--no-gui", action="store_true")
    return p


if __name__ == "__main__":
    if len(sys.argv) > 1:
        _args = _build_parser().parse_args()
        _cli_fallback(args=_args)
    elif USE_GUI:
        try:
            import tkinter as _tk
            _root = _tk.Tk()
        except Exception as exc:
            _cli_fallback(exc)
        else:
            _run_gui(_tk, _root, KODE)
    else:
        _cli_fallback()
