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
DEVICE_MODE = "auto"   # "auto" | "hp" | "pc"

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


def _detect_device(root):
    try:
        sw = root.winfo_screenwidth()
        sh = root.winfo_screenheight()
    except Exception:
        sw, sh = 1280, 800
    termux = bool(os.environ.get("TERMUX_VERSION")) or "com.termux" in os.environ.get("PREFIX", "") \
        or shutil.which("termux-clipboard-set") is not None
    android = os.path.exists("/system/bin/app_process") or os.path.exists("/system/build.prop")
    small = sw <= 820 or (sh > sw and sw <= 1000)
    mobile = bool(termux or android or small)
    return mobile, sw, sh


def _run_gui(tk, root, initial_src):
    from tkinter import filedialog

    BG = "#0b1120"; PANEL = "#151f32"; PANEL2 = "#1c2942"; FG = "#e6edf7"
    MUTED = "#8ea0bd"; ACCENT = "#3b82f6"; ACCENT2 = "#22d3ee"; OK = "#10b981"
    WARN = "#f59e0b"; DANGER = "#ef4444"; BORDER = "#2b3b57"

    mobile, sw, sh = _detect_device(root)
    if DEVICE_MODE == "hp":
        mode0 = "hp"
    elif DEVICE_MODE == "pc":
        mode0 = "pc"
    else:
        mode0 = "hp" if mobile else "pc"

    state = {"out": "", "src": initial_src or "", "mode": mode0, "after_id": None, "booted": False}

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
    ui = {}

    def sizes(mode):
        if mode == "hp":
            return dict(base=12, title=16, btn=12, text=12, small=11, badge=11,
                        btn_pady=14, chk_pady=6, pad=10, opt_cols=2, btn_cols=2,
                        in_h=6, out_h=8, spin_w=4, entry_w=10, gap=6)
        return dict(base=10, title=12, btn=10, text=10, small=9, badge=9,
                    btn_pady=8, chk_pady=2, pad=8, opt_cols=2, btn_cols=3,
                    in_h=6, out_h=8, spin_w=3, entry_w=8, gap=4)

    def build():
        mode = state["mode"]; S = sizes(mode)
        for w in root.winfo_children():
            w.destroy()
        root.title("Python Obfuscator")
        root.configure(bg=BG)
        if mode == "hp":
            root.geometry(f"{max(320, sw)}x{max(480, sh)}+0+0")
        else:
            w, h = 880, 800
            x = max(0, (sw - w) // 2); y = max(0, (sh - h) // 2)
            root.geometry(f"{w}x{h}+{x}+{y}")
        root.minsize(320, 480)
        root.resizable(True, True)
        root.grid_columnconfigure(0, weight=1)
        root.grid_rowconfigure(0, weight=0)
        root.grid_rowconfigure(1, weight=1)
        root.grid_rowconfigure(2, weight=1)
        root.grid_rowconfigure(3, weight=0)

        # ---- top bar ----
        top = tk.Frame(root, bg=BG, padx=S["pad"], pady=S["pad"])
        top.grid(row=0, column=0, sticky="ew")
        top.grid_columnconfigure(0, weight=1)
        head = tk.Frame(top, bg=BG)
        head.grid(row=0, column=0, sticky="ew")
        head.grid_columnconfigure(0, weight=1)
        tk.Label(head, text="Python Obfuscator", bg=BG, fg=FG, anchor="w",
                 font=("TkDefaultFont", S["title"], "bold")).grid(row=0, column=0, sticky="w")
        dev = tk.Frame(head, bg=BG)
        dev.grid(row=0, column=1, sticky="e")
        badge_txt = "MODE: HP" if mode == "hp" else "MODE: PC"
        badge_col = ACCENT2 if mode == "hp" else ACCENT
        tk.Label(dev, text=badge_txt, bg=PANEL2, fg=badge_col, padx=8, pady=3,
                 font=("TkDefaultFont", S["badge"], "bold")).pack(side="left", padx=(0, 6))
        tk.Button(dev, text=("Ganti ke PC" if mode == "hp" else "Ganti ke HP"),
                  command=switch_mode, bg=PANEL2, fg=FG, activebackground=BORDER,
                  activeforeground=FG, font=("TkDefaultFont", S["small"]), relief="flat",
                  padx=8, pady=3).pack(side="left")

        opts = tk.Frame(top, bg=BG)
        opts.grid(row=1, column=0, sticky="ew", pady=(S["gap"], 0))
        for c in range(S["opt_cols"]):
            opts.grid_columnconfigure(c, weight=1, uniform="opt")

        row0 = tk.Frame(opts, bg=BG)
        row0.grid(row=0, column=0, columnspan=S["opt_cols"], sticky="ew", pady=(0, S["gap"]))
        tk.Label(row0, text="Layers:", bg=BG, fg=MUTED, font=("TkDefaultFont", S["base"])).pack(side="left")
        tk.Spinbox(row0, from_=1, to=5, width=S["spin_w"], textvariable=layers_var,
                   bg=PANEL, fg=FG, insertbackground=FG, relief="flat",
                   font=("TkDefaultFont", S["base"]), highlightthickness=1,
                   highlightbackground=BORDER).pack(side="left", padx=(4, 12))
        tk.Label(row0, text="Seed:", bg=BG, fg=MUTED, font=("TkDefaultFont", S["base"])).pack(side="left")
        tk.Entry(row0, width=S["entry_w"], textvariable=seed_var, bg=PANEL, fg=FG,
                 insertbackground=FG, relief="flat", font=("TkDefaultFont", S["base"]),
                 highlightthickness=1, highlightbackground=BORDER).pack(side="left", padx=(4, 0))

        checks = [
            ("Rename", rename_var), ("Strings+", str_var), ("Ints (MBA)", int_var),
            ("Dead Code", dead_var), ("Control Flow", cf_var), ("Anti-Tamper", tamper_var),
            ("Anti-Debug", debug_var), ("Bytecode", bc_var), ("Poly Layer", poly_var),
        ]
        for i, (label, var) in enumerate(checks):
            r = 1 + i // S["opt_cols"]; c = i % S["opt_cols"]
            tk.Checkbutton(opts, text=label, variable=var, bg=BG, fg=FG, selectcolor=PANEL,
                           activebackground=BG, activeforeground=FG, highlightthickness=0,
                           bd=0, padx=2, pady=S["chk_pady"], anchor="w",
                           font=("TkDefaultFont", S["base"])).grid(row=r, column=c, sticky="w")

        keep_row = tk.Frame(top, bg=BG)
        keep_row.grid(row=2, column=0, sticky="ew", pady=(S["gap"], 0))
        keep_row.grid_columnconfigure(1, weight=1)
        tk.Label(keep_row, text="Keep:", bg=BG, fg=MUTED, font=("TkDefaultFont", S["base"])).grid(row=0, column=0, sticky="w")
        tk.Entry(keep_row, width=1, textvariable=keep_var, bg=PANEL, fg=FG, insertbackground=FG,
                 relief="flat", font=("TkDefaultFont", S["base"]), highlightthickness=1,
                 highlightbackground=BORDER).grid(row=0, column=1, sticky="ew", padx=(6, 0))

        # ---- input ----
        in_sec = tk.Frame(root, bg=BG, padx=S["pad"])
        in_sec.grid(row=1, column=0, sticky="nsew", pady=(2, S["gap"]))
        in_sec.grid_columnconfigure(0, weight=1)
        in_sec.grid_rowconfigure(1, weight=1)
        tk.Label(in_sec, text="Kode Asli", bg=BG, fg=MUTED, anchor="w",
                 font=("TkDefaultFont", S["small"])).grid(row=0, column=0, sticky="w")
        in_frame = tk.Frame(in_sec, bg=PANEL)
        in_frame.grid(row=1, column=0, sticky="nsew", pady=(2, 0))
        in_frame.grid_rowconfigure(0, weight=1)
        in_frame.grid_columnconfigure(0, weight=1)
        in_v = tk.Scrollbar(in_frame, orient="vertical", bg=PANEL2, troughcolor=PANEL,
                            activebackground=ACCENT, highlightthickness=0, bd=0)
        in_h = tk.Scrollbar(in_frame, orient="horizontal", bg=PANEL2, troughcolor=PANEL,
                            activebackground=ACCENT, highlightthickness=0, bd=0)
        in_box = tk.Text(in_frame, width=1, height=S["in_h"], wrap="none", bg=PANEL, fg=FG,
                         insertbackground=ACCENT2, relief="flat", font=("TkFixedFont", S["text"]),
                         yscrollcommand=in_v.set, xscrollcommand=in_h.set, padx=6, pady=6)
        in_box.tag_configure("err_line", background="#7f1d1d", foreground="#fecaca")
        in_v.config(command=in_box.yview); in_h.config(command=in_box.xview)
        in_box.grid(row=0, column=0, sticky="nsew")
        in_v.grid(row=0, column=1, sticky="ns")
        in_h.grid(row=1, column=0, sticky="ew")

        # ---- output ----
        out_sec = tk.Frame(root, bg=BG, padx=S["pad"])
        out_sec.grid(row=2, column=0, sticky="nsew", pady=(2, S["gap"]))
        out_sec.grid_columnconfigure(0, weight=1)
        out_sec.grid_rowconfigure(1, weight=1)
        tk.Label(out_sec, text="Hasil Obfuscate", bg=BG, fg=MUTED, anchor="w",
                 font=("TkDefaultFont", S["small"])).grid(row=0, column=0, sticky="w")
        out_frame = tk.Frame(out_sec, bg=PANEL)
        out_frame.grid(row=1, column=0, sticky="nsew", pady=(2, 0))
        out_frame.grid_rowconfigure(0, weight=1)
        out_frame.grid_columnconfigure(0, weight=1)
        out_v = tk.Scrollbar(out_frame, orient="vertical", bg=PANEL2, troughcolor=PANEL,
                             activebackground=ACCENT, highlightthickness=0, bd=0)
        out_box = tk.Text(out_frame, width=1, height=S["out_h"], wrap="char", bg=PANEL, fg="#86efac",
                          insertbackground=FG, relief="flat", font=("TkFixedFont", S["text"]),
                          yscrollcommand=out_v.set, state="disabled", padx=6, pady=6)
        out_v.config(command=out_box.yview)
        out_box.grid(row=0, column=0, sticky="nsew")
        out_v.grid(row=0, column=1, sticky="ns")

        # ---- bottom ----
        bottom = tk.Frame(root, bg=BG, padx=S["pad"], pady=S["pad"])
        bottom.grid(row=3, column=0, sticky="ew")
        bottom.grid_columnconfigure(0, weight=1)

        def set_output(text):
            out_box.config(state="normal")
            out_box.delete("1.0", "end")
            out_box.insert("1.0", text)
            out_box.config(state="disabled")

        def clear_err():
            in_box.tag_remove("err_line", "1.0", "end")

        def reset_copy():
            try:
                btn_copy.config(text="Copy Hasil", bg=ACCENT)
            except tk.TclError:
                pass

        def do_obfuscate():
            clear_err()
            src = in_box.get("1.0", "end-1c")
            state["src"] = src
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
                btn_copy.config(text="Tersalin!", bg=OK)
                status_var.set(f"Berhasil di-copy ({len(state['out'].encode('utf-8'))} B).")
                if state["after_id"]:
                    try:
                        root.after_cancel(state["after_id"])
                    except tk.TclError:
                        pass
                state["after_id"] = root.after(1500, reset_copy)
            else:
                status_var.set("Gagal copy otomatis — select teks hasil manual.")

        def do_open():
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

        def do_save():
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
            clear_err()
            in_box.delete("1.0", "end")
            state["out"] = ""
            state["src"] = ""
            set_output("")
            status_var.set("Dibersihkan.")

        btn_row = tk.Frame(bottom, bg=BG)
        btn_row.grid(row=0, column=0, sticky="ew")
        for c in range(S["btn_cols"]):
            btn_row.grid_columnconfigure(c, weight=1, uniform="btn")
        buttons = [
            ("Obfuscate", do_obfuscate, PANEL2, FG, "bold"),
            ("Paste & Obf", do_paste, PANEL2, FG, "normal"),
            ("Copy Hasil", do_copy, ACCENT, "#ffffff", "bold"),
            ("Buka .py", do_open, PANEL, FG, "normal"),
            ("Simpan .py", do_save, PANEL, FG, "normal"),
            ("Clear", do_clear, PANEL, "#fca5a5", "normal"),
        ]
        for i, (txt, cmd, bgc, fgc, wt) in enumerate(buttons):
            r = i // S["btn_cols"]; c = i % S["btn_cols"]
            b = tk.Button(btn_row, text=txt, width=1, command=cmd, bg=bgc, fg=fgc,
                          activebackground=BORDER, activeforeground=fgc,
                          font=("TkDefaultFont", S["btn"], wt), relief="flat",
                          padx=2, pady=S["btn_pady"])
            b.grid(row=r, column=c, sticky="ew", padx=3, pady=3)
            if txt == "Copy Hasil":
                btn_copy = b

        status_lbl = tk.Label(bottom, textvariable=status_var, bg=BG, fg=MUTED, anchor="w",
                              justify="left", wraplength=260, font=("TkDefaultFont", S["small"]))
        status_lbl.grid(row=1, column=0, sticky="ew", pady=(S["gap"], 0))
        bottom.bind("<Configure>",
                    lambda e: status_lbl.config(wraplength=max(160, e.width - 12)) if e.widget is bottom else None)

        ui.update(in_box=in_box, out_box=out_box, set_output=set_output,
                  do_obfuscate=do_obfuscate, btn_copy=btn_copy)

        in_box.insert("1.0", state["src"])
        if state["out"]:
            set_output(state["out"])

    def switch_mode():
        try:
            state["src"] = ui["in_box"].get("1.0", "end-1c")
        except Exception:
            pass
        state["mode"] = "pc" if state["mode"] == "hp" else "hp"
        build()
        status_var.set(f"Mode diganti ke {'HP' if state['mode']=='hp' else 'PC'}.")

    build()
    if initial_src.strip() and not state["booted"]:
        state["booted"] = True
        ui["do_obfuscate"]()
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
