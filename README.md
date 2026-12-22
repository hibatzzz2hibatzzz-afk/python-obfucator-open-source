# Python Obfuscator Open Source

This project provides an open-source Python obfuscator with runtime integrity and payload protection features.

## Features

### Runtime Integrity Verification (Anti-Hooking)
The stub performs exhaustive validation of Python's core built-in modules (`builtins`, `sys`, `zlib`, `binascii`, `hashlib`, `marshal`). It verifies the memory address, class types, and `__self__` references of critical functions (e.g., `exec`, `compile`, `len`, `getattr`). If any module is tampered with or hooked by a debugger, execution immediately aborts with a `RuntimeError`.

### Self-Hashing Bytecode Protection
Before decryption, the stub computes a SHA-256 hash of its own `__code__` object. This includes the bytecode (`co_code`), names, constants, variable names, free variables, cell variables, and argument counts. Any modification to the stub's structure triggers an integrity check failure.

### Multi-Layered Payload Decryption
The protected payload is secured using a multi-stage decryption pipeline:

1. **Custom Alphabet Translation:** The payload is passed through a custom character translation map before standard Base64 decoding, defeating naive Base64 extractors.
2. **XOR Decryption:** The decoded bytes are decrypted using a dynamic XOR key derived from a SHA-256 hash, ensuring the payload remains unreadable in memory until the moment of execution.

### Zlib Compression & Marshal Execution
After decryption, the payload is decompressed using `zlib.decompress` to reduce the file size. The raw Python bytecode is compiled and executed directly in memory using `compile()` and `exec()`, leaving no decrypted plaintext artifacts on disk.

### Version Locking
The stub enforces strict Python version matching (for example, `(3, 13)` in the code). If the environment does not match the expected `sys.version_info`, it raises a `RuntimeError`, preventing cross-version execution on mismatched interpreters.

### Zero External Dependencies
The runtime stub uses only Python's built-in standard library. It avoids third-party supply-chain dependencies and is designed to run wherever a compatible Python interpreter is installed.

## Kontributor

- **hibatzzz2hibatzzz-afk** - Pemilik dan pengembang utama
- **Claude (Anthropic)** - Asisten AI yang membantu pengembangan dan dokumentasi proyek

Co-authored-by: Claude <noreply@anthropic.com>
