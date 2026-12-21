🔹 Runtime Integrity Verification (Anti-Hooking)
The stub performs exhaustive validation of Python’s core built-in modules (  builtins  ,   sys  ,   zlib  ,   binascii  ,   hashlib  ,   marshal  ). It verifies the memory address, class types, and   __self__   references of critical functions (e.g.,   exec  ,   compile  ,   len  ,   getattr  ). If any module is tampered with or hooked by a debugger, the execution immediately aborts with a   RuntimeError  .
🔹 Self-Hashing Bytecode Protection
Before decryption, the stub computes a SHA-256 hash of its own   __code__   object. This includes the bytecode (  co_code  ), names, constants, variable names, free variables, cell variables, and argument counts. Any modification to the stub’s structure will result in a hash mismatch, triggering the integrity check failure.
🔹 Multi-Layered Payload Decryption
The protected payload is secured using a multi-stage decryption pipeline:
1.
Custom Alphabet Translation: The payload is first passed through a custom character translation map before standard Base64 decoding, defeating naive Base64 extractors.
2.
XOR Decryption: The decoded bytes are decrypted using a dynamic XOR key derived from a SHA-256 hash, ensuring the payload remains unreadable in memory until the exact moment of execution.
🔹 Zlib Compression & Marshal Execution
After decryption, the payload is decompressed using   zlib.decompress   to reduce the final file size. The raw Python bytecode is then compiled and executed directly in memory using   compile()   and   exec()  , leaving no decrypted plaintext artifacts on the disk.
🔹 Version Locking
The stub enforces strict Python version matching (e.g., hardcoded to   (3, 13)   in the snippet). If the execution environment does not match the expected   sys.version_info  , it instantly raises a   RuntimeError  , preventing cross-version analysis or decompilation attempts on mismatched interpreters.
🔹 Zero External Dependencies
The entire runtime stub operates exclusively using Python’s built-in standard libraries. This guarantees maximum compatibility, eliminates supply-chain risks from third-party packages, and ensures the obfuscated script can run anywhere Python is installed.
Co-authored-by: Claude <noreply@anthropic.com>
