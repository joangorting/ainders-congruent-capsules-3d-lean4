# Authors and Attribution

- **Lead Author & Principal Investigator:** Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: `0009-0001-5943-3957`)
- **Verification Architecture:** The five flagship $L = 2, D = 5$ theorems are formally verified end-to-end by the Lean 4 (`v4.36.0` + Mathlib) kernel and `leanchecker --fresh`; all nine $(L \in \{1, 2\}, D = 5)$ exact-rational certificates are independently verified by the zero-dependency C++17 arbitrary-precision verifier (Apple Clang, Clang ASan/UBSan, and GNU GCC 15) and the independent raw-monomial Python exact-rational verifier.
