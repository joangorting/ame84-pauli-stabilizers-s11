# Release `v1.0.0` — Binary Pauli Stabilizers of `AME(8, 4)` States: $s \le 11$

**Published:** 2 December 2026  
**Research Lead:** Anders Houlberg ([Ainders](https://www.ainders.dk))  
**Contributors:** Joan, Anton, and Gemini (Ainders Math Lab)

## Headline Result

Every `AME(8, 4)` pure state (in any local $U(4)^{\otimes 8}$ basis) has binary Pauli stabilizer dimension $s \le 11$ (computer-assisted, via Statement V and `(K)`). Unrestricted `AME(8, 4)` existence remains open.

## Verification Summary (Two Machines: Mac Studio + MacBook)

- `pub4_rc1_final_v2/SHA256SUMS.txt`: `22/22` files verified bit-exact on both machines.
- `kit/verify_pub4_rc1_kit.py`: `4/4 PASS` under Python 3.9 and 3.14 (`-B -I -W error`): pure-stdlib finite/chain verifiers (`3/3` bit-exact), tamper control rejected (`exit=1`), `prove_K_cleanroom.c` compiled cleanly (`-Wall -Wextra -Werror`) with all positive controls passing, and complete ARM64 `FE_UPWARD` Case (c) certificate verified (`1,048,576/1,048,576` roots, `652,126,405` certified boxes, `0` failures).
- Independent directed-rounding runs completed across all three Witt-rank cases (a, b, c) by non-authors on separate implementations (`FP64` CUDA + `ARM64` CPU `FE_UPWARD`), plus a 9,000-state end-to-end sampling check (`0` failures).
- `lean/Pub4RC1StudioAudit.lean` and `lean/StatementVCaseC_CleanRoomReplay.lean`: compiled with Lean 4.33.1 (`-DwarningAsError=true`) and passed standalone `leanchecker --fresh` (`0` `sorry`, `0` `Classical.choice`).
