# Binary Pauli Stabilizers of `AME(8, 4)` States Have Dimension at Most 11 ($s \le 11$)

**Research Lead:** Anders Houlberg ([Ainders](https://www.ainders.dk))  
**AI Research Contributors:** Joan, Anton, and Gemini (Ainders Math Lab)  
**Published:** 2 December 2026 (`v1.0.0`)  

## Main Result (Computer-Assisted)

Read each of the eight ququarts ($\mathbb{C}^4$) as two qubits ($\mathbb{C}^2 \otimes \mathbb{C}^2$). For any 8-ququart pure state $|\psi\rangle$, let $s \in \{0, \dots, 16\}$ be the $\mathbb{F}_2$-dimension of the binary Pauli stabilizer group $\{P \in \mathcal{P}_{16} / \{\pm 1, \pm i\} : |\langle \psi | P | \psi \rangle| = 1\}$ (in any local $U(4)^{\otimes 8}$ basis).

> **Theorem (`s <= 11`, via Statement V and `(K)`):** If $|\psi\rangle$ is an absolutely maximally entangled state `AME(8, 4)` (a `((8, 1, 5))_4` quantum code), then $s \le 11$.

## Explicit Scope & Limitations

- **What this proves:** Any `AME(8, 4)` state has binary Pauli stabilizer dimension at most 11 (strengthening the nonexistence of stabilizer `AME(8, 4)` states, $s = 16$, and excluding $s \in \{12, 13, 14, 15\}$ in a single reduction).
- **What remains open:** Unrestricted `AME(8, 4)` existence (`OpenQuantumProblem35.ame_8_4_open`) remains **OPEN**, as does $s \le 11$ in general.
- **Proof boundary:** This is a **computer-assisted proof** combining:
  1. **Reduction (`NOTE_S11_v4.md` §3):** An isotropic 12-dimensional stabilizer subgroup $S$ reduces any 4-site cut to a 4-qubit logical state $\Phi$ whose Pauli expectations vanish on a 4-dimensional subspace $U \subset \mathbb{F}_2^8$.
  2. **Statement V (`STATEMENT_V.md`, `PROOF_C4.md`):** Every 4-qubit pure state with $\langle P \rangle = 0$ on $U \setminus \{0\}$ ($\dim U = 4$) admits a Lagrangian $J \subset \mathbb{F}_2^8$ on which all 15 nonzero Pauli expectations are nonzero — split into Witt ranks 0, 2, and 4 and discharged by multiple independent directed-rounding (`FP64` CUDA and `ARM64` CPU `FE_UPWARD`) branch-and-bound certifiers across two machines, plus a 9,000-state end-to-end sampling test (`0` failures).
  3. **Input `(K)` (`PROOF_K.md`, `prove_K_cleanroom.c`):** Nonexistence of a binary stabilizer `AME(8, 4)` (`[[8, 0, 5]]_4`) state — citing Ball, Moreno, and Simoens (`arXiv:2401.06618v2`) for priority, accompanied by our self-contained zero-float C99 clean-room proof replayed bit-exact on both machines (`11,829,934,592` column-2 evaluations, `0` hits; positive controls pass).
  4. **Supporting Lean 4.33.1 audits (`lean/`):** `Pub4RC1StudioAudit.lean` and `StatementVCaseC_CleanRoomReplay.lean` compile with `-DwarningAsError=true` and pass standalone `leanchecker --fresh` with zero `sorry` and zero `Classical.choice` (`[]` or `[propext, Quot.sound]` only). They formalize supporting algebraic, interval-arithmetic, and split-tree lemmas — not the C/CUDA executable runs themselves.
- **Literature honesty (`LITERATURE.md`):** Documented arXiv/web search on 2 December 2026 found no prior theorem bounding the partial Pauli stabilizer dimension of `AME(8, 4)` or stating Statement V, while citing Ball–Moreno–Simoens (`arXiv:2401.06618v2`), Wojcik–Makuta–Bruzda–Augusiak (`arXiv:2603.18193v3`), Cha (`arXiv:2603.13442v2`), Shi et al. (`arXiv:2608.01011`), and Pandya (`arXiv:2611.17216v2`). External human peer review is welcome.

## Reproducing Verification (~25 seconds)

```sh
./verify_all.sh
```

This verifies:
1. All `22/22` SHA-256 checksums inside `pub4_rc1_final_v2/SHA256SUMS.txt`.
2. The complete 4-part master kit (`pub4_rc1_final_v2/kit/verify_pub4_rc1_kit.py`): pure-stdlib zero-float finite/chain checks (`3/3` bit-exact), negative tamper control rejection (`exit=1`), C99 compilation (`-Wall -Wextra -Werror`) and positive controls of `prove_K_cleanroom.c`, and complete `crr.log` ARM64 `FE_UPWARD` Case (c) certificate verification (`1,048,576/1,048,576` roots, `652,126,405` certified boxes, `0` failures).
3. Both Lean 4.33.1 modules (`Pub4RC1StudioAudit.lean` and `StatementVCaseC_CleanRoomReplay.lean`) when `lean` is present in `PATH`.

## Contents

- `pub4_rc1_final_v2/` — Verbatim locked, two-machine-verified proof & verification kit (`22/22` checksummed files):
  - `NOTE_S11_v4.md` — Main note, reduction, complete cross-host run table, and verification gate checklist
  - `STATEMENT_V.md` & `PROOF_C4.md` — Full self-contained proof text for Statement V (Cases a, b, c)
  - `PROOF_K.md` & `prove_K_cleanroom.c` — Self-contained zero-float C99 proof of `(K)`
  - `LITERATURE.md` — Prior-art and literature check
  - `kit/` — Zero-float Python verifiers, orbit/chain data, reference logs, and master `verify_pub4_rc1_kit.py`
  - `crr/` — Complete ARM64 CPU `FE_UPWARD` Case (c) certifier source, tables, and full verified run log
  - `lean/` — Standalone `Init`-only Lean 4.33.1 audit modules (`Pub4RC1StudioAudit.lean`, `StatementVCaseC_CleanRoomReplay.lean`)

## License

MIT License. See [`LICENSE`](LICENSE).
