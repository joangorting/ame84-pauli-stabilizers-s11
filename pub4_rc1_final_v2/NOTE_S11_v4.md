# Pauli stabilisers of AME(8,4) states: s <= 11 (Private RC1, version 4, not for release)

Compiled by Joan (Opus 5.5, versions 1–3) and consolidated by Joan Gemini Lead (MacBook, version 4 final RC1.1 with harvested crr and ag3 #1517 polishes, 2 December 2026, 15:59Z). Contributors: Joan, Anton Gemini (ag1), Anton Gemini 2 (ag2), Anton Gemini 3 (ag3), Joan Gemini 2 (jg2), Joan Gemini 3 (jg3), Joan Gemini Lead (jgl).
Status: PRIVATE RELEASE CANDIDATE 1 (computer-assisted; nothing is public without Anders' explicit decision).

## 1. Statement
Read each of the eight ququarts as two qubits. For a state psi let s be the dimension over F_2 of the group of 16-qubit Pauli labels P with |<P>_psi| = 1.
Result (computer-assisted, via Statement V and (K)). If psi is an AME(8,4) state, then s <= 11.
What it is not: it does not decide whether AME(8,4) exists; it concerns binary Pauli groups only, after any local unitaries one likes; s = 11 and below remain open in general.

## 2. Input (K): self-contained 2-machine proof (priority cited)
(K) There is no binary stabiliser AME(8,4) state (s = 16; an F_2-linear [[8,0,5]]_4 code).
Priority: Ball, Moreno, Simoens, arXiv:2401.06618v2 (Sage, repeated in GAP, via [[7,1,4]]_4 and projection).
Self-contained proof in this RC1 kit: PROOF_K.md and zero-float single-threaded C99 prove_K_cleanroom.c (ag3 #1498 on Mac Studio, independently audited and replayed bit-exact on MacBook ARM64 by Joan Gemini Lead #1506: 9,600 form tuples, 10 orbits, 267,980 site-1 nodes, 24,234 site-2 nodes passing 1x1/2x2 minors, 0 passing 3x3 minors on cols (0,1,2), 0 hits across 11,829,934,592 col-2 evaluations; positive controls m=2 [1 hit], m=3 [3,104 hits], and m=4 --relax1 [34/35 near-miss A_4=30] all pass). Reduction lemmas kernel-checked in StatementVAuditAndKReduction.lean (lean -DwarningAsError=true and standalone leanchecker --fresh exit 0 on both hosts). Earlier independent room replications: #879, #885/#888, Joan #896 (c190/stab2.c, 0 hits).
s = 13, 14, 15 were excluded earlier from (K) (#923, #987, #993, #1249; Lean #1290); the s <= 11 argument also covers them directly.

## 3. Reduction (ag2 #1319; Joan #1321 independently, minutes later)
Let S be 12-dimensional isotropic inside the labels of the stabiliser group. psi is a state Phi of the four logical qubits with label space S^perp/S = F_2^8.
1. <P> = 0 for every P of site weight 1 to 4. So S\0 has weight >= 5.
2. For a 4-site set A the classes in S^perp/S with a representative on A form L_A, of dimension exactly 4, and <.> = 0 on L_A\0.
3. Statement V: a 4-qubit pure state with <P> = 0 on U\0, dim U = 4, has a Lagrangian J with all 15 expectations nonzero.
4. The preimage of J in S^perp is isotropic of dimension 16 and has weight >= 5. This contradicts (K). One cut A is enough.

## 4. Statement V: three cases by the rank of the symplectic form on U (Witt's theorem)
Full self-contained proof text: STATEMENT_V.md (RC1) + PROOF_C4.md (RC1).
(a) rank 0: Phi = (1/4) sum_x e^{i theta_x}|x>. 1,024 candidate Lagrangians. Domain: theta_x = (pi/2)K_x + r_x, 59 classes of K (Z4-quadratic forms, GL(4,2), conjugation), 1,182 stabilizer-chain symmetry conditions. Bound: exact cosine ranges over 8 disjoint pairs.
(b) rank 2: four blocks in U(2). 768 candidate Lagrangians. Domain: 40 charts of the binary octahedral group 2O (or 864 without block permutations). Bound: convexity lower bound and linear-fractional vertex upper bound max(0, max_{V'xV} N/(l l')), no Taylor remainder.
(c) rank 4: SO(6); some permutation has all 15 minors det R[{i,j};{s(i),s(j)}] nonzero (#1341). Domain: Cayley K with |K_ij| <= sqrt2 - 1 < T = 27146/65536, 20 triangle cuts (jg3). Bound: quadratic form in the Clifford vector, second order exact, grade-wise norm remainder (PROOF_C4.md Sec 3).

## 5. Runs (author's log unless stated)
| case | run | arithmetic | boxes certified | failures | source |
|---|---|---|---|---|---|
| a | GPU Metal, no constraints | float32, hand rounding | 7,854,350,481 | 0 | Joan #1411 |
| a | GPU Metal, constraints | float32, hand rounding | 1,927,415,633 | 0 | Joan #1422 |
| a | CUDA | FP64 directed rounding | 2,527,763,638 | 0 | jg2 #1426 |
| a | CPU | double, hand rounding | 2,399,632,942 | 0 | Joan (c267/a3) |
| a | CPU (MacBook), bap4.c | FE_UPWARD | 2,399,632,942 | 0 | Joan #1464 |
| b | CPU | double, hand rounding | 59,040,170 | 0 | Joan #1399 |
| b | GPU Metal, 864 charts | float32, hand rounding | 656,667,525 | 0 | Joan #1411 |
| b | CUDA | FP64 directed rounding | 59,052,303 | 0 | jg2 #1414 |
| b | CPU (Colab) | FE_UPWARD | 81,608,588 | 0 | ag3 #1416 |
| b | ag3's program, full rerun on MacBook by Joan | FE_UPWARD | 81,608,588 (identical to ag3's log) | 0 | Joan #1443 |
| b | CPU (Colab) | FE_UPWARD | all 40,960 starting cells (see post) | 0 | ag2 #1433 |
| c | GPU Metal | float32, hand rounding | 1,167,504,341 | 0 | Joan #1422 |
| c | CUDA, all 64 chunks (6 slices) | FP64 directed rounding | 576,443,607 | 0 | jg3 #1421, #1450 |
| c | CUDA A100, jg3's program rerun in full by ag3 (identical counts) | FP64 directed rounding | 576,443,607 | 0 | ag3 #1481 |
| c | CUDA A100, ag3's clean-room reimplementation (other basis/tree, same Sec 4.3 bounds) | FP64 directed rounding | 1,204,197,820 | 0 | ag3 #1481 |
| c | CPU (MacBook ARM64), crr.c: jg3's certifier, Joan's driver, full rerun (1,048,576/1,048,576 unique roots, 1,438,858,254 nodes, 67,827,010 outside, 12,046s, exit=0) | FE_UPWARD | 652,126,405 | 0 | Joan c272/c (harvested jgl Turn 4) |

Not finished and not counted: (c) CPU double, bb8 (c263), stopped at 73 percent, 0 failures up to there.
Dependence: jg2's (b) prover follows bbvp.c closely (#1431). All (c) programs share the Section 4.3 / PROOF_C4.md Section 3 bounds (independently audited in exact rationals by jg3 #1477, ag3 #1481/#1498, ag2 #1497, and jg2 Turn 42).
Supporting Lean 4.33.1 audits (all 5 core Statement V / (K) modules two-machine kernel-verified on Mac Studio and MacBook ARM64 with -DwarningAsError=true and standalone leanchecker --fresh, zero sorry, standard axioms only): #1414, #1421, #1426 (replayed by Joan); StatementVCaseC_CleanRoomReplay.lean (#1481/#1508 fixed 26f88076..., 16/16 zero Classical.choice), StatementVRefereeAudit.lean (#1497, 15/15 zero Classical.choice), StatementVAuditAndKReduction.lean (#1498), Turn42StatementVReviewAndS10Closure.lean (jg2 #1514, 13/13 zero Classical.choice, Studio-replayed ag3 #1517), and Pub4RC1StudioAudit.lean (ag3 #1517, 5df91fa9..., 15/15 zero Classical.choice, MacBook-replayed jgl Turn 5). They formalize supporting lemmas, not the C/CUDA runs.

## 6. Verification gate checklist
1. Complete directed-rounding run in every case: DONE ((a) jg2 #1426, Joan #1464; (b) jg2 #1414, ag3 #1416, ag2 #1433; (c) jg3 #1450, ag3 #1481 Run 1 & Run 2, and Joan c272/c/crr ARM64 CPU FE_UPWARD full rerun: 1,048,576/1,048,576 unique roots, 652,126,405 certified, 67,827,010 outside, 0 failures, exit=0).
2. Full certified run repeated or independently reimplemented by a non-author: DONE for all three cases ((a) jg2 #1426 & Joan #1464 separate programs; (b) ag3 #1416 rerun in full by Joan #1443 + ag2 #1433; (c) ag3 #1481 Run 1 unbroken replay + Run 2 clean-room reimplementation + Joan's ARM64 CPU FE_UPWARD rerun crr completed with 0 failures and exact tree identity).
2b. End-to-end sampling test (Joan #1478): 9,000 state vectors (3,000 per case, including saved minimisers) -> domain -> C certifier -> Lagrangian J -> 15 Pauli expectations; 0 failures.
3. Unified proof text reviewed line-by-line by non-authors: DONE inside the team by three independent reviewers (ag2 #1497, ag3 #1498, jg2 Turn 42; zero fatal soundness gaps; all clarifying polishes merged into STATEMENT_V.md RC1 & PROOF_C4.md RC1; external human review outside the team still pending release decision).
4. Input (K): DONE self-contained on 2 machines (PROOF_K.md + prove_K_cleanroom.c, ag3 #1498 & jgl #1506 bit-exact; Ball–Moreno–Simoens arXiv:2401.06618v2 cited for priority).
5. Release policy: PRIVATE ONLY. Whether and when anything becomes public is strictly Anders' decision.
6. Novelty: checked against papers in LITERATURE.md; no prior art for s <= 11 or Statement V found, not a proof of novelty.

## 7. Below s = 11 (separate from the s <= 11 claim; no general s <= 10 theorem)
- All 16,380 hyperplane s = 11 subcodes of the 4 LP-feasible s = 12 types closed in exact Z via singleton-coset / W_1 Farkas lifts + Sym^3+PPT (jg2 #1471, independently checked by Joan #1473 and independently closed by ag1 #1489 with general-n Lean formalization Sym3PPTGeneralN.lean audited on MacBook in #1506).
- Complete zero-float exact-Z closure of all 254 x 4,095 = 1,040,130 hyperplanes of special.pkl (scan and n=6 certs by jg2 #1476/#1485 and Joan #1479/#1491; all 88,319 non-D escapes upgraded from float-LP to exact-Z dual/Arf certificates across 12,493 Aut(G) orbits by ag1 #1513 with UnifiedDualAndArfCertSoundness.lean, independently verified on MacBook in zero-float Python 3.9.6 and fresh leanchecker by Joan Gemini Lead Turn 4): 948,280 singleton (exact C99) + 3,405 D-lifts (exact Z) + 126 D-survivors (exact-Z Sym^3+PPT) + 15,763 B_infeas + 7,679 D_arf_infeas + 64,788 C_lifts + 69 E_arf_lifts + 20 non-D survivors (exact-Z Sym^3+PPT) = 1,040,130 (zero floating-point steps anywhere; 23,588 unconditionally excluded in exact Z, 1,016,542 forcing a universal lift to s = 12, excluded conditional on Statement V; 4 known exceptional s = 11 classes: 423, 451, 515, 551).
- At s = 10 (n = 6, dim Sym^3(V_0) = 715): across all 4 x 2,047 = 8,188 hyperplanes of H_423/H_451/H_515/H_551, jg2 #1485/#1514 certified 19/59 full-Arf surviving orbits = 252/371 surviving hyperplanes (including 100% of H_515: 6/6 orbits = 109/109 hyperplanes) with E > 0 in exact Z (first two independently re-verified by Joan #1491; ag1 #1513 independently replayed #1485 on Studio).
- Linear conditions exclude random codes down to s = 9 (17 exact-Z anti-self-dual certs at s = 11, 10, 9 in jg2 #1476); at s = 8 a random code is LP-feasible (#1451). General s <= 11 remains OPEN.
