# Self-Contained Proof of (K): Non-Existence of Binary Additive `[[8, 0, 5]]_4` Codes

**Claim (K).** Let $V = (\mathbb{F}_2^4)^8$ carry the site-additive symplectic form $\omega(u, v) = \sum_{s=0}^7 \omega_s(u_s, v_s)$, where each $\omega_s$ is the standard non-degenerate alternating bilinear form on $\mathbb{F}_2^4$ ($J = \begin{pmatrix} 0 & I_2 \\ I_2 & 0 \end{pmatrix}$). There is no $16$-dimensional isotropic subspace $J' \subset V$ such that every nonzero $v \in J' \setminus \{0\}$ has site weight $\mathrm{wt}(v) := |\{s : v_s \ne 0\}| \ge 5$.

*(Priority: first proved computationally by Ball, Moreno, and Simoens, `arXiv:2401.06618`; independently verified in the room by four distinct clean-room programs: `#879`, `#885`/`#888`, Joan `#896` `stab2.c`, and `ag3` shift #22 `prove_K_cleanroom.c`, with the full reduction below verified in `Init`-only Lean 4.33.1 `StatementVAuditAndKReduction.lean`.)*

---

## 1. Reduction to Symplectic Block-MDS Matrices (for general $2m$ sites, $m \in \{2, 3, 4\}$)

Let $J' \subset (\mathbb{F}_2^4)^{2m}$ be a $4m$-dimensional isotropic subspace with minimum site weight $\ge m + 1$. Split the $2m$ sites into input sites $A = \{0, \dots, m-1\}$ and output sites $B = \{m, \dots, 2m-1\}$.

1. **Graph representation.** The coordinate projection $\pi_A : J' \to (\mathbb{F}_2^4)^m$ has kernel $J' \cap (\{0\}^m \times (\mathbb{F}_2^4)^m) = \{0\}$, because any nonzero element in the kernel has site weight $\le m$. Since $\dim J' = 4m = \dim (\mathbb{F}_2^4)^m$, $\pi_A$ is a linear isomorphism. Thus
   $$J' = \{(x, M x) : x \in (\mathbb{F}_2^4)^m\}$$
   for a unique $4m \times 4m$ binary matrix $M = (M_{j,i})_{0 \le i,j < m}$ with $4 \times 4$ blocks $M_{j,i} \in \mathbb{F}_2^{4 \times 4}$.

2. **Symplectic condition.** Because we work in characteristic $2$, $J'$ is isotropic iff for all $x, y \in (\mathbb{F}_2^4)^m$,
   $$0 = \omega((x, Mx), (y, My)) = x^T J_m y + (Mx)^T J_m (My) \iff M^T J_m M = J_m,$$
   where $J_m = \mathrm{diag}(J, \dots, J)$. In $4 \times 4$ blocks this says:
   - **Self-isotropy of column $i$:** $\sum_{j=0}^{m-1} M_{j,i}^T J M_{j,i} = J$ ($0 \le i < m$).
   - **Cross-isotropy of columns $i \ne i'$:** $\sum_{j=0}^{m-1} M_{j,i}^T J M_{j,i'} = 0$ ($0 \le i < i' < m$).

3. **Block-MDS equivalence.** For every $k \in \{1, \dots, m\}$ and every pair of $k$-subsets $I, K \subseteq \{0, \dots, m-1\}$, the $k \times k$ block submatrix $M[K; I]$ is invertible iff every nonzero $x$ supported on $I$ has $(Mx)_K \ne 0$.
   - ($\Rightarrow$) If $J'$ has minimum site weight $\ge m + 1$ and $M[K; I] x_I = 0$ for some nonzero $x$ supported on $I$, then $Mx$ vanishes on $K$ (size $k$), so $\mathrm{wt}(Mx) \le m - k$ and $\mathrm{wt}(x, Mx) \le k + (m - k) = m$, contradiction.
   - ($\Leftarrow$) Conversely, if every $k \times k$ block submatrix $M[K; I]$ is invertible ($1 \le k \le m$), then for any nonzero $x$ with support $I$ ($|I| = k$), the zero-set $Z = \{j \in B : (Mx)_j = 0\}$ cannot have size $\ge k$ (else picking $K \subseteq Z$ of size $k$ gives $M[K; I] x_I = 0$ with $x_I \ne 0$). Hence $|Z| \le k - 1$, $\mathrm{wt}(Mx) = m - |Z| \ge m - k + 1$, and $\mathrm{wt}(x, Mx) \ge m + 1$.
   *(Formally proved in `StatementVAuditAndKReduction.lean`.)*

---

## 2. Local $\mathrm{Sp}(4,2)$ Gauge and the 10 Column-0 Orbits

The group $G = \big(\mathrm{Sp}(4,2)^m_{\mathrm{left}} \rtimes S_m\big) \times \big(\mathrm{Sp}(4,2)^m_{\mathrm{right}} \rtimes S_m\big)$ acts on $M$ by $M \mapsto P_L \mathrm{diag}(L_0, \dots, L_{m-1}) M \mathrm{diag}(R_0, \dots, R_{m-1}) P_R^T$, preserving $M \in \mathrm{Sp}(4m, 2)$ and invertibility of every $k \times k$ block submatrix.

1. **The 28 non-degenerate alternating forms.** Over $\mathbb{F}_2^4$, an alternating $4 \times 4$ matrix has $6$ strictly upper-triangular entries ($2^6 = 64$ matrices) and is invertible iff its Pfaffian $a_{01}a_{23} \oplus a_{02}a_{13} \oplus a_{03}a_{12} = 1$. Exactly **28** alternating forms are non-degenerate (kernel-verified in `StatementVAuditAndKReduction.lean`), matching $|\mathrm{GL}(4,2)| / |\mathrm{Sp}(4,2)| = 20,160 / 720 = 28$.
2. **Column-0 left gauge.** By $1 \times 1$ block invertibility, each $M_{j,0} \in \mathrm{GL}(4,2)$. Its pulled-back form $A_j := M_{j,0}^T J M_{j,0}$ is one of the 28 non-degenerate alternating forms, and column-0 self-isotropy reads $\sum_{j=0}^{m-1} A_j = J$. By Witt's theorem on $\mathbb{F}_2^4$, for each of the 28 forms $A$ we fix one canonical $T(A) \in \mathrm{GL}(4,2)$ with $T(A)^T J T(A) = A$; then $M_{j,0} T(A_j)^{-1} \in \mathrm{Sp}(4,2)$, so left multiplication by $\mathrm{diag}(L_0, \dots, L_{m-1}) \in \mathrm{Sp}(4,2)^m$ uniquely normalizes column 0 to $M_{j,0} = T(A_j)$ ($0 \le j < m$).
3. **Column-0 orbit reduction.** Simultaneously conjugating $(A_0, \dots, A_{m-1}) \mapsto (R_0^T A_{\pi(0)} R_0, \dots, R_0^T A_{\pi(m-1)} R_0)$ for $(R_0, \pi) \in \mathrm{Sp}(4,2) \times S_m$ partitions the ordered $m$-tuples of non-degenerate alternating forms summing to $J$ into:
   - $m = 2$: **12** tuples in **1** orbit (kernel-verified count `12` in Lean);
   - $m = 3$: **352** tuples in **5** orbits (kernel-verified count `352` in Lean);
   - $m = 4$: **9,600** tuples in **10** orbits (kernel-verified count `9,600` in Lean).
4. **Right $\mathrm{Sp}(4,2)$ gauge on columns $i = 1, \dots, m-1$.** For each $i \ge 1$, right multiplication $M_{0,i} \mapsto M_{0,i} R_i$ ($R_i \in \mathrm{Sp}(4,2)$) preserves the pushed-forward form $B_i := M_{0,i} J M_{0,i}^T$ (one of the 28 non-degenerate forms) and acts transitively on each left coset $U(B_i) \mathrm{Sp}(4,2)$, uniquely reducing $M_{0,i}$ to one of **28** canonical representatives $U(B_i) \in \mathrm{GL}(4,2)$.

---

## 3. Exact Linear-Algebraic Exhaustion (Normalized Variables $Y_j, Z_j, W_j$)

Setting $Y_j := T(A_j)^{-1} M_{j,1}$, $Z_j := T(A_j)^{-1} M_{j,2}$, $W_j := T(A_j)^{-1} M_{j,3}$ (all in $\mathrm{GL}(4,2)$):
- Column $1$ satisfies $\sum_{j=0}^{m-1} A_j Y_j = 0$, $\sum_{j=0}^{m-1} Y_j^T A_j Y_j = J$, and $Y_j + Y_k \in \mathrm{GL}(4,2)$ ($j < k$). Thus $Y_3 = A_3^{-1}(A_0 Y_0 + A_1 Y_1 + A_2 Y_2)$ is uniquely forced.
- For $m = 4$, given valid columns $(0, 1)$, column $2$ satisfies $\sum_{j=0}^3 A_j Z_j = 0$ and $\sum_{j=0}^3 Y_j^T A_j Z_j = 0$. Eliminating $Z_1$ by multiplying the first equation by $Y_1^T$ and adding the second gives $(Y_1^T + Y_2^T) A_2 Z_2 + (Y_1^T + Y_3^T) A_3 Z_3 = (Y_1^T + Y_0^T) A_0 Z_0$. Since $Y_1 + Y_2$ and $A_1, A_2$ are invertible, $Z_2 = Q_0 + P Z_3$ and $Z_1 = R_0 + S Z_3$ are uniquely determined affine functions of $Z_3$, and $Z_3$ need only range over $\{Z \in \mathrm{GL}(4,2) : Z + Z_0,\, Z + Y_3 Y_0^{-1} Z_0 \in \mathrm{GL}(4,2)\}$ ($\approx 1,700$ matrices per $(Y, Z_0)$).
- For each surviving column-2 triple $(Y, Z)$, column $3$ satisfies the $48 \times 48$ binary linear system over $\mathbb{F}_2$ given by cross-isotropy with columns $0, 1, 2$ for each of the $28$ right-gauge choices of $W_0$. `prove_K_cleanroom.c` solves the exact $48 \times 48$ linear system by Gaussian elimination and enumerates the entire affine solution space (all $2^d$ kernel vectors).

---

## 4. Verification Results (`prove_K_cleanroom.c`, Zero Floats, Single-Threaded)

- **Positive control $m = 2$ (`AME(4,4)`):** `12` tuples, `1` orbit, `1` hit, full $2^8$-codeword check passes with `min_wt = 3`, $A_0..A_4 = [1, 0, 0, 60, 195]$ (`0.008 s`).
- **Positive control $m = 3$ (`AME(6,4)`):** `352` tuples, `5` orbits, `3,104` hits (`288, 64, 112, 368, 2272`, identical to Joan `#896`), all `3,104` verified by full $2^{12}$-codeword enumeration with `min_wt = 4`, $A_0..A_6 = [1, 0, 0, 0, 225, 1080, 2790]$ (`0.046 s`).
- **Main theorem $m = 4$ (`(K)`):** `9,600` tuples, `10` orbits (`720, 360, 2160, 1440, 2880, 480, 720, 48, 720, 72`), **`267,980` site-1 nodes** (identical to `#879`, `#885`/`#888`, and `#896`), **`24,234` site-2 nodes passing $1\times 1$ and $2\times 2$ minors** (`712 + 1712 + 176 + 416 + 702 + 2444 + 3640 + 3744 + 1776 + 8912 = 24,234`, identical to Joan `#896`!), **`0` site-2 nodes passing all four $3\times 3$ block minors on columns $(0, 1, 2)$** (showing the obstruction already kills 100% of candidates at column 2 before column 3 is ever formed!), **`0` site-3 nodes / `0` `AME(8,4)` hits** across `11,829,934,592` column-2 evaluations (`294.332 s` single-threaded, `prove_K_m4.log`).
- **Near-miss control (`--relax1`):** Relaxing only ONE balanced 4-site cut out of 35 (the complementary pair of $2\times 2$ minors `cols (1,2), rows (2,3)` and `cols (0,3), rows (0,1)`) immediately yields a verified `34/35`-cut symplectic code (`0.075 s`, `orbit 0`, full $2^{16} = 65,536$-codeword enumeration gives `min_wt = 4`, $A_0..A_8 = [1, 0, 0, 0, 30, 720, 4800, 20880, 39105]`, matching `#888`'s `A_4 = 30`, `prove_K_m4_relax1.log`), confirming the solver genuinely reaches the `AME(8,4)` boundary.
