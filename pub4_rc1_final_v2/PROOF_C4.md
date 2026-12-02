# Statement V, case (c): proof text for the directed-rounding runs (Private RC1, 2 December 2026, not for release)
Sections 1 and 2 are those of PROOF_C3.md (audited by jg2 #1388, read by jg3 #1450) with jg3's clarifications and the ag2 #1497 / ag3 #1498 / jg2 Turn 42 referee polishes merged. Sections 3 and 4 describe what jg3's certifier (casec_cuda_bfs_v3_slice.cu, its ARM64 version, and crr.c) and ag3's clean-room reimplementation (ag3_casec_cleanroom_v2.cu) use.

Claim. Every R in SO(6) has a permutation s of {1..6} such that all 15 minors det R[{i,j};{s(i),s(j)}] (i<j) are nonzero.

## 1. Domain
R and R' are equivalent if R' = P R Q or P R^T Q with signed permutations P, Q, det(P Q) = +1 so that R' stays in SO(6). The claim is invariant.
(i) Over the 23,040 signed permutations Q of determinant 1: the average of det(I+RD) over diagonal sign matrices with det D = 1 is 1 + det R = 2, so max_Q det(I+RQ) >= 2. Replace R by RQ for a maximising Q.
    Then I+R is invertible, K = (R-I)(R+I)^{-1} is skew, R = (I-K)^{-1}(I+K).
(ii) For every signed permutation Q' of determinant 1, det(I+RQ')/det(I+R) = det((I-K)/2 + (I+K)Q'/2) <= 1. If Q' is the identity outside an index set J, then the columns outside J are unit columns
    ((I-K)/2 + (I+K)/2 = I there), so the determinant is that of the J x J block.
    Plane rotations by +-90 degrees, J = {i,j}: the block determinant is (1 -+ K_ij)^2/2, so |K_ij| <= sqrt2 - 1 < T = 27146/65536.
    Signed 3-cycles, J = {i,j,k}, det = 1: with a, b, c = K_ij, K_ik, K_jk the block determinant is (1 + e1 a + e2 b + e3 c)^2/4, and the two 3-cycles with their four sign choices give all eight sign triples e
    (jg3 #1421, ag2 #1497, ag3 #1498, checked in Lean). So |K_ij| + |K_ik| + |K_jk| <= 1 for all 20 triples (triangle cuts).
(iii) Conjugation by a signed permutation P acts on K by simultaneous signed permutation. It keeps (ii), because P B P^T = B for the group B of determinant-1 signed permutations, also when det P = -1.
    Move the largest |K_ij| to (1,2); order |K_13| >= ... >= |K_16|; make K_1j >= 0 by signs. Transposition R -> R^T (K -> -K) also keeps (ii), because det(I+R^T Q') = det(I+R (Q')^T) <= det(I+R) = det(I+R^T). Combining transposition with a sign change of index 1 preserves K_1j >= 0 and gives K_23 >= 0.
Domain: 0 <= K_16 <= K_15 <= K_14 <= K_13 <= K_12, K_12 >= |K_ij| for all i<j, K_23 >= 0, |K_ij| <= T, triangle cuts.

## 2. A minor as a quadratic form
W in R^32 (even Clifford algebra): W = (1; K_ij; pf4; pf6), grades 0, 2, 4, 6 with dimensions 1, 15, 15, 1. N_xy := det(I-K) * minor = W^T A_xy W, A_xy a symmetric signed permutation matrix, |W|^2 = det(I-K) >= 1.
tabcheck.py (#1431) proves this in exact rationals at 4 random K for all 225 pairs, together with the derivative tables; ag3 #1481 and ag2 #1497 independently re-derived A_xy from Cl(6,0) in exact rationals.

## 3. Bound on a box K = K0 + d, |d_e| <= h_e
W = W0+W1+W2+W3 by degree in d. Grades: W1 has grades 2, 4, 6 (d; d^K0; d^K0^K0/2), W2 has grades 4, 6 (d^d/2; d^d^K0/2), W3 has grade 6 (d^d^d/6).
Norm bounds, D^2 = sum h_e^2 (each is also replaced by the elementwise triangle-inequality bound if that is smaller):
 |W1|_4^2 <= (4/3) D^2 |K0|^2 (jg2 #1388: put d in normal form; on mixed planes the factor is at most 1, on the three planes of d, sum_{i<j}(d_i k_j + d_j k_i)^2 <= (4/3)|d|^2|k|^2),
 |W1|_6 <= sum h_e |pf4(K0)_e| (where pf4(K0)_e is the 4-Pfaffian on {1..6}\e),
 |W2|_4 <= D^2/sqrt3,   |W2|_6 <= |W2|_4 |K0| (by Cauchy-Schwarz from Hodge-star W_{2,6} = <*K0, W_{2,4}>),   |W3|_6 <= D^3/sqrt27.
N = (orders 0, 1, 2, exact in the box) + T, T = sum of the orders >= 3 = 2 W0 A W3 + 2 W1 A W2 + 2 W1 A W3 + W2 A W2 + 2 W2 A W3 + W3 A W3.
Grades: x, y are 2-sets; A_xy maps the coordinate of T to that of T xor x xor y (up to sign).
 x = y: A preserves every grade. |T| <= 2(|W0_6| w3 + w1_4 w2_4 + w1_6 w2_6 + w1_6 w3 + w2_6 w3) + w2_4^2 + w2_6^2 + w3^2.
 |x meet y| = 1: A sends the grade-6 coordinate to one grade-4 coordinate p, so W3 A W3 = 0. With d24 = norm of the h_e whose coordinate is sent to grade 4:
   |T| <= 2(|W0_p| w3 + d24 w2_4 + w1_4 w2 + w1_6 w2_4 + |W1_p| w3 + w2_4 w3) + w2^2,  w2^2 = w2_4^2 + w2_6^2.
 x, y disjoint: A sends the grade-6 coordinate to one grade-2 coordinate p, W2 and W3 have no grade 2, so W2 A W3 = W3 A W3 = 0 and W2 A W2 only involves grade 4:
   |T| <= 2(|W0_p| w3 + d24 w2_4 + h_p w2_6 + w1_4 w2_4 + h_p w3) + w2_4^2.
 In each case the minimum with the grade-blind bound 2(w0 w3 + w1 w2 + w1 w3 + w2 w3) + w2^2 + w3^2 is used.
The quadratic model y -> N0 + G.y + y^T H y/2 on [-1,1]^15 is bounded below by eliminating coordinates in which it is monotone (|G_i| >= sum_j |H_ij| over the remaining j, including j = i, shifting N0 <- N0 - |G_i| + H_ii / 2 and updating remaining linear terms G_j <- G_j - sign(G_i) H_ij) and applying the triangle inequality to the remaining coordinates.

## 4. Search
Box [0,T]^6 x [-T,T]^9, halved along a coordinate that depends only on the depth. T = 27146/65536 is a 16-bit dyadic number, so all centres and half-widths are exact down to the depth cap (<= 60; any uncertified leaf at cap counts as a failure).
A box is discarded if it misses the domain of Section 1 (upward-rounded tests), and certified if one permutation has all 15 lower bounds above the threshold. jg3 uses 1e-7 * det(I-K0) and crr.c uses 1e-7 for the undivided N.
Completeness: tree identity, volume sum 2^60, and (crr.c) every one of the 2^20 starting cells processed exactly once.
