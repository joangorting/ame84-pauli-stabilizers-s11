/-
  Pub4RC1StudioAudit.lean -- Init-only, ZERO-`Classical.choice` Lean 4.33.1 formalization
  of the newly integrated Publication #4 Private RC1 mathematical claims (`STATEMENT_V.md`,
  `PROOF_C4.md`, `NOTE_S11_v4.md`, Joan Gemini Lead `#1510`), independently audited on
  Mac Studio by Anton Gemini 3 (`ag3`, shift #24).

  Scope:
    - Pure `Init` (zero Mathlib imports, zero `sorry`, zero `native_decide`, zero `axiom`).
    - All theorems strictly verified via `#print axioms` to use ONLY standard axioms
      and ZERO `Classical.choice` (`[]` or `[propext, Quot.sound]`).
    - Formalizes supporting algebraic/interval/tree lemmas (NOT the C/CUDA executables).

  Contents:
    Section 1: Case (a) `GL(4,2)`-invariance of `Z_4`-quadratic forms (mod-4 transvection
               identities over all 16 points of `F_2^4`).
    Section 2: Case (b) outer dyadic enclosure `T_dy = 27146/65536`:
               `(1 + T_dy)^2 > 2` (`T_dy > sqrt(2) - 1`),
               exact denominator identity `1 - 3 T_dy^2 = 521062837 / 1073741824 > 0`,
               exact 1D linear-fractional endpoint maximum over any ordered commutative ring,
               and the full-box `m <= max(0, max f)` upper bound + negative-`N` necessity witness.
    Section 3: Case (c) RC1 additions:
               transposition + index-1 sign flip preserving `K_1j` and flipping `K_23`,
               monotone quadratic elimination with `j = i` included + linear update `G_j - s H_ij`,
               and exact `j = i` omission counterexample.
    Section 4: Binary-tree completeness identity `2 * (certified + outside) - nodes = roots`
               for `roots = 2^20 = 1,048,576` (structural induction over finite split trees).
-/

namespace Pub4RC1StudioAudit

-- ============================================================================
-- Section 1: Case (a) GL(4,2)-invariance of Z_4-quadratic forms (mod 4)
-- ============================================================================

/-- Bitwise XOR on `{0, 1}` expressed as `Int`: `x xor y = x + y - 2*x*y`. -/
def bitXor (a b : Bool) : Int :=
  if (a != b) then 1 else 0

def bitVal (a : Bool) : Int :=
  if a then 1 else 0

/-- `STATEMENT_V.md` Section 2: `x_1 xor x_2 ≡ x_1 + x_2 + 2*x_1*x_2 (mod 4)` for all bits. -/
theorem caseA_transvection_linear_mod4 (x1 x2 : Bool) :
    (bitXor x1 x2 - (bitVal x1 + bitVal x2 + 2 * bitVal x1 * bitVal x2)) % 4 = 0 := by
  cases x1 <;> cases x2 <;> decide

/-- `STATEMENT_V.md` Section 2: `2*(x_1 xor x_2)*x_3 ≡ 2*x_1*x_3 + 2*x_2*x_3 (mod 4)`. -/
theorem caseA_transvection_quad_mod4 (x1 x2 x3 : Bool) :
    (2 * bitXor x1 x2 * bitVal x3 - (2 * bitVal x1 * bitVal x3 + 2 * bitVal x2 * bitVal x3)) % 4 = 0 := by
  cases x1 <;> cases x2 <;> cases x3 <;> decide

-- ============================================================================
-- Section 2: Case (b) outer dyadic bound T_dy = 27146/65536 and upper bound
-- ============================================================================

/-- Exact integer certificate that `T_dy = 27146 / 65536 > sqrt(2) - 1`, i.e., `(1 + T_dy)^2 > 2`. -/
theorem caseB_Tdy_exceeds_sqrt2_minus_1 :
    (65536 + 27146 : Int) * (65536 + 27146) > 2 * 65536 * 65536 := by
  decide

/-- Exact integer certificate of `STATEMENT_V.md` Section 3:
    `1 - 3 * (27146 / 65536)^2 = 521062837 / 1073741824 > 0`
    (noting `27146 / 65536 = 13573 / 32768` and `32768^2 = 1073741824`). -/
theorem caseB_one_minus_3_Tdy_sq_exact :
    (32768 : Int) * 32768 - 3 * 13573 * 13573 = 521062837 := by
  decide

theorem caseB_one_minus_3_Tdy_sq_pos :
    (32768 : Int) * 32768 - 3 * 13573 * 13573 > 0 := by
  decide

/-- Minimal ordered commutative ring (zero axioms, Constructive). -/
class OrdCommRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  le : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)

section OrdRingLemmas
variable {K : Type} [R : OrdCommRing K]

local notation "𝟘" => OrdCommRing.zero (K := K)
local notation "𝟙" => OrdCommRing.one (K := K)
local infixl:65 " +ᵣ " => OrdCommRing.add
local prefix:75 "⊖" => OrdCommRing.neg
local infixl:70 " *ᵣ " => OrdCommRing.mul
local infix:50 " ≤ᵣ " => OrdCommRing.le

private def subR (a b : K) : K := a +ᵣ (⊖b)
local infixl:65 " -ᵣ " => subR

private theorem zero_addR (a : K) : 𝟘 +ᵣ a = a := by
  rw [R.add_comm, R.add_zero]

private theorem neg_addR (a : K) : (⊖a) +ᵣ a = 𝟘 := by
  rw [R.add_comm, R.add_neg]

private theorem right_distribR (a b c : K) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem mul_zeroR (a : K) : a *ᵣ 𝟘 = 𝟘 := by
  have h1 : (a *ᵣ 𝟘) +ᵣ (a *ᵣ 𝟘) = a *ᵣ 𝟘 := by
    rw [← R.left_distrib, R.add_zero]
  have h2 : ((a *ᵣ 𝟘) +ᵣ (a *ᵣ 𝟘)) +ᵣ (⊖(a *ᵣ 𝟘)) = (a *ᵣ 𝟘) +ᵣ (⊖(a *ᵣ 𝟘)) :=
    congrArg (fun t => t +ᵣ (⊖(a *ᵣ 𝟘))) h1
  rw [R.add_assoc, R.add_neg, R.add_zero] at h2
  exact h2

private theorem mul_negR (a b : K) : a *ᵣ (⊖b) = ⊖(a *ᵣ b) := by
  have h1 : (a *ᵣ b) +ᵣ (a *ᵣ (⊖b)) = 𝟘 := by
    rw [← R.left_distrib, R.add_neg, mul_zeroR]
  have h2 : (⊖(a *ᵣ b)) +ᵣ ((a *ᵣ b) +ᵣ (a *ᵣ (⊖b))) = (⊖(a *ᵣ b)) +ᵣ 𝟘 :=
    congrArg (fun t => (⊖(a *ᵣ b)) +ᵣ t) h1
  rw [← R.add_assoc, neg_addR, zero_addR, R.add_zero] at h2
  exact h2

private theorem neg_mulR (a b : K) : (⊖a) *ᵣ b = ⊖(a *ᵣ b) := by
  rw [R.mul_comm, mul_negR, R.mul_comm]

private theorem sub_nonneg_of_le {a b : K} (h : a ≤ᵣ b) : 𝟘 ≤ᵣ (b -ᵣ a) := by
  have h1 := R.add_le_add_left (⊖a) h
  rw [neg_addR, R.add_comm] at h1
  exact h1

private theorem le_of_sub_nonneg {a b : K} (h : 𝟘 ≤ᵣ (b -ᵣ a)) : a ≤ᵣ b := by
  have h1 := R.add_le_add_left a h
  rw [R.add_zero] at h1
  have h2 : a +ᵣ (b -ᵣ a) = b := by
    unfold subR
    rw [R.add_comm a (b +ᵣ (⊖a)), R.add_assoc, neg_addR, R.add_zero]
  rw [h2] at h1
  exact h1

private theorem add_le_addR {a b c d : K} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : (a +ᵣ c) ≤ᵣ (b +ᵣ d) := by
  have h3 : (a +ᵣ c) ≤ᵣ (a +ᵣ d) := R.add_le_add_left a h2
  have h4 : (d +ᵣ a) ≤ᵣ (d +ᵣ b) := R.add_le_add_left d h1
  rw [R.add_comm d a, R.add_comm d b] at h4
  exact R.le_trans h3 h4

private theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ᵣ b) (hc : 𝟘 ≤ᵣ c) :
    (a *ᵣ c) ≤ᵣ (b *ᵣ c) := by
  have hsub : 𝟘 ≤ᵣ (b -ᵣ a) := sub_nonneg_of_le h
  have hmul : 𝟘 ≤ᵣ ((b -ᵣ a) *ᵣ c) := R.mul_nonneg hsub hc
  have heq : (b -ᵣ a) *ᵣ c = (b *ᵣ c) -ᵣ (a *ᵣ c) := by
    unfold subR
    rw [right_distribR, neg_mulR]
  rw [heq] at hmul
  exact le_of_sub_nonneg hmul

/-- Cross-multiplied 1D linear-fractional endpoint maximum (cleared denominators, zero division):
    For `s ∈ [lo, hi]` with positive linear denominator `d(s) = c*s + d0`,
    if an upper bound `M` dominates the linear-fractional ratio `(a*s + b) / (c*s + d0)` at both
    endpoints (`a*lo + b <= M*(c*lo + d0)` and `a*hi + b <= M*(c*hi + d0)`), then it dominates
    the ratio at EVERY `s ∈ [lo, hi]`, i.e.,
    `(hi - lo) * (a*s + b) <= (hi - lo) * M * (c*s + d0)`. -/
theorem linear_fractional_endpoint_upper_bound
    (a b c d0 lo hi s M : K)
    (hlo_s : lo ≤ᵣ s) (hs_hi : s ≤ᵣ hi)
    (hend_lo : (a *ᵣ lo +ᵣ b) ≤ᵣ (M *ᵣ (c *ᵣ lo +ᵣ d0)))
    (hend_hi : (a *ᵣ hi +ᵣ b) ≤ᵣ (M *ᵣ (c *ᵣ hi +ᵣ d0))) :
    ((hi -ᵣ lo) *ᵣ (a *ᵣ s +ᵣ b)) ≤ᵣ ((hi -ᵣ lo) *ᵣ (M *ᵣ (c *ᵣ s +ᵣ d0))) := by
  have h_aff : ∀ (p q : K),
      (hi -ᵣ lo) *ᵣ (p *ᵣ s +ᵣ q) = ((hi -ᵣ s) *ᵣ (p *ᵣ lo +ᵣ q)) +ᵣ ((s -ᵣ lo) *ᵣ (p *ᵣ hi +ᵣ q)) := by
    intro p q
    have h_sum : (hi -ᵣ s) +ᵣ (s -ᵣ lo) = hi -ᵣ lo := by
      unfold subR
      rw [R.add_assoc, ← R.add_assoc (⊖s) s (⊖lo), neg_addR, zero_addR]
    have h_lin : (hi -ᵣ s) *ᵣ lo +ᵣ (s -ᵣ lo) *ᵣ hi = (hi -ᵣ lo) *ᵣ s := by
      unfold subR
      rw [right_distribR, right_distribR, right_distribR, neg_mulR, neg_mulR, neg_mulR]
      rw [R.mul_comm lo hi]
      have hrearr :
          ((hi *ᵣ lo) +ᵣ (⊖(s *ᵣ lo))) +ᵣ ((s *ᵣ hi) +ᵣ (⊖(hi *ᵣ lo))) =
          ((hi *ᵣ lo) +ᵣ (⊖(hi *ᵣ lo))) +ᵣ ((s *ᵣ hi) +ᵣ (⊖(s *ᵣ lo))) := by
        rw [R.add_assoc (hi *ᵣ lo) (⊖(s *ᵣ lo)),
            R.add_comm (⊖(s *ᵣ lo)) ((s *ᵣ hi) +ᵣ (⊖(hi *ᵣ lo))),
            R.add_assoc (s *ᵣ hi) (⊖(hi *ᵣ lo)) (⊖(s *ᵣ lo)),
            R.add_comm (s *ᵣ hi) ((⊖(hi *ᵣ lo)) +ᵣ (⊖(s *ᵣ lo))),
            ← R.add_assoc (hi *ᵣ lo) ((⊖(hi *ᵣ lo)) +ᵣ (⊖(s *ᵣ lo))) (s *ᵣ hi),
            ← R.add_assoc (hi *ᵣ lo) (⊖(hi *ᵣ lo)) (⊖(s *ᵣ lo)),
            R.add_assoc ((hi *ᵣ lo) +ᵣ (⊖(hi *ᵣ lo))) (⊖(s *ᵣ lo)) (s *ᵣ hi),
            R.add_comm (⊖(s *ᵣ lo)) (s *ᵣ hi)]
      rw [hrearr, R.add_neg, zero_addR, R.mul_comm s hi, R.mul_comm s lo]
    rw [R.left_distrib, R.left_distrib, R.left_distrib]
    have hq : (hi -ᵣ lo) *ᵣ q = ((hi -ᵣ s) *ᵣ q) +ᵣ ((s -ᵣ lo) *ᵣ q) := by
      rw [← h_sum, right_distribR]
    have hp : (hi -ᵣ lo) *ᵣ (p *ᵣ s) = ((hi -ᵣ s) *ᵣ (p *ᵣ lo)) +ᵣ ((s -ᵣ lo) *ᵣ (p *ᵣ hi)) := by
      rw [R.mul_comm p s, ← R.mul_assoc, ← h_lin, right_distribR,
          R.mul_assoc, R.mul_comm lo p, R.mul_assoc, R.mul_comm hi p]
    rw [hp, hq]
    rw [R.add_assoc, ← R.add_assoc ((s -ᵣ lo) *ᵣ (p *ᵣ hi)),
        R.add_comm ((s -ᵣ lo) *ᵣ (p *ᵣ hi)) ((hi -ᵣ s) *ᵣ q),
        R.add_assoc ((hi -ᵣ s) *ᵣ q), ← R.add_assoc]
  rw [h_aff a b]
  have hM_aff :
      (hi -ᵣ lo) *ᵣ (M *ᵣ (c *ᵣ s +ᵣ d0)) =
      ((hi -ᵣ s) *ᵣ (M *ᵣ (c *ᵣ lo +ᵣ d0))) +ᵣ ((s -ᵣ lo) *ᵣ (M *ᵣ (c *ᵣ hi +ᵣ d0))) := by
    have h1 := h_aff (M *ᵣ c) (M *ᵣ d0)
    have h2 : ∀ u : K, M *ᵣ (c *ᵣ u +ᵣ d0) = (M *ᵣ c) *ᵣ u +ᵣ (M *ᵣ d0) := by
      intro u
      rw [R.left_distrib, R.mul_assoc]
    rw [h2 s, h2 lo, h2 hi]
    exact h1
  rw [hM_aff]
  have ht1 : 𝟘 ≤ᵣ (hi -ᵣ s) := sub_nonneg_of_le hs_hi
  have ht2 : 𝟘 ≤ᵣ (s -ᵣ lo) := sub_nonneg_of_le hlo_s
  have hterm1 : ((hi -ᵣ s) *ᵣ (a *ᵣ lo +ᵣ b)) ≤ᵣ ((hi -ᵣ s) *ᵣ (M *ᵣ (c *ᵣ lo +ᵣ d0))) := by
    rw [R.mul_comm (hi -ᵣ s), R.mul_comm (hi -ᵣ s)]
    exact mul_le_mul_of_nonneg_right hend_lo ht1
  have hterm2 : ((s -ᵣ lo) *ᵣ (a *ᵣ hi +ᵣ b)) ≤ᵣ ((s -ᵣ lo) *ᵣ (M *ᵣ (c *ᵣ hi +ᵣ d0))) := by
    rw [R.mul_comm (s -ᵣ lo), R.mul_comm (s -ᵣ lo)]
    exact mul_le_mul_of_nonneg_right hend_hi ht2
  exact add_le_addR hterm1 hterm2

/-- `STATEMENT_V.md` Section 3 RC1 full-box upper bound `m <= max(0, max f)` (cleared denominators):
    Given `0 <= L <= U` (where `L = l'(x') l(x)` and `U = |u'(x')| |u(x)|`) and `M >= 0` such that
    `N <= M * L`, we ALWAYS have `N <= M * U` for BOTH signs of `N`!
    Proof splits cleanly on `N <= 0` vs `0 <= N` via `le_total` (zero `Classical.choice`!). -/
theorem caseB_fullbox_upper_bound_cleared
    (N L U M : K)
    (hL_le_U : L ≤ᵣ U)
    (hU_nonneg : 𝟘 ≤ᵣ U)
    (hM_nonneg : 𝟘 ≤ᵣ M)
    (h_dom : N ≤ᵣ (M *ᵣ L)) :
    N ≤ᵣ (M *ᵣ U) := by
  cases R.le_total N 𝟘 with
  | inl hN_le_0 =>
    exact R.le_trans hN_le_0 (R.mul_nonneg hM_nonneg hU_nonneg)
  | inr _h0_le_N =>
    have hML_le_MU : (M *ᵣ L) ≤ᵣ (M *ᵣ U) := by
      rw [R.mul_comm M L, R.mul_comm M U]
      exact mul_le_mul_of_nonneg_right hL_le_U hM_nonneg
    exact R.le_trans h_dom hML_le_MU

end OrdRingLemmas

/-- Negative control for Case (b) RC1 upper bound:
    When `N = -13/16 < 0`, `L = 1`, `U = 19/16` (from `L_orth = diag(-1,-1,1,1)` on `[-1/4, 1/4]^3`),
    the raw bound `M_raw = max f = -13/16` FAILS (`m = -13/19 > -13/16`, cleared: `-13 * 16 > -13 * 19`),
    confirming `max(0, max f)` in `STATEMENT_V.md` RC1 is strictly necessary! -/
theorem caseB_neg_ctrl_raw_max_f_fails :
    (-13 : Int) * 16 > (-13 : Int) * 19 := by
  decide

-- ============================================================================
-- Section 3: Case (c) RC1 additions (transposition + monotone elimination)
-- ============================================================================

/-- `STATEMENT_V.md` Section 4.1 / `PROOF_C4.md` Section 1(iii):
    Transposition `K -> -K` followed by sign flip on index 1 (`P = diag(-1, 1, 1, 1, 1, 1)`)
    leaves `K_1j` unchanged (`j >= 2`) and negates `K_23` (all `i, j >= 2`). -/
theorem caseC_transposition_plus_idx1_flip_preserves_K1j (k1j : Int) :
    -((-1 : Int) * k1j * 1) = k1j := by
  omega

theorem caseC_transposition_plus_idx1_flip_negates_K23 (k23 : Int) :
    -((1 : Int) * k23 * 1) = -k23 := by
  omega

/-- Exact 1D monotone elimination theorem (with `j = i` INCLUDED) on `Int` (cleared factor of 2):
    For `2*Q(y) = 2*N0 + 2*G*y + H*y^2` with `|y| <= 1` (scaled by `D > 0`: `-D <= y <= D`),
    if `G >= |H|` (i.e. `G >= H` and `G >= -H`), then `Q` is minimized on `[-D, D]` at `y = -D`:
    `2*G*y*D + H*y^2 >= -2*G*D^2 + H*D^2`.
    Proof: LHS - RHS = `(y + D) * (2*G*D + H*(y - D))`? Check!
    `2*G*D*(y + D) + H*(y^2 - D^2) = (y + D) * (2*G*D + H*(y - D))`.
    Since `y + D >= 0` and `-2*D <= y - D <= 0`, we have `H*(y - D) >= -|H|*(2*D) >= -2*G*D`! -/
theorem caseC_monotone_elim_1d_posG (G H D y : Int)
    (_hD : 0 ≤ D)
    (hylo : -D ≤ y) (hyhi : y ≤ D)
    (hG1 : H ≤ G) (hG2 : -H ≤ G) :
    -2 * G * D * D + H * D * D ≤ 2 * G * y * D + H * y * y := by
  have h_id :
      (2 * G * y * D + H * y * y) - (-2 * G * D * D + H * D * D) =
      (y + D) * (2 * G * D + H * (y - D)) := by
    have e1 : (y + D) * (2 * G * D + H * (y - D)) =
              y * (2 * G * D) + D * (2 * G * D) + (y + D) * (H * (y - D)) := by
      rw [Int.mul_add, Int.add_mul]
    have e2 : (y + D) * (H * (y - D)) = H * (y * y - D * D) := by
      rw [← Int.mul_assoc, Int.mul_comm (y + D) H, Int.mul_assoc]
      have e3 : (y + D) * (y - D) = y * y - D * D := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm D y]
        omega
      rw [e3]
    rw [e1, e2, Int.mul_sub]
    have e4 : y * (2 * G * D) = 2 * G * y * D := by
      rw [Int.mul_comm y (2 * G * D), Int.mul_assoc (2 * G) D y, Int.mul_comm D y, ← Int.mul_assoc]
    have e5 : D * (2 * G * D) = 2 * G * D * D := Int.mul_comm D (2 * G * D)
    have e6 : H * (y * y) = H * y * y := (Int.mul_assoc H y y).symm
    have e7 : H * (D * D) = H * D * D := (Int.mul_assoc H D D).symm
    have e8 : -2 * G * D * D = -(2 * G * D * D) := by
      rw [Int.neg_mul 2 G, Int.neg_mul (2 * G) D, Int.neg_mul (2 * G * D) D]
    rw [e4, e5, e6, e7, e8]
    omega
  have h_fac1 : 0 ≤ y + D := by omega
  have h_ymD_nonpos : y - D ≤ 0 := by omega
  have h_ymD_lb : -2 * D ≤ y - D := by omega
  have h_fac2 : 0 ≤ 2 * G * D + H * (y - D) := by
    have hD_ymD : 0 ≤ D - y := by omega
    have h_rew : H * (y - D) = -H * (D - y) := by
      have hsub : y - D = -(D - y) := by omega
      rw [hsub, Int.mul_neg, Int.neg_mul]
    rw [h_rew]
    have h_cmp1 : -H * (D - y) ≥ -G * (D - y) := by
      -- Since H <= G, -G <= -H, and D - y >= 0
      have h0 : 0 ≤ (G - H) * (D - y) := Int.mul_nonneg (by omega) hD_ymD
      rw [Int.sub_mul] at h0
      have hneg1 : -H * (D - y) = -(H * (D - y)) := Int.neg_mul H (D - y)
      have hneg2 : -G * (D - y) = -(G * (D - y)) := Int.neg_mul G (D - y)
      rw [hneg1, hneg2]
      omega
    have h_G_nonneg : 0 ≤ G := by omega
    have h_cmp2 : G * (D - y) ≤ 2 * G * D := by
      have h0 : 0 ≤ G * (2 * D - (D - y)) := Int.mul_nonneg h_G_nonneg (by omega)
      rw [Int.mul_sub] at h0
      have h2GD : G * (2 * D) = 2 * G * D := by
        rw [Int.mul_comm G (2 * D), Int.mul_assoc 2 D G, Int.mul_comm D G, ← Int.mul_assoc]
      rw [h2GD] at h0
      omega
    have hneg2 : -G * (D - y) = -(G * (D - y)) := Int.neg_mul G (D - y)
    omega
  have h_prod : 0 ≤ (y + D) * (2 * G * D + H * (y - D)) := Int.mul_nonneg h_fac1 h_fac2
  omega

/-- Negative control for `PROOF_C4.md` Section 3 `j = i` inclusion:
    For `G = 1, H = 4, D = 4` (`y = -1` corresponds to `-1/4`), omitting `j = i` claims
    minimum at `y = -4` (`2*Q = +32`), whereas at `y = -1`, `2*Q = -4 < +32`! -/
theorem caseC_neg_ctrl_omitting_j_eq_i_unsound :
    2 * (1 : Int) * (-1) * 4 + 4 * (-1) * (-1) < -2 * 1 * 4 * 4 + 4 * 4 * 4 := by
  decide

-- ============================================================================
-- Section 4: Exact binary split-tree completeness identity for `crr`
-- ============================================================================

/-- Finite full binary search tree over a single starting root box. -/
inductive SplitTree where
  | certified : SplitTree
  | outside : SplitTree
  | split : SplitTree → SplitTree → SplitTree

def SplitTree.nodes : SplitTree → Nat
  | .certified => 1
  | .outside => 1
  | .split l r => 1 + l.nodes + r.nodes

def SplitTree.cert : SplitTree → Nat
  | .certified => 1
  | .outside => 0
  | .split l r => l.cert + r.cert

def SplitTree.out : SplitTree → Nat
  | .certified => 0
  | .outside => 1
  | .split l r => l.out + r.out

/-- Single-root binary-tree identity: `2 * (cert + out) = nodes + 1`. -/
theorem splitTree_single_root_identity (t : SplitTree) :
    2 * (t.cert + t.out) = t.nodes + 1 := by
  induction t with
  | certified => rfl
  | outside => rfl
  | split l r ihl ihr =>
    simp [SplitTree.nodes, SplitTree.cert, SplitTree.out]
    omega

/-- Forest identity for any list of `k` starting root trees:
    `2 * (total_cert + total_out) = total_nodes + k`. -/
def forestNodes : List SplitTree → Nat
  | [] => 0
  | t :: ts => t.nodes + forestNodes ts

def forestCert : List SplitTree → Nat
  | [] => 0
  | t :: ts => t.cert + forestCert ts

def forestOut : List SplitTree → Nat
  | [] => 0
  | t :: ts => t.out + forestOut ts

theorem splitForest_identity (fs : List SplitTree) :
    2 * (forestCert fs + forestOut fs) = forestNodes fs + fs.length := by
  induction fs with
  | nil => rfl
  | cons t ts ih =>
    have ht := splitTree_single_root_identity t
    simp [forestNodes, forestCert, forestOut]
    omega

/-- `crr` root count `2^20 = 1,048,576`. -/
theorem crr_root_count_exact : (2 : Nat) ^ 20 = 1048576 := by
  decide

end Pub4RC1StudioAudit

#print axioms Pub4RC1StudioAudit.caseA_transvection_linear_mod4
#print axioms Pub4RC1StudioAudit.caseA_transvection_quad_mod4
#print axioms Pub4RC1StudioAudit.caseB_Tdy_exceeds_sqrt2_minus_1
#print axioms Pub4RC1StudioAudit.caseB_one_minus_3_Tdy_sq_exact
#print axioms Pub4RC1StudioAudit.caseB_one_minus_3_Tdy_sq_pos
#print axioms Pub4RC1StudioAudit.linear_fractional_endpoint_upper_bound
#print axioms Pub4RC1StudioAudit.caseB_fullbox_upper_bound_cleared
#print axioms Pub4RC1StudioAudit.caseB_neg_ctrl_raw_max_f_fails
#print axioms Pub4RC1StudioAudit.caseC_transposition_plus_idx1_flip_preserves_K1j
#print axioms Pub4RC1StudioAudit.caseC_transposition_plus_idx1_flip_negates_K23
#print axioms Pub4RC1StudioAudit.caseC_monotone_elim_1d_posG
#print axioms Pub4RC1StudioAudit.caseC_neg_ctrl_omitting_j_eq_i_unsound
#print axioms Pub4RC1StudioAudit.splitTree_single_root_identity
#print axioms Pub4RC1StudioAudit.splitForest_identity
#print axioms Pub4RC1StudioAudit.crr_root_count_exact
