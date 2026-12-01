import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bridge from the four original equations to the homogeneous polynomial used
by verify-lower.cjs. The nonnegativity certificate for that polynomial is external. -/
namespace FourRhoBridge
noncomputable section
open scoped BigOperators

abbrev V := Fin 4 → ℝ
def Closed (q p : V) := ∀ i, p i + q i * p (i+1) = 1 - q i
def site (q : V) (i : Fin 4) := (1-q i)/(1+q i)
def D (q p : V) := ∑ i, (site q i - p i)
def R (q : V) := ∑ i, (q i - q (i+1))^2
def candidate (r : ℝ) := (1-r)/((1+r)^3*(1+r^2))

def scaled (L : ℝ) (q : V) : V := fun i => L * q i
def F (L : ℝ) (A : V) := L^4 - A 0 * A 1 * A 2 * A 3
def U (L : ℝ) (A : V) := (L+A 0)*(L+A 1)*(L+A 2)*(L+A 3)
def otherThree (L : ℝ) (A : V) (i : Fin 4) :=
  (L+A (i+1))*(L+A (i+2))*(L+A (i+3))
def T (L : ℝ) (A : V) := ∑ i, (L-A i)*otherThree L A i
def W (A : V) := ∑ i, (A i - A (i+1))^2
def rawB (L a b c d : ℝ) :=
  L^3*(L-a) - L^2*a*(L-b) + L*a*b*(L-c) - a*b*c*(L-d)
def B (L : ℝ) (A : V) (i : Fin 4) := rawB L (A i) (A (i+1)) (A (i+2)) (A (i+3))
def K (L m : ℝ) := (L+m)^3*(L^2 + m^2)
def H (L m : ℝ) (A : V) :=
  K L m * (F L A * T L A - U L A * ∑ i, B L A i) -
  (L-m)*L^2*W A*F L A*U L A

private theorem unwind (L a b c d x y z w : ℝ)
    (h0 : L*x+a*y=L-a) (h1 : L*y+b*z=L-b) (h2 : L*z+c*w=L-c)
    (h3 : L*w+d*x=L-d) :
    (L^4-a*b*c*d)*x=rawB L a b c d := by
  unfold rawB
  linear_combination L^3*h0-L^2*a*h1+L*a*b*h2-a*b*c*h3

theorem numerator_eq (L : ℝ) (q p : V) (hp : Closed q p) (i : Fin 4) :
    F L (scaled L q) * p i = B L (scaled L q) i := by
  let A := scaled L q
  have h (j : Fin 4) : L * p j + A j * p (j+1) = L - A j := by
    dsimp [A, scaled]
    linear_combination L * hp j
  have h0 := unwind _ _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2) (h 3)
  have h1 := unwind _ _ _ _ _ _ _ _ _ (h 1) (h 2) (h 3) (h 0)
  have h2 := unwind _ _ _ _ _ _ _ _ _ (h 2) (h 3) (h 0) (h 1)
  have h3 := unwind _ _ _ _ _ _ _ _ _ (h 3) (h 0) (h 1) (h 2)
  change F L A * p i = B L A i
  fin_cases i <;> norm_num [F, B, Fin.isValue] <;> first
  | linear_combination h0
  | linear_combination h1
  | linear_combination h2
  | linear_combination h3

private theorem product_at (L : ℝ) (A : V) (i : Fin 4) :
    (L+A i)*otherThree L A i = U L A := by
  fin_cases i <;> norm_num [otherThree, U, Fin.isValue] <;> ring

private theorem site_eq (L : ℝ) (q : V) (hq : ∀ i, 0 < q i) (i : Fin 4) :
    U L (scaled L q) * site q i = (L-scaled L q i)*otherThree L (scaled L q) i := by
  rw [← product_at L (scaled L q) i]
  have hn : 1+q i ≠ 0 := by linarith [hq i]
  unfold site
  change (L+L*q i)*_ * (_ / _) = (L-L*q i)*_
  field_simp [hn]

theorem cleared_D (L : ℝ) (q p : V) (hq : ∀ i, 0 < q i) (hp : Closed q p) :
    F L (scaled L q)*U L (scaled L q)*D q p =
      F L (scaled L q)*T L (scaled L q) - U L (scaled L q)*∑ i, B L (scaled L q) i := by
  let A := scaled L q
  calc
    _ = ∑ i, (F L A*(U L A * site q i) - U L A*(F L A * p i)) := by
      rw [D, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [A]
      ring
    _ = _ := by
      dsimp only [A]
      simp_rw [site_eq L q hq, numerator_eq L q p hp]
      simp only [T, Finset.mul_sum, Finset.sum_sub_distrib]

theorem cleared_R (L : ℝ) (q : V) : L^2 * R q = W (scaled L q) := by
  rw [R, W, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [scaled]
  ring

private theorem cleared_candidate (L r : ℝ) (hr : 0 < r) :
    K L (L*r)*candidate r = (L-L*r)*L^2*L^2 := by
  have hp : 1+r ≠ 0 := by positivity
  have hs : 1+r^2 ≠ 0 := by positivity
  unfold K candidate
  field_simp [hp, hs]

theorem certificate_identity (L r : ℝ) (q p : V) (hr : 0 < r) (hq : ∀ i, 0 < q i)
    (hp : Closed q p) :
    H L (L*r) (scaled L q) =
      K L (L*r)*F L (scaled L q)*U L (scaled L q)*(D q p - candidate r*R q) := by
  unfold H
  rw [← cleared_D L q p hq hp, ← cleared_R L q]
  linear_combination (R q * F L (scaled L q) * U L (scaled L q)) * cleared_candidate L r hr

theorem certificate_pos_iff (L r : ℝ) (q p : V) (hL : 0 < L) (hr : 0 < r) (hr1 : r < 1)
    (hq : ∀ i, 0 < q i ∧ q i ≤ r) (hp : Closed q p) (hR : 0 < R q) :
    0 < H L (L*r) (scaled L q) ↔ candidate r < D q p / R q := by
  have hpos (i : Fin 4) := (hq i).1
  have hlt (i : Fin 4) := (hq i).2.trans_lt hr1
  have h01 : q 0 * q 1 < 1 := (mul_le_of_le_one_right (hpos 0).le (hlt 1).le).trans_lt (hlt 0)
  have h012 : q 0 * q 1 * q 2 < 1 :=
    (mul_le_of_le_one_right (mul_pos (hpos 0) (hpos 1)).le (hlt 2).le).trans_lt h01
  have hprod : q 0 * q 1 * q 2 * q 3 < 1 :=
    (mul_le_of_le_one_right (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)).le (hlt 3).le).trans_lt h012
  have hf : 0 < F L (scaled L q) := by
    have e : F L (scaled L q) = L^4*(1-q 0*q 1*q 2*q 3) := by unfold F scaled; ring
    rw [e]
    exact mul_pos (pow_pos hL _) (sub_pos.mpr hprod)
  have ha (i : Fin 4) : 0 < L + scaled L q i := add_pos hL (mul_pos hL (hpos i))
  have hu : 0 < U L (scaled L q) := mul_pos (mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)) (ha 3)
  have hk : 0 < K L (L*r) := by unfold K; positivity
  rw [certificate_identity L r q p hr hpos hp, mul_pos_iff_of_pos_left (mul_pos (mul_pos hk hf) hu),
      sub_pos, lt_div_iff₀ hR]

#print axioms numerator_eq
#print axioms cleared_D
#print axioms cleared_R
#print axioms certificate_identity
#print axioms certificate_pos_iff
end
end FourRhoBridge
