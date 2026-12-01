import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local sharpness for the four-site exponential chain

The gap factors range independently over `(0, 1/2]`. All four recurrence
equations are exact. The domain excludes constant configurations through
the strict condition `0 < R q`. Distances use the finite product sup metric.

The main theorem is `FourLocal.local_infimum_sixteen_over_135`. The separate
theorem `FourLocal.local_uniform_error` controls the directional approximation
uniformly even when the differences vanish faster than the common drift.
-/

namespace FourLocal

noncomputable section
open scoped BigOperators

abbrev V := Fin 4 → ℝ

def center : V := fun _ => 1 / 2
def gap (q : V) (i : Fin 4) := q i - q (i + 1)
def t (q : V) (i : Fin 4) := (1 - q i) / (1 + q i)
def Closed (q p : V) : Prop := ∀ i, p i + q i * p (i + 1) = 1 - q i
def D (q p : V) := ∑ i, (t q i - p i)
def R (q : V) := ∑ i, (gap q i)^2
def Admissible (q : V) : Prop := ∀ i, 0 < q i ∧ q i ≤ 1 / 2

private def prod4 (q : V) := q 0 * q 1 * q 2 * q 3

private def numerator (a b c d : ℝ) :=
  (1 - a) - a * ((1 - b) - b * ((1 - c) - c * (1 - d)))

def sol (q : V) : V := fun i =>
  numerator (q i) (q (i + 1)) (q (i + 2)) (q (i + 3)) / (1 - prod4 q)

private theorem den_ne (q : V) (hq : Admissible q) : 1 - prod4 q ≠ 0 := by
  have h (i : Fin 4) : q i < 1 := lt_of_le_of_lt (hq i).2 (by norm_num)
  have step {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : b ≤ 1) : a*b < 1 :=
    (mul_le_of_le_one_right ha hb).trans_lt ha'
  have h01 := step (hq 0).1.le (h 0) (h 1).le
  have h012 := step
    (mul_nonneg (hq 0).1.le (hq 1).1.le) h01 (h 2).le
  have h0123 := step
    (mul_nonneg (mul_nonneg (hq 0).1.le (hq 1).1.le) (hq 2).1.le) h012 (h 3).le
  exact sub_ne_zero.mpr (Ne.symm h0123.ne)

theorem sol_closed (q : V) (hq : Admissible q) : Closed q (sol q) := by
  intro i
  have hd := den_ne q hq
  unfold sol
  field_simp [hd]
  fin_cases i <;> norm_num [numerator, prod4, Fin.isValue] <;> ring

private theorem unwind (a b c d x y z w : ℝ)
    (h0 : x + a*y = 1-a) (h1 : y + b*z = 1-b)
    (h2 : z + c*w = 1-c) (h3 : w + d*x = 1-d) :
    x * (1 - a*b*c*d) = numerator a b c d := by
  unfold numerator
  linear_combination h0 - a*h1 + a*b*h2 - a*b*c*h3

theorem closed_eq_sol (q p : V) (hq : Admissible q) (hp : Closed q p) : p = sol q := by
  have e0 := hp 0
  have e1 := hp 1
  have e2 := hp 2
  have e3 := hp 3
  have h0 := unwind _ _ _ _ _ _ _ _ e0 e1 e2 e3
  have h1 := unwind _ _ _ _ _ _ _ _ e1 e2 e3 e0
  have h2 := unwind _ _ _ _ _ _ _ _ e2 e3 e0 e1
  have h3 := unwind _ _ _ _ _ _ _ _ e3 e0 e1 e2
  funext i
  apply (eq_div_iff (den_ne q hq)).2
  fin_cases i <;> norm_num [Fin.isValue, prod4] at * <;> first
  | linear_combination h0
  | linear_combination h1
  | linear_combination h2
  | linear_combination h3

theorem sol_center (i : Fin 4) : sol center i = 1/3 := by
  norm_num [sol, numerator, prod4, center]

theorem continuousAt_sol_center : ContinuousAt sol center := by
  apply continuousAt_pi.2
  intro i
  have hn : ContinuousAt (fun q : V =>
      numerator (q i) (q (i+1)) (q (i+2)) (q (i+3))) center := by
    unfold numerator
    fun_prop
  have hd : ContinuousAt (fun q : V => 1 - prod4 q) center := by
    unfold prod4
    fun_prop
  exact hn.div hd (by norm_num [center, prod4])

-- The difference of endpoint terms cancels when summed around the cycle.
private theorem local_energy (q p : V) (hq : Admissible q) (hp : Closed q p) (i : Fin 4) :
    4 * (t q i - p i) = t q i * (gap p i)^2 +
      ((p i)^2 - 2*p i) - ((p (i+1))^2 - 2*p (i+1)) := by
  have hi := hp i
  have hn : 1 + q i ≠ 0 := by linarith [(hq i).1]
  have pair : p i + p (i+1) = t q i * (2 - (p i - p (i+1))) := by
    unfold t
    field_simp [hn]
    linear_combination 2 * hi
  unfold gap
  linear_combination -(2 + p i - p (i+1)) * pair

theorem energy_identity (q p : V) (hq : Admissible q) (hp : Closed q p) :
    D q p = (∑ i, t q i * (gap p i)^2) / 4 := by
  let g : Fin 4 → ℝ := fun i => (p i)^2 - 2 * p i
  have hs : ∑ i, g (i+1) = ∑ i, g i := by
    simp [Fin.sum_univ_succ]
    ring
  have he : 4 * D q p = (∑ i, t q i * (gap p i)^2) + (∑ i, g i) - ∑ i, g (i+1) := by
    rw [D, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => local_energy q p hq hp i)
  rw [hs] at he
  linarith

end
end FourLocal

open Filter
open scoped Topology

namespace FourLocal

noncomputable section

private def directionNumerator (q x : V) : ℝ :=
  (∑ i, t q i * (x i)^2) / 4

private def directionDenominator (q p x : V) : ℝ :=
  ∑ i, ((x i + q i * x (i+1)) / (1 + p (i+1+1)))^2

private def directions : Set V :=
  {x | ‖x‖ = 1 ∧ ∑ i, x i = 0}

private theorem compact_directions : IsCompact directions := by
  have hsum : Continuous (fun x : V => ∑ i, x i) := by fun_prop
  apply (isCompact_sphere (0 : V) 1).of_isClosed_subset
  · exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_eq hsum continuous_const)
  · intro x hx
    simpa [Metric.mem_sphere, dist_zero_right] using hx.1

-- For zero-sum differences the cross term is minus a square.
private theorem center_spectral (x : V) (hx : ∑ i, x i = 0) :
    (16/135 : ℝ) * directionDenominator center (fun _ => 1/3) x ≤ directionNumerator center x := by
  norm_num [directionDenominator, directionNumerator, center, t, Fin.sum_univ_four, Fin.isValue] at hx ⊢
  ring_nf
  nlinarith [sq_nonneg (x 0 + x 2), congrArg (fun u : ℝ => u * (x 0 + x 2)) hx]

private theorem directionNumerator_pos_center {x : V} (hx : ‖x‖ = 1) :
    0 < directionNumerator center x := by
  have hn : x ≠ 0 := fun h => by simp [h] at hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  apply div_pos _ (by norm_num)
  refine Finset.sum_pos' ?_ ?_
  · intro j _
    exact mul_nonneg (by norm_num [t, center] : 0 ≤ t center j) (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ _, mul_pos (by norm_num [t, center] : 0 < t center i)
      (sq_pos_of_ne_zero hi)⟩

private theorem near_direction (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : V × V in 𝓝 (center, fun _ => (1/3 : ℝ)),
      ∀ x ∈ directions,
        (16/135 - ε) * directionDenominator z.1 z.2 x < directionNumerator z.1 x := by
  apply compact_directions.eventually_forall_of_forall_eventually
  intro x hx
  have hden : ContinuousAt (fun w : (V × V) × V =>
      directionDenominator w.1.1 w.1.2 w.2) ((center, fun _ => (1/3 : ℝ)), x) := by
    unfold directionDenominator
    fun_prop (disch := norm_num)
  have hnum : ContinuousAt (fun w : (V × V) × V => directionNumerator w.1.1 w.2)
      ((center, fun _ => (1/3 : ℝ)), x) := by
    unfold directionNumerator t
    fun_prop (disch := norm_num [center])
  apply Filter.Tendsto.eventually_lt (continuousAt_const.mul hden) hnum
  change (16/135 - ε) * directionDenominator center (fun _ => 1/3) x < directionNumerator center x
  have hs := center_spectral x hx.2
  by_cases h : directionDenominator center (fun _ => 1/3) x = 0
  · rw [h, mul_zero]
    exact directionNumerator_pos_center hx.1
  · have hpos : 0 < directionDenominator center (fun _ => 1/3) x :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Ne.symm h)
    nlinarith [mul_pos hε hpos]

private theorem directionNumerator_smul (q x : V) (c : ℝ) :
    directionNumerator q (c • x) = c^2 * directionNumerator q x := by
  simp only [directionNumerator, Pi.smul_apply, smul_eq_mul, mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

private theorem directionDenominator_smul (q p x : V) (c : ℝ) :
    directionDenominator q p (c • x) = c^2 * directionDenominator q p x := by
  simp only [directionDenominator, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem directions_to_zero_sum (q p : V) (k : ℝ)
    (h : ∀ y ∈ directions, k * directionDenominator q p y < directionNumerator q y)
    (x : V) (hx : ∑ i, x i = 0) :
    k * directionDenominator q p x ≤ directionNumerator q x := by
  by_cases hzero : x = 0
  · subst x
    simp [directionNumerator, directionDenominator]
  have hnorm := norm_pos_iff.mpr hzero
  let c : ℝ := ‖x‖⁻¹
  have hc : 0 < c := inv_pos.mpr hnorm
  have hy : c • x ∈ directions := by
    constructor
    · simp [c, norm_smul, hnorm.ne']
    · simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx]
  have hy' := (h _ hy).le
  rw [directionDenominator_smul, directionNumerator_smul, ← mul_assoc, mul_comm k, mul_assoc] at hy'
  exact le_of_mul_le_mul_left hy' (sq_pos_of_pos hc)

private theorem directionDenominator_gap (q p : V) (hp : Closed q p)
    (hpos : ∀ i, 0 < 1 + p i) : directionDenominator q p (gap p) = R q := by
  unfold directionDenominator R
  apply Finset.sum_congr rfl
  intro i _
  have hd : (gap p i + q i * gap p (i + 1)) / (1 + p (i + 1 + 1)) = -gap q i := by
    apply (div_eq_iff (hpos _).ne').2
    unfold gap
    linear_combination hp i - hp (i+1)
  rw [hd, neg_sq]

theorem local_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ q p : V, Admissible q → Closed q p → 0 < R q →
      dist q center < r → (16/135 : ℝ) - ε ≤ D q p / R q := by
  have hs : sol center = fun _ => (1/3 : ℝ) := funext sol_center
  have hpair : ContinuousAt (fun q : V => (q, sol q)) center :=
    continuousAt_id.prodMk continuousAt_sol_center
  have hdir : ∀ᶠ q : V in 𝓝 center, ∀ x ∈ directions,
      (16/135 - ε) * directionDenominator q (sol q) x < directionNumerator q x := by
    have hnear : ∀ᶠ z : V × V in 𝓝 (center, sol center), ∀ x ∈ directions,
        (16/135 - ε) * directionDenominator z.1 z.2 x < directionNumerator z.1 x := by
      simpa only [hs] using near_direction ε hε
    exact hpair.tendsto.eventually hnear
  have hpos : ∀ᶠ q : V in 𝓝 center, ∀ i, 0 < 1 + sol q i := by
    rw [Filter.eventually_all]
    intro i
    have hi : ContinuousAt (fun q : V => 1 + sol q i) center :=
      continuousAt_const.add ((continuous_apply i).continuousAt.comp continuousAt_sol_center)
    exact Filter.Tendsto.eventually_lt tendsto_const_nhds hi (by norm_num [sol_center])
  have hlocal : ∀ᶠ q : V in 𝓝 center, ∀ p : V, Admissible q → Closed q p → 0 < R q →
      (16/135 : ℝ) - ε ≤ D q p / R q := by
    filter_upwards [hdir, hpos] with q hd hpq
    intro p hq hp hR
    have he := energy_identity q p hq hp
    have heq := closed_eq_sol q p hq hp
    rw [← heq] at hpq hd
    have hzero : ∑ i, gap p i = 0 := by
      norm_num [gap, Fin.sum_univ_four, Fin.isValue]
      ring
    have hi := directions_to_zero_sum q p _ hd (gap p) hzero
    rw [directionDenominator_gap q p hp hpq] at hi
    apply (le_div_iff₀ hR).2
    rw [he]
    exact hi
  obtain ⟨r, hr, hf⟩ := Metric.eventually_nhds_iff.mp hlocal
  exact ⟨r, hr, fun q p hq hp hR hdist => hf hdist p hq hp hR⟩

end
end FourLocal

namespace FourLocal

noncomputable section

/- Two adjacent entries stay at the upper bound, and the other two approach it together. -/
private def witnessQ (z : ℝ) : V := ![1/2, 1/2, z/2, z/2]

private def witnessP (z : ℝ) : V := fun i =>
  (![8 - 4*z + z^2, 8*z - 3*z^2, 16 - 16*z + 5*z^2, 16 - 12*z + z^2] : V) i /
    (16 - z^2)

private def witnessRatio (z : ℝ) : ℝ := 16 * (2-z) / (3*(2+z)*(16-z^2))

private theorem witness_closed (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    Closed (witnessQ z) (witnessP z) := by
  have hden : 16 - z^2 ≠ 0 := by nlinarith [mul_pos hz (sub_pos.mpr hz')]
  intro i
  fin_cases i <;> norm_num [witnessP, witnessQ, Fin.reduceFinMk] <;>
    field_simp [hden] <;> ring

private theorem witness_residual (z : ℝ) : R (witnessQ z) = (1-z)^2/2 := by
  norm_num [R, gap, witnessQ, Fin.sum_univ_four, Fin.reduceFinMk]
  ring

private theorem witness_quotient (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    D (witnessQ z) (witnessP z) / R (witnessQ z) = witnessRatio z := by
  have hden : 16-z^2 ≠ 0 := by nlinarith [mul_pos hz (sub_pos.mpr hz')]
  have hdiff : 1-z ≠ 0 := ne_of_gt (sub_pos.mpr hz')
  have hsum : 1 + z/2 ≠ 0 := by positivity
  have hsum' : 2 + z ≠ 0 := by positivity
  rw [witness_residual]
  norm_num [D, t, witnessP, witnessQ, witnessRatio, Fin.sum_univ_four, Fin.reduceFinMk]
  field_simp [hden, hdiff, hsum, hsum']
  ring

/-- Arbitrarily close admissible, nonconstant four-cycles approach the local coefficient. -/
theorem local_witness (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ q p : V, Admissible q ∧ Closed q p ∧ 0 < R q ∧
      dist q center < r ∧ D q p / R q < (16/135 : ℝ) + ε := by
  have hc : ContinuousAt witnessRatio 1 := by
    unfold witnessRatio
    fun_prop (disch := norm_num)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨h, hh, hsmall⟩ := exists_between (lt_min (lt_min hr hδ) (by norm_num : (0:ℝ) < 1))
  obtain ⟨hrδ, h1⟩ := lt_min_iff.mp hsmall
  obtain ⟨hhr, hhδ⟩ := lt_min_iff.mp hrδ
  let z := 1 - h
  have hz : 0 < z := sub_pos.mpr h1
  have hz' : z < 1 := by dsimp [z]; linarith
  refine ⟨witnessQ z, witnessP z, ?_, witness_closed z hz hz', ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [witnessQ] <;> constructor <;> linarith
  · rw [witness_residual]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hz')) (by norm_num)
  · apply (dist_pi_lt_iff hr).mpr
    intro i
    fin_cases i <;> norm_num [witnessQ, center, Real.dist_eq, z] <;>
      first | exact hr | (rw [abs_lt]; constructor <;> linarith)
  · rw [witness_quotient z hz hz']
    have hd : dist z 1 < δ := by
      rw [Real.dist_eq, abs_lt]; dsimp [z]; constructor <;> linarith
    have hout := hcont hd
    rw [Real.dist_eq, abs_lt] at hout
    have hval : witnessRatio 1 = 16/135 := by norm_num [witnessRatio]
    rw [hval] at hout
    linarith [hout.2]

end

end FourLocal

open Filter
open scoped Topology

namespace FourLocal

/-- Uniform lower bounds and attainable upper approximations determine the
right-hand limit of the infima over shrinking nonempty neighborhoods. -/
private theorem tendsto_neighborhood_infima
    (values : ℝ → Set ℝ) (c : ℝ)
    (low : ∀ ε > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∀ x ∈ values r, c - ε ≤ x)
    (witness : ∀ r > 0, ∀ ε > 0, ∃ x ∈ values r, x < c + ε) :
    Tendsto (fun r => sInf (values r)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, lower⟩ := low (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrδ
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hrδ
  have hl := lower r hr hrδ
  obtain ⟨x, hx, hxlt⟩ := witness r hr (ε / 2) (by positivity)
  have hinf_low := le_csInf (Set.nonempty_of_mem hx) hl
  have hinf_high := csInf_le (show BddBelow (values r) from ⟨c - ε / 2, hl⟩) hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end FourLocal

namespace FourLocal

open Filter
open scoped Topology
noncomputable section

-- On a true difference vector this has the opposite sign to b₀+b₂.
private def parityTerm (q p x : V) : ℝ :=
  (x 0 + q 0 * x 1) / (1 + p 2) +
  (x 2 + q 2 * x 3) / (1 + p 0)

private def modelError (q p x : V) : ℝ :=
  directionNumerator q x / directionDenominator q p x -
    (16/135 : ℝ) * (1 + 4 * parityTerm q p x ^ 2 / directionDenominator q p x)

private theorem positive_center_denominator {x : V} (hx : ‖x‖ = 1) :
    0 < directionDenominator center (fun _ => 1/3) x := by
  have hN := directionNumerator_pos_center hx
  norm_num [directionDenominator, directionNumerator, center, t,
    Fin.sum_univ_four, Fin.isValue] at hN ⊢
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
    sq_nonneg (x 2 + x 3), sq_nonneg (x 3 + x 0)]

private theorem modelError_center (x : V) (hx : x ∈ directions) :
    modelError center (fun _ => 1/3) x = 0 := by
  have h := hx.2
  simp only [Fin.sum_univ_four] at h
  have h3 : x 3 = -(x 0 + x 1 + x 2) := by linarith
  have hden := (positive_center_denominator hx.1).ne'
  unfold modelError
  field_simp [hden]
  norm_num [parityTerm, directionNumerator, directionDenominator, t, center,
    Fin.sum_univ_four, Fin.isValue]
  rw [h3]
  ring

private theorem modelError_smul (q p x : V) (c : ℝ) (hc : c ≠ 0) :
    modelError q p (c • x) = modelError q p x := by
  have hp : parityTerm q p (c • x) = c * parityTerm q p x := by
    simp only [parityTerm, Pi.smul_apply, smul_eq_mul]
    ring
  unfold modelError
  rw [directionNumerator_smul, directionDenominator_smul, hp]
  by_cases hd : directionDenominator q p x = 0
  · simp [hd]
  · field_simp [hc, hd]

private theorem near_modelError (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : V × V in 𝓝 (center, fun _ => (1/3 : ℝ)),
      ∀ x ∈ directions, |modelError z.1 z.2 x| < ε := by
  apply compact_directions.eventually_forall_of_forall_eventually
  intro x hx
  have hc : ContinuousAt (fun w : (V × V) × V =>
      modelError w.1.1 w.1.2 w.2) ((center, fun _ => (1/3 : ℝ)), x) := by
    have hd := (positive_center_denominator hx.1).ne'
    unfold modelError directionNumerator directionDenominator parityTerm t
    fun_prop (disch := first | exact hd | norm_num [center])
  apply Filter.Tendsto.eventually_lt hc.abs tendsto_const_nhds
  simpa only [modelError_center x hx, abs_zero] using hε

/-- For all approaches, including when the differences are arbitrarily
smaller than the common drift, the directional leading term approximates
the original quotient with arbitrarily small absolute error. -/
theorem local_uniform_error (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ q p : V, Admissible q → Closed q p → 0 < R q →
      dist q center < r →
      |D q p / R q - (16/135 : ℝ) * (1 + 4*(gap q 0 + gap q 2)^2/R q)| < ε := by
  have hs : sol center = fun _ => (1/3 : ℝ) := funext sol_center
  have hpair : ContinuousAt (fun q : V => (q, sol q)) center :=
    continuousAt_id.prodMk continuousAt_sol_center
  have hevent := hpair.tendsto.eventually (by simpa only [hs] using near_modelError ε hε)
  have hpos : ∀ᶠ q : V in 𝓝 center, ∀ i, 0 < 1 + sol q i := by
    rw [Filter.eventually_all]
    intro i
    have hi : ContinuousAt (fun q : V => 1 + sol q i) center :=
      continuousAt_const.add ((continuous_apply i).continuousAt.comp continuousAt_sol_center)
    exact Filter.Tendsto.eventually_lt tendsto_const_nhds hi (by norm_num [sol_center])
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hevent.and hpos)
  refine ⟨r, hr, ?_⟩
  intro q p hq hp hR hdist
  obtain ⟨hsmall, hpq⟩ := hb hdist
  have heq := closed_eq_sol q p hq hp
  rw [← heq] at hpq hsmall
  have hd := directionDenominator_gap q p hp hpq
  have hnorm : 0 < ‖gap p‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz] at hd
    simp [directionDenominator] at hd
    linarith
  have hzsum : ∑ i, gap p i = 0 := by
    norm_num [gap, Fin.sum_univ_four, Fin.isValue]
    ring
  have hdir : ‖gap p‖⁻¹ • gap p ∈ directions := by
    constructor
    · simp [norm_smul, hnorm.ne']
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hzsum, mul_zero]
  have hh := hsmall _ hdir
  rw [modelError_smul _ _ _ _ (inv_ne_zero hnorm.ne')] at hh
  have hpar : parityTerm q p (gap p) = -(gap q 0 + gap q 2) := by
    have one (i : Fin 4) : (gap p i + q i * gap p (i+1)) /
        (1+p (i+1+1)) = -gap q i := by
      apply (div_eq_iff (hpq _).ne').2
      unfold gap
      linear_combination hp i - hp (i+1)
    simpa only [parityTerm, ← neg_add, show (0 : Fin 4)+1 = 1 by decide,
      show (1 : Fin 4)+1 = 2 by decide, show (2 : Fin 4)+1 = 3 by decide,
      show (3 : Fin 4)+1 = 0 by decide] using congrArg₂ (· + ·) (one 0) (one 2)
  have hnum : directionNumerator q (gap p) = D q p := (energy_identity q p hq hp).symm
  simpa only [modelError, hnum, hd, hpar, neg_sq] using hh

end
end FourLocal

open Filter
open scoped Topology

namespace FourLocal

/-- Actual quotient values on a positive-radius neighborhood; the admissible
domain excludes zero gaps and the zero denominator. The period is four, and
there is no prescribed product of the four gap factors. -/
def quotientValues (r : ℝ) : Set ℝ :=
  {x | ∃ q : V, Admissible q ∧ 0 < R q ∧ dist q center < r ∧
    D q (sol q) / R q = x}

/-- Eliminating the unique periodic solution gives exactly the same set
as allowing every solution of the four original recurrence equations. -/
theorem mem_quotientValues_iff (r x : ℝ) :
    x ∈ quotientValues r ↔ ∃ q p : V, Admissible q ∧ Closed q p ∧
      0 < R q ∧ dist q center < r ∧ D q p / R q = x := by
  constructor
  · rintro ⟨q, hq, hR, hr, hx⟩
    exact ⟨q, sol q, hq, sol_closed q hq, hR, hr, hx⟩
  · rintro ⟨q, p, hq, hp, hR, hr, hx⟩
    rw [closed_eq_sol q p hq hp] at hx
    exact ⟨q, hq, hR, hr, hx⟩

/-- The sharp *local* neighborhood-infimum limit at the upper equal-gap
point. The radius approaches zero from above; each neighborhood allows all
four positive factors to vary independently up to one half. -/
theorem local_infimum_sixteen_over_135 :
    Tendsto (fun r : ℝ => sInf (quotientValues r))
      (𝓝[>] (0 : ℝ)) (𝓝 (16 / 135 : ℝ)) := by
  apply tendsto_neighborhood_infima
  · intro ε hε
    obtain ⟨δ, hδ, hl⟩ := local_lower ε hε
    refine ⟨δ, hδ, ?_⟩
    intro r _hr hrδ x hx
    obtain ⟨q, p, hq, hp, hR, hdist, rfl⟩ := (mem_quotientValues_iff r x).mp hx
    exact hl q p hq hp hR (lt_trans hdist hrδ)
  · intro r hr ε hε
    obtain ⟨q, p, hq, hp, hR, hd, hupper⟩ := local_witness r ε hr hε
    exact ⟨_, (mem_quotientValues_iff r _).mpr ⟨q, p, hq, hp, hR, hd, rfl⟩, hupper⟩

#print axioms local_lower
#print axioms local_witness
#print axioms local_uniform_error
#print axioms local_infimum_sixteen_over_135

end FourLocal
