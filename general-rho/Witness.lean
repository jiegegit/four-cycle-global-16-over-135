import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An upper approximation to the infimum of the four-site recurrence.
The last theorem accepts the global lower inequality as an explicit hypothesis. -/

namespace FourRho
noncomputable section
open scoped BigOperators Topology

abbrev V := Fin 4 → ℝ
def Closed (q p : V) := ∀ i, p i + q i * p (i + 1) = 1 - q i
def Admissible (r : ℝ) (q : V) := ∀ i, 0 < q i ∧ q i ≤ r
def D (q p : V) := ∑ i, ((1 - q i) / (1 + q i) - p i)
def R (q : V) := ∑ i, (q i - q (i + 1)) ^ 2
def values (r : ℝ) : Set ℝ :=
  {x | ∃ q p : V, Admissible r q ∧ Closed q p ∧ 0 < R q ∧ D q p / R q = x}

private def site (q : V) (i : Fin 4) := (1 - q i) / (1 + q i)

private theorem local_energy (r : ℝ) (q p : V) (hq : Admissible r q) (hp : Closed q p)
    (i : Fin 4) : 4 * (site q i - p i) = site q i * (p i - p (i+1))^2 +
      ((p i)^2 - 2*p i) - ((p (i+1))^2 - 2*p (i+1)) := by
  have hn : 1 + q i ≠ 0 := by linarith [(hq i).1]
  have pair : p i + p (i+1) = site q i * (2 - (p i - p (i+1))) := by
    unfold site
    field_simp [hn]
    linear_combination 2 * hp i
  linear_combination -(2 + p i - p (i+1)) * pair

theorem values_nonnegative (r : ℝ) (hr : r < 1) : ∀ x ∈ values r, 0 ≤ x := by
  rintro _ ⟨q, p, hq, hp, hR, rfl⟩
  apply div_nonneg _ hR.le
  let g : Fin 4 → ℝ := fun i => (p i)^2 - 2 * p i
  have hs : ∑ i, g (i+1) = ∑ i, g i := by simp [Fin.sum_univ_succ]; ring
  have he : 4 * D q p = (∑ i, site q i * (p i - p (i+1))^2) +
      (∑ i, g i) - ∑ i, g (i+1) := by
    rw [D, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => local_energy r q p hq hp i)
  have hsum : 0 ≤ ∑ i, site q i * (p i - p (i+1))^2 := by
    apply Finset.sum_nonneg
    intro i _
    have ht : 0 ≤ site q i := div_nonneg (by linarith [(hq i).2]) (by linarith [(hq i).1])
    exact mul_nonneg ht (sq_nonneg _)
  rw [hs] at he
  linarith

def candidate (r : ℝ) := (1 - r) / ((1 + r)^3 * (1 + r^2))
def pairQ (r s : ℝ) : V := ![r, r, s, s]

private def expanded (a b c d : ℝ) :=
  (1 - a) - a * ((1 - b) - b * ((1 - c) - c * (1 - d)))

def pairP (r s : ℝ) : V := fun i =>
  (![expanded r r s s, expanded r s s r, expanded s s r r, expanded s r r s] : V) i /
    (1 - r^2*s^2)

def pairRatio (r s : ℝ) := (1-r)*(1-s) / ((1+r)*(1+s)*(1-r^2*s^2))

private theorem denom_pos (r s : ℝ) (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1) :
    0 < 1 - r^2*s^2 := by
  have hr0 := hs.trans_le hsr
  have hrs : r*s < 1 := (mul_lt_mul_of_pos_left (hsr.trans_lt hr) hr0).trans_le (by simpa using hr.le)
  have hrs0 : 0 < r*s := mul_pos hr0 hs
  nlinarith [mul_pos (sub_pos.mpr hrs) (show 0 < 1 + r*s by positivity)]

theorem pair_closed (r s : ℝ) (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1) :
    Closed (pairQ r s) (pairP r s) := by
  have hden := (denom_pos r s hs hsr hr).ne'
  have hswap : 1 - s^2*r^2 ≠ 0 := by simpa only [mul_comm] using hden
  intro i
  fin_cases i <;> norm_num [pairQ, pairP, Fin.reduceFinMk, expanded] <;>
    field_simp [hden, hswap] <;> ring

theorem pair_residual (r s : ℝ) : R (pairQ r s) = 2*(r-s)^2 := by
  norm_num [R, pairQ, Fin.sum_univ_four, Fin.reduceFinMk]
  ring

theorem pair_quotient (r s : ℝ) (hs : 0 < s) (hsr : s < r) (hr : r < 1) :
    D (pairQ r s) (pairP r s) / R (pairQ r s) = pairRatio r s := by
  have hden := (denom_pos r s hs hsr.le hr).ne'
  have hdiff := (sub_pos.mpr hsr).ne'
  have hr0 := hs.trans hsr
  have hrp : 1 + r ≠ 0 := by positivity
  have hsp : 1 + s ≠ 0 := by positivity
  rw [pair_residual]
  norm_num [D, pairQ, pairP, Fin.sum_univ_four, Fin.reduceFinMk, expanded, pairRatio]
  field_simp [hden, hdiff, hrp, hsp]
  ring

private theorem continuous_pairRatio (r : ℝ) (hr0 : 0 < r) (hr : r < 1) :
    ContinuousAt (pairRatio r) r := by
  have hden := denom_pos r r hr0 le_rfl hr
  unfold pairRatio
  fun_prop (disch := positivity)

theorem pairRatio_diag (r : ℝ) (hr0 : 0 < r) (hr : r < 1) :
    pairRatio r r = candidate r := by
  have hden := (denom_pos r r hr0 le_rfl hr).ne'
  have hdiag : 1 - r^4 ≠ 0 := by
    convert hden using 1
    ring
  have hrp : 1 + r ≠ 0 := by positivity
  have hrp2 : 1 + r^2 ≠ 0 := by positivity
  unfold pairRatio candidate
  field_simp [hden, hdiag, hrp, hrp2]
  ring

/-- The actual quotient, including the recurrence solution, along the one-sided path. -/
theorem pair_limit (r : ℝ) (hr0 : 0 < r) (hr : r < 1) :
    Filter.Tendsto (fun s => D (pairQ r s) (pairP r s) / R (pairQ r s))
      (𝓝[<] r) (𝓝 (candidate r)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (continuous_pairRatio r hr0 hr) ε hε
  refine ⟨min δ r, lt_min hδ hr0, ?_⟩
  intro s hsr hdist
  change s < r at hsr
  obtain ⟨hsδ, hsclose⟩ := lt_min_iff.mp hdist
  rw [Real.dist_eq, abs_lt] at hsclose
  have hs : 0 < s := by linarith [hsclose.1]
  rw [pair_quotient r s hs hsr hr, ← pairRatio_diag r hr0 hr]
  exact hcont hsδ

/-- A legal point in any specified left-neighborhood has quotient within ε. -/
theorem attainable (r η ε : ℝ) (hr0 : 0 < r) (hr : r < 1) (hη : 0 < η) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ r-s < η ∧
      D (pairQ r s) (pairP r s) / R (pairQ r s) ∈ values r ∧
      |D (pairQ r s) (pairP r s) / R (pairQ r s) - candidate r| < ε := by
  obtain ⟨δ, hδ, hall⟩ := Metric.tendsto_nhdsWithin_nhds.mp (pair_limit r hr0 hr) ε hε
  obtain ⟨h, hh, hsmall⟩ := exists_between (lt_min (lt_min hδ hη) hr0)
  obtain ⟨hδη, hhr⟩ := lt_min_iff.mp hsmall
  obtain ⟨hhδ, hhη⟩ := lt_min_iff.mp hδη
  let s := r-h
  have hs : 0 < s := sub_pos.mpr hhr
  have hsr : s < r := by dsimp [s]; linarith
  have heq : r-s = h := by dsimp [s]; ring
  refine ⟨s, hs, hsr, heq ▸ hhη, ?_, ?_⟩
  · refine ⟨pairQ r s, pairP r s, ?_, pair_closed r s hs hsr.le hr, ?_, rfl⟩
    · intro i
      fin_cases i <;> norm_num [pairQ] <;> first | exact hr0 | exact ⟨hs, hsr.le⟩
    · rw [pair_residual]
      exact mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hsr))
  · have hd : dist s r < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsr)]
      linarith
    exact (Real.dist_eq _ _) ▸ hall hsr hd

theorem infimum_upper (r : ℝ) (hr0 : 0 < r) (hr : r < 1) :
    sInf (values r) ≤ candidate r := by
  by_contra! hl
  obtain ⟨_, _, _, _, hx, hclose⟩ :=
    attainable r 1 (sInf (values r) - candidate r) hr0 hr (by norm_num) (sub_pos.mpr hl)
  have hle := csInf_le (show BddBelow (values r) from ⟨0, values_nonnegative r hr⟩) hx
  have hh := (abs_lt.mp hclose).2
  linarith

/-- The separate global lower certificate supplies precisely the hypothesis below. -/
theorem infimum_eq_of_lower (r : ℝ) (hr0 : 0 < r) (hr : r < 1)
    (lower : ∀ x ∈ values r, candidate r ≤ x) : sInf (values r) = candidate r := by
  obtain ⟨_, _, _, _, hmem, _⟩ := attainable r 1 1 hr0 hr (by norm_num) (by norm_num)
  exact le_antisymm (infimum_upper r hr0 hr) (le_csInf (Set.nonempty_of_mem hmem) lower)

theorem baseline : candidate (1/2) = 16/135 := by norm_num [candidate]

#print axioms pair_closed
#print axioms pair_residual
#print axioms pair_quotient
#print axioms pair_limit
#print axioms attainable
#print axioms values_nonnegative
#print axioms infimum_upper
#print axioms infimum_eq_of_lower
#print axioms baseline

end
end FourRho
