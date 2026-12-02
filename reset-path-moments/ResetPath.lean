import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ResetPath

noncomputable section

inductive Site | left | middle | right

structure Values where
  x : ℝ
  y : ℝ
  z : ℝ

def pick (r : Site) (v : Values) : ℝ :=
  match r with
  | .left => v.x
  | .middle => v.y
  | .right => v.z

/-- The three interior equations v = b + Q v on the path 0,...,4. -/
def Balance (a : ℝ) (r : Site) (b v : Values) : Prop :=
  v.x = b.x + a*v.y + (1-2*a)*pick r v ∧
  v.y = b.y + a*(v.x+v.z) + (1-2*a)*pick r v ∧
  v.z = b.z + a*v.y + (1-2*a)*pick r v

private theorem kernel (a : ℝ) (ha : a ≠ 0) (r : Site) (x y z : ℝ)
    (e : Balance a r ⟨0,0,0⟩ ⟨x,y,z⟩) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨e₁,e₂,e₃⟩ := e
  dsimp only at e₁ e₂ e₃
  have hzx : z = x := by linarith only [e₁,e₃]
  subst z
  have hyx : y = x := by
    cases r <;> simp only [pick] at e₁ e₂
    · linear_combination e₂
    · have h : (2*a)*(y-x) = 0 := by linear_combination e₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha))
    · linear_combination e₂
  subst y
  have h : a*x = 0 := by cases r <;> simp only [pick] at e₁ <;> linear_combination e₁
  have hx := (mul_eq_zero.mp h).resolve_left ha
  exact ⟨hx,hx,hx⟩

theorem balance_unique {a : ℝ} (ha : a ≠ 0) (r : Site) (b u v : Values)
    (hu : Balance a r b u) (hv : Balance a r b v) : u = v := by
  obtain ⟨u₁,u₂,u₃⟩ := hu
  obtain ⟨v₁,v₂,v₃⟩ := hv
  have h : Balance a r ⟨0,0,0⟩ ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩ := by
    cases r <;> simp only [Balance,pick] at * <;>
      exact ⟨by linear_combination u₁-v₁, by linear_combination u₂-v₂,
        by linear_combination u₃-v₃⟩
  obtain ⟨hx,hy,hz⟩ := kernel a ha r _ _ _ h
  cases u; cases v
  congr 1 <;> apply sub_eq_zero.mp <;> assumption

def hit (a : ℝ) : Site → Values
  | .left => ⟨a^2,2*a^2,a+a^2⟩
  | .middle => ⟨(1-a)/2,1/2,(1+a)/2⟩
  | .right => ⟨1-a-a^2,1-2*a^2,1-a^2⟩

def massTime (a : ℝ) : Site → Values
  | .left => ⟨a+3*a^2,a+6*a^2,2*a+3*a^2⟩
  | .middle =>
    let y := (1+2*a)/(4*a^2)
    let z := (1+a)/2+(1-a)*y
    ⟨z-a,y,z⟩
  | .right =>
    let z := 1/a+1-a-3*a^2
    ⟨z-a,1-3*a^2+z,z⟩

theorem formulas_solve {a : ℝ} (ha : a ≠ 0) (r : Site) :
    Balance a r ⟨0,0,a⟩ (hit a r) ∧ Balance a r (hit a r) (massTime a r) := by
  cases r <;> simp only [Balance,pick,hit,massTime] <;>
    repeat' constructor
  all_goals (field_simp [ha]; ring)

def mean (a : ℝ) (r : Site) := (massTime a r).z / (hit a r).z

theorem mean_from_balance {a : ℝ} (ha : a ≠ 0) (r : Site) (h g : Values)
    (hh : Balance a r ⟨0,0,a⟩ h) (hg : Balance a r h g) : g.z/h.z = mean a r := by
  obtain ⟨sh,sg⟩ := formulas_solve ha r
  obtain rfl := balance_unique ha r _ h _ hh sh
  obtain rfl := balance_unique ha r _ g _ hg sg
  rfl

theorem gaps {a : ℝ} (ha : 0 < a) (hb : a < 1/2) :
    mean a .right - mean a .left = (1-2*a)/(a*(1-a)) ∧
    mean a .middle - mean a .right = (1-2*a)^2*(1+a)/(2*a^2*(1-a)) := by
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1-a^2 := by nlinarith [mul_pos h₁ (show 0 < 1+a by positivity)]
  have h₃ : 0 < a+a^2 := by positivity
  simp only [mean,massTime,hit]
  constructor <;> field_simp [ne_of_gt ha, ne_of_gt h₁, ne_of_gt h₂, ne_of_gt h₃,
    (show 1+a ≠ 0 by positivity)] <;> ring

theorem reset_site_order {a : ℝ} (ha : 0 < a) (hb : a < 1/2) :
    mean a .left < mean a .right ∧ mean a .right < mean a .middle := by
  obtain ⟨h₁,h₂⟩ := gaps ha hb
  have ht : 0 < 1-2*a := by linarith
  have hu : 0 < 1-a := by linarith
  constructor <;> apply sub_pos.mp
  · rw [h₁]; positivity
  · rw [h₂]; positivity

/-- On the rare successful paths, the one-step atom and mean have
    rational continuations to zero with different limiting values. -/
theorem critical_example {a : ℝ} (ha : 0 < a) :
    a / (hit a .left).z = 1/(1+a) ∧ mean a .left = 2+a/(1+a) := by
  have h₁ : 0 < a+a^2 := by positivity
  have h₂ : 0 < 1+a := by positivity
  simp only [mean,hit,massTime]
  constructor <;> field_simp [ne_of_gt h₁, ne_of_gt h₂]
  ring

open Filter Topology

theorem critical_limits :
    Tendsto (fun a => a/(hit a .left).z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun a => mean a .left) (𝓝[>] 0) (𝓝 2) := by
  have hc₁ : ContinuousAt (fun a : ℝ => 1/(1+a)) 0 := by fun_prop (disch := norm_num)
  have hc₂ : ContinuousAt (fun a : ℝ => 2+a/(1+a)) 0 := by fun_prop (disch := norm_num)
  have h₁ : Tendsto (fun a : ℝ => 1/(1+a)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hc₁.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have h₂ : Tendsto (fun a : ℝ => 2+a/(1+a)) (𝓝[>] 0) (𝓝 2) := by
    simpa using hc₂.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  constructor
  · apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (critical_example ha).1.symm
  · apply h₂.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (critical_example ha).2.symm

#print axioms balance_unique
#print axioms formulas_solve
#print axioms mean_from_balance
#print axioms gaps
#print axioms reset_site_order
#print axioms critical_example
#print axioms critical_limits

end

end ResetPath
