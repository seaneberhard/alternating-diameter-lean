import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing from a family of volume bounds to one trace bound

Reach x p means that the trace at height x can be obtained at
exponent p, allowing arbitrarily small fixed slack. Volume at height
y is independently available at exponent cost y. The one-step rule
charges half the increase in height after taking the more expensive
input. A family growing at least this fast absorbs the charge.
-/
namespace Ten.Multiscale
variable (Reach : ℝ → ℝ → Prop) (cost : ℝ → ℝ)
    (mono : ∀ x p q, p ≤ q → Reach x p → Reach x q)
    {v y : ℝ}
    (step : ∀ x z p, v ≤ x → x < z → z ≤ y → Reach x p →
      Reach z (max p (cost z) + (z-x)/2))
    (slope : ∀ x z, v ≤ x → x ≤ z → z ≤ y →
      cost x + (z-x)/2 ≤ cost z)

include mono step slope in
theorem mesh {d : ℝ} (hd : 0 < d) (initial : Reach v (cost v))
    (n : ℕ) (z : ℝ) (hv : v ≤ z) (hz : z ≤ y)
    (hh : z ≤ v + (n : ℝ) * d) :
    Reach z (cost z + d/2) := by
  induction n generalizing z with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero] at hh
    rw [le_antisymm hh hv]
    exact mono _ _ _ (by linarith) initial
  | succ n ih =>
    by_cases hl : z ≤ v + d
    · rcases hv.eq_or_lt with he|hlt
      · subst z
        exact mono _ _ _ (by linarith) initial
      have h := step v z (cost v) le_rfl hlt hz initial
      rw [max_eq_right (by linarith [slope v z le_rfl hv hz] : cost v ≤ cost z)] at h
      exact mono _ _ _ (by linarith) h
    · rw [Nat.cast_succ, add_mul, one_mul] at hh
      have hv' : v ≤ z - d := by linarith
      have hz' : z - d < z := by linarith
      have h := ih (z-d) hv' (hz'.le.trans hz) (by linarith)
      have h' := step (z-d) z _ hv' hz' hz h
      have hcost : cost (z-d) + d/2 ≤ cost z :=
        by linarith [slope _ z hv' hz'.le hz]
      rw [max_eq_right hcost] at h'
      exact mono _ _ _ (by linarith) h'

include mono step slope in
theorem arbitrary_slack (hv : v ≤ y) (initial : Reach v (cost v))
    {ε : ℝ} (hε : 0 < ε) : Reach y (cost y + ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-v) / ε)
  have hh := (div_lt_iff₀ hε).mp hn
  have h := mesh Reach cost mono step slope hε initial n y hv le_rfl (by linarith)
  exact mono _ _ _ (by linarith) h

noncomputable def route (B w a z : ℝ) : ℝ := B + a*z/2 + w*(z-a*z)

theorem route_slope {B w a x z : ℝ} (hw : 1/2 ≤ w)
    (ha : a ≤ 1) (h : x ≤ z) :
    route B w a x + (z-x)/2 ≤ route B w a z := by
  unfold route
  have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ha))
      (sub_nonneg.mpr h)
  linarith

include mono in
theorem fixed_letters {B w a : ℝ} (hw : 1/2 ≤ w) (ha : a ≤ 1)
    (hv : v ≤ y) (initial : Reach v (route B w a v))
    (reload : ∀ x z p, v ≤ x → x < z → z ≤ y → Reach x p →
      Reach z (max p (route B w a z) + (z-x)/2))
    {ε : ℝ} (hε : 0 < ε) :
    Reach y (route B w a y + ε) :=
  arbitrary_slack Reach (route B w a) mono reload (fun _ _ _ h _ => route_slope hw ha h)
    hv initial hε

end Ten.Multiscale

#print axioms Ten.Multiscale.fixed_letters
