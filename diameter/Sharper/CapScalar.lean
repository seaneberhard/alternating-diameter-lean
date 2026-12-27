import CapBase

namespace Diameter250.Faster.Independent.CapScalar

open CapBase

private lemma shrink_antitone {D x y : ℝ} (hD : 0 < D) (hxy : x ≤ y) :
    shrink D y ≤ shrink D x := by
  by_cases hx : x ≤ D
  · rw [show shrink D x = 1 by rw [shrink, if_pos hx]]
    exact shrink_le hD
  have hDx : D < x := lt_of_not_ge hx
  rw [shrink, if_neg (not_le.mpr (hDx.trans_le hxy)), shrink, if_neg hx]
  exact div_le_div_of_nonneg_left hD.le (hD.trans hDx) hxy

/-- First scale both lines by the smaller factor. The correction on the
line of smaller mean costs at most the difference of the two means. -/
private lemma lip_of_le {T : Type} (μ : Law T) {D : ℝ} (hD : 0 < D)
    {u v : T → ℝ} (hv : ∀ x, 0 ≤ v x) (hvu : μ.ex v ≤ μ.ex u) :
    μ.ex (fun x => |shrink D (μ.ex u) * u x - shrink D (μ.ex v) * v x|) ≤
      2 * μ.ex (fun x => |u x - v x|) := by
  let a := shrink D (μ.ex u)
  let b := shrink D (μ.ex v)
  have h0 : 0 ≤ a := shrink_nonneg hD
  have h1 : a ≤ 1 := shrink_le hD
  have hab : a ≤ b := shrink_antitone hD hvu
  have hm : b * μ.ex v ≤ a * μ.ex u := by
    dsimp only [a, b]
    rw [shrink_mul hD, shrink_mul hD]
    exact min_le_min_right _ hvu
  have hc : (b - a) * μ.ex v ≤ μ.ex (fun x => |u x - v x|) := by
    calc
      _ ≤ a * (μ.ex u - μ.ex v) := by
        rw [sub_mul, mul_sub]
        exact sub_le_sub hm le_rfl
      _ ≤ μ.ex u - μ.ex v := mul_le_of_le_one_left (sub_nonneg.mpr hvu) h1
      _ ≤ _ := by
        rw [← Law.ex_sub]
        exact μ.ex_mono fun x => le_abs_self _
  calc
    _ ≤ μ.ex (fun x => |u x - v x| + (b - a) * v x) := by
      apply μ.ex_mono
      intro x
      refine (abs_sub_le (a * u x) (a * v x) (b * v x)).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg h0, abs_sub_comm (a * v x) (b * v x),
        ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab) (hv x))]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h1) le_rfl
    _ ≤ _ := by
      rw [Law.ex_add, Law.ex_const_mul, two_mul]
      exact add_le_add le_rfl hc

/-- Capping a nonnegative line at mean D is 2-Lipschitz in L¹. -/
theorem lip {T : Type} (μ : Law T) {D : ℝ} (hD : 0 < D)
    {u v : T → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    μ.ex (fun x => |shrink D (μ.ex u) * u x - shrink D (μ.ex v) * v x|) ≤
      2 * μ.ex (fun x => |u x - v x|) := by
  rcases le_total (μ.ex v) (μ.ex u) with h | h
  · exact lip_of_le μ hD hv h
  · simpa only [abs_sub_comm] using lip_of_le μ hD hu h


end Diameter250.Faster.Independent.CapScalar
