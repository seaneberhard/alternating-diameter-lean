import TwoObstacles
import Faster.Reserve

/-! Two local steps of the proposed fixed-letter argument.
This file does not establish the existence of the routing laws. -/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.ShiftPrice
variable {n : ℕ} {S : Finset (A n)} {V v g : A n} {L R : ℝ}

theorem cancel : back (back V v) (back V g) = back V (back v g) := by
  unfold back
  group

theorem cost (hL : 0 ≤ L) (hR : 0 ≤ R) (p : V ∈ ball S L)
    (a : v ∈ ball S R) (b : g ∈ ball S R) :
    back (back V v) (back V g) ∈ ball S (2*L+3*R) := by
  rw [cancel,show 2*L+3*R = R+2*R+2*L by ring]
  exact back_length hL (by positivity) p (back_length hR hR a b)

/-- Cost in the generators for a dyadic recursion with two calls at
the old shift and one call at the new shift. -/
theorem quadratic (hR : 0 ≤ R) (T : ℕ → ℝ → ℝ)
    (base : ∀ l, 0 ≤ l → T 0 l ≤ 2*l+R)
    (step : ∀ i l, 0 ≤ l → T (i+1) l ≤ 2*T i l + T i (2*l+3*R))
    (i : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    T i l ≤ 2*((2:ℝ)^i)^2*(l+3*R) := by
  induction i generalizing l with
  | zero =>
    rw [pow_zero]
    linarith only [base l hl,hR]
  | succ i ih =>
    refine (step i l hl).trans ?_
    rw [pow_succ (2:ℝ) i]
    linarith only [ih l hl, ih (2*l+3*R) (by positivity)]

theorem choices {δ a t : ℝ} (hδ : 0 < δ) (ht : 3*t < a)
    (four : 5*δ + t < 1) (more : 3*a/2 + t < 1) :
    let m := max 4 ⌈a/δ⌉₊
    3*t < (m:ℝ)*δ ∧ t < 1-((m:ℝ)+1)*δ := by
  intro m
  have a1 : a ≤ (m:ℝ)*δ :=
    (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨ht.trans_le a1,?_⟩
  by_cases h : m = 4
  · rw [h]
    push_cast
    linarith only [four]
  have q : 4 < ⌈a/δ⌉₊ := by unfold m at h; omega
  have lo : 4*δ < a := (lt_div_iff₀ hδ).mp (Nat.lt_ceil.mp q)
  have pos : 0 < a := by linarith only [lo,hδ]
  have up : (m:ℝ) < a/δ+1 := by
    rw [show m = ⌈a/δ⌉₊ from max_eq_right q.le]
    exact Nat.ceil_lt_add_one (by positivity)
  have top := (lt_div_iff₀ hδ).mp (show (m:ℝ)-1 < a/δ by linarith only [up])
  linarith only [more,lo,top]

end Diameter250.Faster.Independent.ShiftPrice
end
