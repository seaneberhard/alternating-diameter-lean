import Improved.Marker

/-!
# Mode estimate with the size of the slice

The likelihood of the two conditioning events costs O(b²), even when
the ambient set has many more than b elements.
-/
noncomputable section
open Real Finset Babai Babai.Cube
namespace Diameter250.Slices
variable {n k d a b : ℕ}

lemma bin_first (n : ℕ) (p : ℝ) :
    ∑ i ∈ range (n+1), i * mass n p i = n*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
    have u (i : ℕ) :
        (↑(i+1:ℕ) : ℝ) * mass (n+1) p (i+1) = (↑(n+1:ℕ) : ℝ) * p * mass n p i := by
      have h : (↑(n+1:ℕ):ℝ) * n.choose i = ((n+1).choose (i+1):ℝ) * (↑(i+1:ℕ):ℝ) :=
        by exact_mod_cast Nat.add_one_mul_choose_eq n i
      unfold mass
      rw [Nat.add_sub_add_right, pow_succ]
      linarith only [congrArg (fun v : ℝ => v * p^i * p * (1-p)^(n-i)) h]
    simp only [u,← mul_sum,bin_total,mul_one]

theorem short_mode (ha : 0 < a) (han : a < n) :
    1 ≤ 4*(a:ℝ)*mass n ((a:ℝ)/n) a := by
  let p := (a:ℝ)/n
  have hp := probability ha han
  have e : (n:ℝ)*p = a := mul_div_cancel₀ _ (Nat.cast_pos.mpr (ha.trans han)).ne'
  have a₁ {i j : ℕ} (h : i ≤ j) (hj : j ≤ a) : mass n p i ≤ mass n p j := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (rising hp e hj han.le)
  have a₂ {i : ℕ} (h : a ≤ i) (hi : i ≤ n) : mass n p i ≤ mass n p a := by
    induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih => exact (falling hp e h hi).trans (ih (by omega))
  have b (i : ℕ) (hi : i ∈ range (n+1)) : mass n p i ≤ mass n p a :=
    (le_total i a).elim (fun h => a₁ h le_rfl) (fun h => a₂ h (Nat.le_of_lt_succ (mem_range.mp hi)))
  have ap : 0 < (a:ℝ) := by positivity
  have np (i : ℕ) : 0 ≤ mass n p i := by
    have t := hp.pos
    have u := hp.neg
    unfold mass p
    positivity
  let s := (range (n+1)).filter fun i => i < 2*a
  have h₁ : (∑ i ∈ s, mass n p i) ≤ (2*a:ℝ)*mass n p a := by
    have sub : s ⊆ range (2*a) := fun _ h => mem_range.mpr (mem_filter.mp h).2
    have e' : (s.card:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast (card_le_card sub).trans_eq (card_range _)
    apply le_trans (sum_le_card_nsmul s _ _ fun i hi => b i (mem_filter.mp hi).1)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right e' (np a)
  have h₂ : (a:ℝ) ≤ 2*a*∑ i ∈ s, mass n p i := by
    have z : (∑ i ∈ range (n+1), (2*(a:ℝ) * mass n p i - i * mass n p i)) = a := by
      rw [sum_sub_distrib,← mul_sum,bin_total,bin_first,e]
      ring
    apply le_trans z.symm.le
    unfold s
    rw [sum_filter,mul_sum]
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (np i))
    rw [mul_zero,sub_nonpos]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt hi) (np i)
  apply le_of_mul_le_mul_left _ ap
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ ap.le]

lemma joint (ha : 0 < a) (hab : a < b) (hb : b < n) :
    1 ≤ (4*(b:ℝ))*((b:ℝ)+1) * pairMass n a b := by
  have h := short_mode (ha.trans hab) hb
  have e := mul_le_mul h (mode_bound ha hab) zero_le_one (zero_le_one.trans h)
  rw [one_mul,mul_mul_mul_comm] at e
  exact e

end Diameter250.Slices
