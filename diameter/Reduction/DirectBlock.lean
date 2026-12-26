import Reduction.DirectBase

/-! The exact one-block kernel for the two independent prefix tests of §10. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Direct
open Classical Overlap

variable {n p k m f : ℕ} {B : Finset (A n)} {μ : Law B} {ε : ℝ}

def blockK (n f p m : ℕ) : ℝ :=
  slots f (2*p-m) * (slots n (2*p-m))⁻¹

theorem blockK_nonneg (n f p m : ℕ) : 0 ≤ blockK n f p m := by
  unfold blockK slots
  positivity

private lemma pin_labels (F : Finset (Fin n)) (P : Tuples n p) (V : A n) :
    pin P F V ↔ ∀ x ∈ labels P, (V⁻¹).val x ∈ F := by
  constructor
  · intro h x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact h i
  intro h i
  exact h (P i) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)

/-- Test all distinct preimages in one tuple. This is an equality of events
even if the two copies overlap or the set F is too small. -/
theorem block_kernel (hk : k+2 ≤ n) (_large : 2*k ≤ n) (len : 2*p ≤ k)
    (_he : 0 ≤ ε) (hm : μ.Mixes (Tuples n k) ε)
    (F : Finset (Fin n)) (P : Tuples n p) (v w : A n) :
    |μ.prob (fun V => pin P (movedSet V F) v ∧ pin P (movedSet V F) w) -
      blockK n F.card p (Overlap.hits P v w)| ≤ ε * blockK n F.card p (Overlap.hits P v w) := by
  -- The exact comparison itself needs neither of these numerical bounds.
  let U := labels (v⁻¹ • P) ∪ labels (w⁻¹ • P)
  let T : Tuples n U.card := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have lab : labels T = U := by
    apply eq_of_subset_of_card_le _ (by simp [labels])
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (U.equivFin.symm i).property
  have size : U.card + Overlap.hits P v w = 2*p := by
    unfold U Overlap.hits
    rw [card_union_add_card_inter]
    simp [labels, two_mul]
  have event : μ.prob (fun V => pin P (movedSet V F) v ∧ pin P (movedSet V F) w) =
      μ.prob (pin T F) := by
    apply μ.prob_congr
    intro V _
    rw [moved_pin, moved_pin, pin_labels, pin_labels, pin_labels, lab]
    constructor
    · rintro ⟨a,b⟩ x hx
      exact (mem_union.mp hx).elim (a x) (b x)
    intro h
    exact ⟨fun x hx => h x (mem_union_left _ hx), fun x hx => h x (mem_union_right _ hx)⟩
  have bounds := pin_cost T F (marginal hm hk (by omega))
  rw [event, blockK, show 2*p - Overlap.hits P v w = U.card by omega, abs_le]
  constructor <;> linarith only [bounds.1, bounds.2]

/-- Sampling distinct elements without replacement can only lower the
probability of landing entirely in a fixed set. -/
private lemma slots_fraction (hf : f ≤ n) (t : ℕ) :
    slots f t * (slots n t)⁻¹ ≤ ((f:ℝ)/n)^t := by
  induction t with
  | zero => simp [slots]
  | succ t ih =>
    have ratio : ((f-t:ℕ):ℝ) / ((n-t:ℕ):ℝ) ≤ (f:ℝ)/n := by
      by_cases h : t < f
      · have htn : t < n := h.trans_le hf
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
          Nat.cast_sub h.le, Nat.cast_sub htn.le]
        nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (Nat.cast_nonneg (α:=ℝ) t)]
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt h), Nat.cast_zero, zero_div]
      positivity
    have step (a : ℕ) : slots a (t+1) = ((a-t:ℕ):ℝ) * slots a t := by
      simp only [slots, Nat.descFactorial_succ, Nat.cast_mul]
    rw [step, step, mul_inv, mul_mul_mul_comm, ← div_eq_mul_inv, pow_succ']
    exact mul_le_mul ratio ih (by unfold slots; positivity) (by positivity)

/-- Keep the exact normalization (f/n)^(2p) and charge only actual matches. -/
theorem block_exact_size (hn : 1 ≤ n) (hm : m ≤ p) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) :
    blockK n F.card p m ≤ ((F.card:ℝ)/n)^(2*p) * (n:ℝ)^((53/100:ℝ)*(m:ℝ)) := by
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 1 ≤ ((F.card:ℝ)/n) * (n:ℝ)^(53/100:ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, one_mul]
    have bound := mul_le_mul_of_nonneg_right hf
      (by positivity : 0 ≤ (n:ℝ)^(53/100:ℝ))
    rw [← Real.rpow_add pos, show (47/100:ℝ)+53/100 = 1 by norm_num,
      Real.rpow_one] at bound
    exact bound
  have h := le_mul_of_one_le_right
    (by positivity : 0 ≤ ((F.card:ℝ)/n)^(2*p-m)) (one_le_pow₀ (n:=m) ha)
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega),
    ← Real.rpow_mul_natCast pos.le] at h
  exact (slots_fraction (show F.card ≤ n by simpa using card_le_univ F) _).trans h

theorem block_size (hn : 1 ≤ n) (hm : m ≤ p) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) :
    blockK n F.card p m ≤ (chargePins n F.card p)^2 * (n:ℝ)^((53/100:ℝ)*(p:ℝ)) := by
  refine (block_exact_size hn hm F hf).trans (mul_le_mul ?_ ?_ (by positivity) (sq_nonneg _))
  · rw [mul_comm 2 p, pow_mul, chargePins]
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply pow_le_pow_left₀ (by positivity) _ p
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) F.card]) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num))

end Babai.Alt.Direct
end
