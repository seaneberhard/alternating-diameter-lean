import Reduction.DirectTail

/-! Lemma 10.5. Each prescribed inverse image uses up one
available label as well as one possible draw. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading.Plain
open Direct

variable {n p k q : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {u : Tuples n q → ℝ}

/-- Ordered sampling without replacement. The probability becomes zero
once the number of requested letters exceeds the size of the target set. -/
theorem ordered_fraction {f : ℕ} (hf : f ≤ n) (s : ℕ) (hs : s ≤ n) :
    slots f s / slots n s ≤ ((f:ℝ)/n)^s := by
  induction s with
  | zero => simp [slots]
  | succ s ih =>
    have step (a : ℕ) : slots a (s+1) = ((a-s:ℕ):ℝ) * slots a s := by
      simp only [slots,Nat.descFactorial_succ,Nat.cast_mul]
    rw [step, step, mul_div_mul_comm, pow_succ']
    have ratio : ((f-s:ℕ):ℝ) / ((n-s:ℕ):ℝ) ≤ (f:ℝ)/n := by
      by_cases h : s ≤ f
      · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
          Nat.cast_sub h, Nat.cast_sub (by omega : s ≤ n)]
        linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (Nat.cast_nonneg (α:=ℝ) s)]
      rw [Nat.sub_eq_zero_of_le (by omega : f ≤ s), Nat.cast_zero, zero_div]
      positivity
    exact mul_le_mul ratio (ih (by omega)) (by unfold slots; positivity) (by positivity)

private lemma event_mass {T : Finset (A n)} (ρ : Law T) (E : A n → Prop) :
    ρ.prob E = ∑ v, ρ.weight v * bit (E v) := by
  rw [Law.prob, ρ.weighted]
  exact sum_subset (subset_univ T) (fun v _ hv => by rw [ρ.weight_off hv, zero_mul])

/-- The exact law pays once and the approximate law pays at most twice.
Neither harmonicity nor a restriction on the suffix length is needed. -/
theorem tail_test (hk : k+2 ≤ n) (hn : 2*k ≤ n) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hv : ν.Mixes (Tuples n k) 0)
    (P : Tuples n p) (D : Fin p → Finset (Fin n)) (G : Finset (Fin n))
    (sub : ∀ i, D i ⊆ G) (bound : G.card ≤ p)
    (I : Finset (Fin p)) (room : I.card ≤ k)
    (norm : energy u ≤ 1) (w : A n) :
    (∑ v, if I ⊆ meets P D v then |diff μ ν v * dot4 u v w| else 0) ≤
      3 * ((p:ℝ)/n)^I.card := by
  let Q := (idx I).trans P
  let E := pin Q G
  have event (v : A n) (h : I ⊆ meets P D v) : E v := by
    intro i
    have hi : idx I i ∈ I := (I.equivFin.symm i).property
    exact sub _ (mem_filter.mp (h hi)).2
  have draws : slots G.card I.card / slots n I.card ≤ ((p:ℝ)/n)^I.card := by
    refine (ordered_fraction (show G.card ≤ n by simpa using G.card_le_univ)
      I.card (room.trans ((Nat.le_mul_of_pos_left k (by decide : 0 < 2)).trans hn))).trans ?_
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)) _
  have cost {T : Finset (A n)} {ρ : Law T} {ε : ℝ}
      (mix : ρ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) :
      ρ.prob E ≤ (1+ε) * ((p:ℝ)/n)^I.card := by
    refine (pin_cost Q G (marginal mix hk room)).2.trans ?_
    rw [mul_left_comm, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left draws (by positivity)
  refine le_trans (b := μ.prob E + ν.prob E) ?_ ?_
  · rw [event_mass, event_mass, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases h : I ⊆ meets P D v
    · rw [ite_eq_left h, bit_yes (event v h), mul_one, mul_one, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (dot4_bound norm v w)).trans ?_
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)])
    rw [ite_eq_right h]
    exact add_nonneg (mul_nonneg (μ.weight_nonneg v) (bit_pos _))
      (mul_nonneg (ν.weight_nonneg v) (bit_pos _))
  · refine (add_le_add (cost hm (by unfold precision; positivity)) (cost hv le_rfl)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [precision_lt pos (by omega : 2 ≤ n)])
      (by positivity)

end Babai.Alt.Reading.Plain
end

