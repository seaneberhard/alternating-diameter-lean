import Reduction.DirectBase

/-! Absolute mass of the signed fourth-moment test on any prescribed
set of matches. Only the size of the union of the allowed labels matters. -/

open Finset
noncomputable section
namespace Babai.Alt.Direct
open Classical

section Weights
variable {G : Type} [Fintype G] {B C : Finset G}

private theorem full_weighted (μ : Law B) (f : G → ℝ) :
    μ.mean f = ∑ v, μ.weight v * f v := by
  rw [μ.weighted]
  exact sum_subset (subset_univ B) fun v _ hv => by rw [μ.weight_off hv, zero_mul]

omit [Fintype G] in
private theorem diff_point (μ : Law B) (ν : Law C) (v : G) :
    |diff μ ν v| ≤ μ.weight v + ν.weight v := by
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)])

theorem diff_bound (μ : Law B) (ν : Law C) : (∑ v, |diff μ ν v|) ≤ 2 := by
  have mass {D : Finset G} (ρ : Law D) : ∑ v, ρ.weight v = 1 := by
    simpa only [mul_one] using (full_weighted ρ (fun _ => 1)).symm.trans (ρ.const 1)
  refine (sum_le_sum (s := univ) (fun v _ => diff_point μ ν v)).trans_eq ?_
  rw [sum_add_distrib, mass μ, mass ν]
  norm_num

end Weights

variable {n p k q : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {u : Tuples n q → ℝ}

theorem dot4_bound (norm : energy u ≤ 1) (v w : A n) : |dot4 u v w| ≤ 1 := by
  have h (x : A n) : energy (Overlap.moved u x) ≤ 1 := (energy_action u x).trans_le norm
  have sq : pairing (Overlap.moved u v) (Overlap.moved u w) ^ 2 ≤ 1 :=
    (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (h v)).trans (h w))
  rw [dot4, vec, vec, square_pair, square_pair, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (sq_nonneg _) sq

/-- An absolute tail bound, without harmonicity or any restriction on q. -/
theorem tail_test (hk : k+2 ≤ n) (hn : 2*k ≤ n) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hv : ν.Mixes (Tuples n k) 0)
    (P : Tuples n p) (D : Fin p → Finset (Fin n)) (G : Finset (Fin n))
    (sub : ∀ i, D i ⊆ G) (bound : G.card ≤ p)
    (I : Finset (Fin p)) (room : I.card ≤ k)
    (norm : energy u ≤ 1) (w : A n) :
    (∑ v, if I ⊆ meets P D v then |diff μ ν v * dot4 u v w| else 0) ≤
      4 * chargePins n p I.card := by
  let E := pin ((idx I).trans P) G
  have event (v : A n) (h : I ⊆ meets P D v) : E v := by
    intro i
    have hi : idx I i ∈ I := (I.equivFin.symm i).property
    exact sub _ (mem_filter.mp (h hi)).2
  have cost {T : Finset (A n)} {ρ : Law T} {ε : ℝ}
      (mix : ρ.Mixes (Tuples n k) ε) (he : ε ≤ 1) :
      ρ.prob E ≤ 2 * chargePins n p I.card := by
    refine (pin_upper (by omega) (by omega) ((idx I).trans P) G
      (marginal mix hk room) he).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold chargePins
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound)
        (by norm_num)) (by positivity)) _
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have eps : precision n k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  refine le_trans (b := μ.prob E + ν.prob E) ?_ ?_
  · rw [Law.prob, Law.prob, full_weighted, full_weighted, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hv' : I ⊆ meets P D v
    · rw [ite_eq_left hv', bit_yes (event v hv'), mul_one, mul_one, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (dot4_bound norm v w)).trans
        (diff_point μ ν v)
    rw [ite_eq_right hv']
    exact add_nonneg (mul_nonneg (μ.weight_nonneg v) (bit_pos _))
      (mul_nonneg (ν.weight_nonneg v) (bit_pos _))
  · exact (add_le_add (cost hm eps) (cost hv (by norm_num))).trans_eq (by ring)

end Babai.Alt.Direct
end
