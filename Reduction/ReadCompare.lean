import Reduction.ReadCut

/-! Squaring the difference before estimating it gives a two-copy test.
The auxiliary distribution only needs to approximate a bounded function
of the matches. Its additive error is paid against two signed laws. -/

open Finset
noncomputable section
namespace Babai.Alt.Reading
open Direct
open Classical

variable {n p q b : ℕ} {B C : Finset (A n)} {T : Type} {F : Finset T}
  {μ : Law B} {ν : Law C} {u : Tuples n q → ℝ} {ρ : Law F}
  {E : T → A n → Prop} {ε r M e : ℝ}

private theorem sum_support (ρ : Law F) (f : T → ℝ) :
    ρ.mean f = ∑ t : F, ρ.weight t.val * f t.val := by
  rw [ρ.weighted]
  exact (sum_attach F (fun t => ρ.weight t * f t)).symm

private theorem expand_energy (μ : Law B) (ν : Law C) (ρ : Law F)
    (E : T → A n → Prop) (u : Tuples n q → ℝ) :
    ρ.mean (fun t => energy (delta μ ν (E t) u)) =
      ∑ w, diff μ ν w * ∑ v, (diff μ ν v * dot4 u v w) *
        ρ.prob (fun t => E t v ∧ E t w) := by
  have pair (v w : A n) :
      ρ.prob (fun t => E t v ∧ E t w) =
        ∑ t : F, ρ.weight t.val * bit (E t.val v) * bit (E t.val w) := by
    rw [Law.prob, sum_support]
    apply sum_congr rfl
    intro t _
    by_cases h : E t.val v <;> simp [h]
  simp_rw [pair]
  rw [sum_support]
  exact Prefix.expand (fun t : F => ρ.weight t.val)
    (fun t v => bit (E t.val v)) (diff μ ν) (vec u)

/-- A signed comparison under an approximate two-copy kernel. Neither
the auxiliary event nor the kernel needs independence across positions. -/
theorem positive_compare (P : Tuples n p)
    (mass : (∑ v, |diff μ ν v|) ≤ 2)
    (unit : ∀ v w, |dot4 u v w| ≤ 1)
    (hε : 0 ≤ ε) (hr : 0 ≤ r) (hM : 0 ≤ M) (he : 0 ≤ e)
    (tests : ∀ w : A n, ∃ (D : Fin p → Finset (Fin n)) (K : Finset (Fin p) → ℝ),
      Positive K ∧ (∀ I, |K I| ≤ M) ∧
      (∀ v, |ρ.prob (fun t => E t v ∧ E t w) - K (meets P D v)| ≤ e) ∧
      (∀ I : Finset (Fin p), I.card ≤ b →
        |∑ v, if I ⊆ meets P D v then diff μ ν v * dot4 u v w else 0| ≤ ε) ∧
      (∀ I : Finset (Fin p), I.card = b →
        (∑ v, if I ⊆ meets P D v then |diff μ ν v * dot4 u v w| else 0) ≤ r)) :
    ρ.mean (fun t => energy (delta μ ν (E t) u)) ≤ 2*(M*max ε r)+4*e := by
  have hmax : 0 ≤ max ε r := (le_min hε hr).trans min_le_max
  have hn : 0 ≤ M*max ε r + 2*e := by positivity
  rw [expand_energy]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right mass hn).trans_eq (by ring))
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨D, K, posK, bounded, err, low, tail⟩ := tests w
  let a : A n → ℝ := fun v => diff μ ν v * dot4 u v w
  let L : A n → ℝ := fun v => ρ.prob (fun t => E t v ∧ E t w)
  have main : |∑ v, a v * K (meets P D v)| ≤ M*max ε r := by
    exact positive_cutoff univ (meets P D) a K M ε r b posK (fun _ => subset_univ _)
        (fun I _ => bounded I) (fun I _ => low I) (fun I _ => tail I)
  have cost : |∑ v, a v * (L v - K (meets P D v))| ≤ 2 * e := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right mass he))
    rw [sum_mul]
    apply sum_le_sum
    intro v _
    rw [abs_mul]
    have ha : |a v| ≤ |diff μ ν v| := by
      unfold a
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (unit v w)
    exact mul_le_mul ha (err v) (abs_nonneg _) (abs_nonneg _)
  have split : (∑ v, a v * L v) =
      (∑ v, a v * K (meets P D v)) + ∑ v, a v * (L v - K (meets P D v)) := by
    simp only [mul_sub, sum_sub_distrib, add_sub_cancel]
  change |∑ v, a v * L v| ≤ _
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add main cost)

end Babai.Alt.Reading
end
