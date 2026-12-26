import Thirteen.Compare
import Faster.TailSaving

/-! Keep the coefficient of each marker set inside the estimate for
the high-degree tests. This lets us use harmonicity on those tests. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading
open Classical Direct

/-- A uniform weighted bound for each high-degree term suffices. -/
theorem marker_cutoff_fast {p b : ℕ} {Ω T : Type} [Fintype Ω] [Fintype T]
    (S : Ω → Finset (Fin p)) (a : Ω → ℝ) (D : T → Finset (Fin p)) (c : T → ℝ)
    {ε M x R : ℝ} (he : 0 ≤ ε) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hc : ∀ m, 0 ≤ c m) (mass : (∑ m, c m) ≤ M)
    (size : ∀ m, c m ≤ x^(D m).card)
    (low : ∀ I : Finset (Fin p), I.card ≤ b →
      |∑ v, if I ⊆ S v then a v else 0| ≤ ε)
    (tail : ∀ I : Finset (Fin p), b < I.card →
      x^I.card * (∑ v, if I ⊆ S v then |a v| else 0) ≤ 3*R) :
    |∑ v, a v * ∑ m, if D m ⊆ S v then c m else 0| ≤
      ε*M + 3*((Fintype.card T : ℝ)*R) := by
  calc
    _ = |∑ m, c m * ∑ v, if D m ⊆ S v then a v else 0| := by
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro v _
      by_cases h : D m ⊆ S v <;> simp [h, mul_comm]
    _ ≤ ∑ m, (ε*c m + 3*R) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro m _
      rw [abs_mul, abs_of_nonneg (hc m)]
      rcases le_or_gt (D m).card b with small | large
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 3*R))
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left (low _ small) (hc m)
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg he (hc m)))
      refine le_trans (mul_le_mul_of_nonneg_right (size m) (abs_nonneg _)) ?_
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx _)) (tail _ large)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro v _
      by_cases h : D m ⊆ S v <;> simp [h]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
        mul_left_comm _ (3:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left mass he) le_rfl

variable {n q k i j : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

/-- Bound the fourth tensor for the joint event by applying the harmonic
tail estimate to each pair of marked subsets. -/
theorem marker_difference_fast (hn : Diameter250.Room n) (big : 10000 ≤ k)
    (large : 2*k ≤ n) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hq : q = (146*k+999)/1000) (hi : 2*i ≤ k) (hj : 2*j ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 *
        (14 * precision n k * ((n:ℝ)/F.card)^(i+j) +
          6 * (2:ℝ)^(i+j) * (n:ℝ)^(-(350/1000:ℝ)*k)) := by
  have hk : k+2 ≤ n := by omega
  have np := hn.pos
  have fp : 0 < (F.card:ℝ) := (Real.rpow_pos_of_pos np _).trans_le many
  have hf : 0 < F.card := Nat.cast_pos.mp fp
  obtain ⟨size,c,hc,mass,bound,error⟩ := marker_joint hk large (by omega) hi hj hm F hf
  have he : 0 ≤ precision n k := by unfold precision; positivity
  rw [mul_assoc (6:ℝ)]
  refine marker_compare (μ := μ) (ν := ν) (α := ((F.card:ℝ)/n)^(i+j))
    (M := ((n:ℝ)/F.card)^(i+j)) (R := (2:ℝ)^(i+j) * (n:ℝ)^(-(350/1000:ℝ)*k))
    (μ.independent μ) (jointEvent P F) norm
    (by positivity) he (by positivity) (by positivity) ?_
  intro w
  let Y := w⁻¹ • P
  let D := blockLabels i j Y
  let K (v : A n) := ∑ m, if positions m ⊆ meets P D v then c m else 0
  refine ⟨K,?_,?_⟩
  · intro v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 3*precision n k))
    unfold K D
    simp_rw [position_event]
    exact error P v.val w.val
  have count : (Fintype.card (Finset (Fin i) × Finset (Fin j)) : ℝ) = (2:ℝ)^(i+j) := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (marker_cutoff_fast (b := k-4*q) (x := (n:ℝ)/F.card)
    (R := (n:ℝ)^(-(350/1000:ℝ)*k)) (meets P D)
    (fun v => diff μ ν v * dot4 u v w) positions c he
    (by positivity) (by positivity) hc (mass.le.trans size) ?_ ?_ ?_) ?_
  · intro m
    rw [positions_card]
    exact bound m
  · intro I low
    exact Plain.low_test hk he hm hv P D I (by omega) norm off w
  · intro I high
    have card : (Overlap.labels Y).card ≤ i+j := by simp [Overlap.labels]
    exact tail_saving hn big large small hq (by omega : i+j ≤ k) hm hv F many P D _
      (block_subset i j Y) card I high hu norm off w
  · rw [count]

end Babai.Alt.Reading
end
