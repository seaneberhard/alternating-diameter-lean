import Thirteen.Marker
import Reduction.ReadPlainTensor
import Reduction.ReadPlainTail

/-! §6. Keep the coefficient of each prescribed marker set when using
the absolute tail estimate. This replaces the full prefix loss in the
tail by a loss depending only on the number of markers. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading
open Classical Direct

/-- Sum the signed tests at low degree and retain all the prescribed
inverse images in each high degree test. The product x*y is p/f. -/
theorem marker_cutoff {p b : ℕ} {Ω T : Type} [Fintype Ω] [Fintype T]
    (S : Ω → Finset (Fin p)) (a : Ω → ℝ) (D : T → Finset (Fin p)) (c : T → ℝ)
    {ε M x y : ℝ} (he : 0 ≤ ε) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x*y ≤ 1)
    (hc : ∀ m, 0 ≤ c m) (mass : (∑ m, c m) ≤ M)
    (size : ∀ m, c m ≤ x^(D m).card)
    (low : ∀ I : Finset (Fin p), I.card ≤ b →
      |∑ v, if I ⊆ S v then a v else 0| ≤ ε)
    (tail : ∀ I : Finset (Fin p), b < I.card →
      (∑ v, if I ⊆ S v then |a v| else 0) ≤ 3*y^I.card) :
    |∑ v, a v * ∑ m, if D m ⊆ S v then c m else 0| ≤
      ε*M + 3*((Fintype.card T : ℝ)*(x*y)^b) := by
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
    _ ≤ ∑ m, (ε*c m + 3*(x*y)^b) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro m _
      rw [abs_mul, abs_of_nonneg (hc m)]
      rcases le_or_gt (D m).card b with small | large
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 3*(x*y)^b))
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left (low _ small) (hc m)
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg he (hc m)))
      have test : |∑ v, if D m ⊆ S v then a v else 0| ≤ 3*y^(D m).card := by
        refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (tail _ large))
        apply sum_le_sum
        intro v _
        by_cases h : D m ⊆ S v <;> simp [h]
      calc
        _ ≤ x^(D m).card * (3*y^(D m).card) :=
          mul_le_mul (size m) test (abs_nonneg _) (by positivity)
        _ = 3*(x*y)^(D m).card := by rw [mul_pow, mul_left_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (mul_nonneg hx hy) hxy large.le) (by norm_num)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
        mul_left_comm _ (3:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left mass he) le_rfl

variable {n q k i j : ℕ} {B C : Finset (A n)} {T : Type} {H : Finset T}
  {μ : Law B} {ν : Law C} {u : Tuples n q → ℝ}

/-- Expand the squared norm before comparing the two mask probabilities. -/
private theorem marker_expand (μ : Law B) (ν : Law C) (ρ : Law H)
    (E : T → A n → Prop) (u : Tuples n q → ℝ) :
    ρ.mean (fun t => energy (delta μ ν (E t) u)) =
      ∑ w, diff μ ν w * ∑ v, (diff μ ν v * dot4 u v w) *
        ρ.prob (fun t => E t v ∧ E t w) := by
  have support (f : T → ℝ) : ρ.mean f = ∑ t : H, ρ.weight t.val * f t.val := by
    rw [ρ.weighted]
    exact (sum_attach H (fun t => ρ.weight t * f t)).symm
  have pair (v w : A n) :
      ρ.prob (fun t => E t v ∧ E t w) =
        ∑ t : H, ρ.weight t.val * bit (E t.val v) * bit (E t.val w) := by
    rw [Law.prob, support]
    apply sum_congr rfl
    intro t _
    by_cases h : E t.val v <;> simp [h]
  simp_rw [pair]
  rw [support]
  exact Prefix.expand (fun t : H => ρ.weight t.val)
    (fun t v => bit (E t.val v)) (diff μ ν) (vec u)

/-- Each signed law has total variation at most two. The approximation
error in the kernel therefore costs four times its pointwise bound. -/
theorem marker_compare (ρ : Law H) (E : T → A n → Prop) (norm : energy u ≤ 1)
    {α ε M R : ℝ} (ha : 0 < α) (he : 0 ≤ ε) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (tests : ∀ w : A n, ∃ K : A n → ℝ,
      (∀ v, |ρ.prob (fun t => E t v ∧ E t w) / α^2 - K v| ≤ 3*ε*M) ∧
      |∑ v, (diff μ ν v * dot4 u v w) * K v| ≤ ε*M + 3*R) :
    ρ.mean (fun t => energy (delta μ ν (E t) u)) ≤ α^2 * (14*ε*M + 6*R) := by
  have hn : 0 ≤ α^2 * (ε*M + 3*R) + 2 * (α^2 * (3*ε*M)) := by positivity
  rw [marker_expand]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (diff_bound μ ν) hn).trans_eq (by ring))
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨K,err,bound⟩ := tests w
  let a (v : A n) := diff μ ν v * dot4 u v w
  let L (v : A n) := ρ.prob (fun t => E t v ∧ E t w)
  have main : |∑ v, a v * (α^2 * K v)| ≤ α^2 * (ε*M + 3*R) := by
    have swap (v : A n) : a v * (α^2 * K v) = α^2 * (a v * K v) :=
      mul_left_comm _ _ _
    simp_rw [swap]
    rw [← mul_sum, abs_mul, abs_of_nonneg (sq_nonneg α)]
    exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)
  have cost : |∑ v, a v * (L v - α^2 * K v)| ≤ 2 * (α^2 * (3*ε*M)) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (diff_bound μ ν) (by positivity : 0 ≤ α^2 * (3*ε*M))))
    rw [sum_mul]
    apply sum_le_sum
    intro v _
    rw [abs_mul]
    have av : |a v| ≤ |diff μ ν v| := by
      unfold a
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (dot4_bound norm v w)
    have d : |L v - α^2 * K v| ≤ α^2 * (3*ε*M) := by
      have e : α^2 * (L v / α^2) = L v := by
        rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ (sq_pos_of_pos ha).ne', mul_one]
      calc
        _ = |α^2 * (L v / α^2 - K v)| := by rw [mul_sub, e]
        _ = α^2 * |L v / α^2 - K v| := by rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (err v) (sq_nonneg _)
    exact mul_le_mul av d (abs_nonneg _) (abs_nonneg _)
  have split : (∑ v, a v * L v) =
      (∑ v, a v * (α^2 * K v)) + ∑ v, a v * (L v - α^2 * K v) := by
    simp only [mul_sub, sum_sub_distrib, add_sub_cancel]
  change |∑ v, a v * L v| ≤ _
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add main cost)

/-- The indicator form of the signed comparison, before dividing by
the square of the prefix density. The tail contains no factor θ. -/
theorem marker_difference (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (qk : 4*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (hf : 0 < F.card) (hp : i+j ≤ F.card)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (norm : energy u ≤ 1) (off : Avoids P u) :
    (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 *
        (14 * precision n k * ((n:ℝ)/F.card)^(i+j) +
          6 * (2:ℝ)^(i+j) * ((↑(i+j):ℝ)/F.card)^(k-4*q)) := by
  obtain ⟨size,c,hc,mass,bound,error⟩ := marker_joint hk large hk₁ hi hj hm F hf
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have fp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr hf
  have he : 0 ≤ precision n k := by unfold precision; positivity
  rw [mul_assoc (6:ℝ)]
  refine marker_compare (μ := μ) (ν := ν) (α := ((F.card:ℝ)/n)^(i+j))
    (M := ((n:ℝ)/F.card)^(i+j)) (R := (2:ℝ)^(i+j) * ((↑(i+j):ℝ)/F.card)^(k-4*q))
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
  have xy : (n:ℝ)/F.card * ((↑(i+j):ℝ)/n) = (↑(i+j):ℝ)/F.card := by
    rw [mul_comm, div_mul_div_cancel₀ hn.ne']
  have small : (n:ℝ)/F.card * ((↑(i+j):ℝ)/n) ≤ 1 := by
    rw [xy]
    exact (div_le_one fp).mpr (Nat.cast_le.mpr hp)
  have count : (Fintype.card (Finset (Fin i) × Finset (Fin j)) : ℝ) = (2:ℝ)^(i+j) := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (marker_cutoff (b := k-4*q) (x := (n:ℝ)/F.card)
    (y := (↑(i+j):ℝ)/n) (meets P D)
    (fun v => diff μ ν v * dot4 u v w) positions c he
    (by positivity) (by positivity) small hc (mass.le.trans size) ?_ ?_ ?_) ?_
  · intro m
    rw [positions_card]
    exact bound m
  · intro I low
    exact Plain.low_test hk he hm hv P D I (by omega) norm off w
  · intro I _
    have len : I.card ≤ k := (card_finset_fin_le I).trans (by omega)
    have card : (Overlap.labels Y).card ≤ i+j := by simp [Overlap.labels]
    exact Plain.tail_test hk large hk₁ hm hv P D _ (block_subset i j Y) card I len norm w
  · rw [xy, count]

end Babai.Alt.Reading
end
