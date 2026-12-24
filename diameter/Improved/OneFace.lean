import Reduction.Covariance

/-!
# Average one of the two faces on the exceptional transitions

Even after charging for the prefix there are enough queries to evaluate
the square of u on the first face of a shape. The pointwise bound on u
is required only for the other face.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d f : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L τ M : ℝ} {P : Tuples n p} {s : Shape q h}

theorem face_mean (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+q ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (y : Tuples n q) :
    μ.mean (fun v => bit (pin P F v) * u (v • y)^2) ≤
      chargePins n F.card d * 2 * (slots n q)⁻¹ := by
  let a := chargePins n F.card d * 2 * (slots n q)⁻¹
  have ha : 0 ≤ a := by
    have := chargePins_nn n F.card d
    have := slots_pos (show q ≤ n by omega)
    unfold a
    positivity
  let i := Fin.castLEEmb le
  have e (v : A n) : bit (pin P F v) * u (v • y)^2 =
      ∑ z, u z^2 * bit (pin P F v ∧ v⁻¹ • z = y) := by
    rw [sum_eq_single_of_mem (v • y) (mem_univ _) (fun z _ ne => by
      rw [bit_no (fun h => ne (inv_smul_eq_iff.mp h.2)),mul_zero]),
      bit_and,bit_yes (show v⁻¹ • v • y = y from inv_smul_smul v y),mul_one,mul_comm]
  have each (z : Tuples n q) : u z^2 * μ.prob (fun v => pin P F v ∧ v⁻¹ • z = y) ≤ u z^2*a := by
    by_cases hz : u z = 0
    · simp [hz]
    have dis : Apart (face i P) z := fun j z' => off z hz (i j) z'
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_trans (μ.prob_mono (fun _ _ h => ⟨pin_fewer i h.1,h.2⟩))
      (inverse_pinned hk large cap hm he he' F dis y)
  rw [μ.congr (fun v _ => e v),μ.linear_sum univ
    (fun z v => u z^2 * bit (pin P F v ∧ v⁻¹ • z = y))]
  simp_rw [μ.scale]
  refine (sum_le_sum (s:=univ) (fun z _ => each z)).trans ?_
  rw [←sum_mul]
  exact mul_le_of_le_one_left ha norm

def truncated (ν : Law C) (τ : ℝ) (s : Shape q h) (u : Tuples n q → ℝ)
    (v : A n) (y : Tuples n h) :=
  pairing (fun z => ν.heavy τ z y) (fun z => tensor s u (v • z))

lemma stop_squared (ν : Law C) (τ : ℝ) (s : Shape q h)
    (bound : ∀ z, |u z| ≤ M⁻¹) (v : A n) (y : Tuples n h) :
    truncated ν τ s u v y ^ 2 ≤
      (∑ z, ν.heavy τ z y * u (v • face s.1 z)^2) * (M⁻¹)^2 := by
  apply (schur_point (fun z => ν.heavy_nn τ z y) (fun z => tensor s u (v • z))).trans
  apply le_trans (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    mul_nonneg (ν.heavy_nn _ _ _) (sq_nonneg _)) (ν.heavy_sum τ y))
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  rw [mul_assoc,tensor,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (ν.heavy_nn _ _ _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (bound _) _)


def heavyFee (n f d q h : ℕ) (β M : ℝ) :=
  chargePins n f d * 2 * (slots n q)⁻¹ * (slots n h * β) * (M⁻¹)^2

theorem stop_mean (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+q ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (bound : ∀ z, |u z| ≤ M⁻¹) (s : Shape q h) (tail : ν.Tail (Tuples n h) τ β) :
    μ.mean (fun v => bit (pin P F v) * energy (truncated ν τ s u v)) ≤
      heavyFee n F.card d q h β M := by
  let a := chargePins n F.card d * 2 * (slots n q)⁻¹
  have ha : 0 ≤ a := by
    have h0 := chargePins_nn n F.card d
    have h1 := slots_pos (show q ≤ n by omega)
    unfold a
    positivity
  have row (y : Tuples n h) :
      μ.mean (fun v => bit (pin P F v) * truncated ν τ s u v y ^ 2) ≤
        a * (∑ z, ν.heavy τ z y) * (M⁻¹)^2 := by
    refine (μ.mono fun v _ => mul_le_mul_of_nonneg_left
      (stop_squared ν τ s bound v y) (bit_pos (pin P F v))).trans ?_
    simp_rw [←mul_assoc, mul_sum]
    rw [μ.times]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [μ.linear_sum univ (fun z v =>
      bit (pin P F v)*(ν.heavy τ z y * u (v • face s.1 z)^2))]
    apply sum_le_sum
    intro z _
    simp_rw [mul_left_comm (bit _) (ν.heavy _ _ _)]
    rw [μ.scale,mul_comm a]
    exact mul_le_mul_of_nonneg_left (face_mean hk large le cap hm he he' F off norm _)
      (ν.heavy_nn _ _ _)
  simp_rw [energy,mul_sum]
  rw [μ.linear_sum univ (fun y v => bit (pin P F v)*truncated ν τ s u v y ^ 2)]
  apply (sum_le_sum (fun y _ => row y)).trans
  rw [←sum_mul,←mul_sum]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ ha
  rwa [←slots_card]

end Babai.Alt
