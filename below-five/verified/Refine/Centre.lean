import Formation.Step32

/-!
# A centre adapted to a set of representatives

For each target in a given list choose one representative. The centre is
the mean of the inverse images of the original vector. At this centre
we can bound the mean square cost of a product with an element of the
stabilizer. This avoids adding one full radius at every iteration.
-/

noncomputable section
open Finset Real
open scoped Classical RealInnerProductSpace
namespace Six.Centred

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : Finset X} {r : ℝ}

theorem centre (T : Finset X) (hne : T.Nonempty) (v : X → V) (z : V)
    (hr : 0 < r) (close : ∀ y ∈ T, ‖v y - z‖ ≤ r) :
    ∃ (η : V) (w : ℝ), ‖η - z‖ ≤ r ∧ 0 ≤ w ∧ w ≤ 1 ∧
      ‖η-z‖^2 = (1-w)*r^2 ∧
      ∀ a : V, ∑ y ∈ T, ‖a - v y‖^2 ≤ (T.card:ℝ)*(‖a - η‖^2+w*r^2) := by
  have ht : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  let η : V := (T.card:ℝ)⁻¹ • ∑ y ∈ T, v y
  have zero : ∑ y ∈ T, (η - v y) = 0 := by
    rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
    unfold η
    rw [smul_inv_smul₀ ht.ne', sub_self]
  have mean (a : V) : ∑ y ∈ T, ‖a - v y‖^2 =
      (T.card:ℝ) * ‖a-η‖^2 + ∑ y ∈ T, ‖η - v y‖^2 := by
    calc
      _ = ∑ y ∈ T, (‖a-η‖^2 + 2*⟪a-η,η-v y⟫ + ‖η-v y‖^2) := by
        refine sum_congr rfl fun y _ => ?_
        rw [← norm_add_sq_real, sub_add_sub_cancel]
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← inner_sum,zero,
          inner_zero_right,mul_zero,add_zero]
  have bound : ∑ y ∈ T, ‖z - v y‖^2 ≤ (T.card:ℝ)*r^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_rev _ _).trans_le (close y hy)) 2
  rw [mean] at bound
  have vpos : 0 ≤ ∑ y ∈ T, ‖η - v y‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have close : ‖η-z‖ ≤ r := by
    rw [norm_sub_rev]
    exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ ht).mp
      ((le_add_of_nonneg_right vpos).trans bound)) hr.le
  let w := 1 - ‖η-z‖^2/r^2
  have w₀ : 0 ≤ w :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) close _))
  have w₁ : w ≤ 1 := sub_le_self _ (by positivity)
  have exactW : ‖η-z‖^2 = (1-w)*r^2 := by
    unfold w
    field_simp
    ring
  refine ⟨η,w,close,w₀,w₁,exactW,fun a => ?_⟩
  rw [norm_sub_rev z η,exactW] at bound
  rw [mean]
  linarith only [bound]

theorem many {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) {a : ℝ} (pos : 0 < a)
    (avg : ∑ y ∈ T, f y ≤ (T.card:ℝ)*a) :
    T.card ≤ 10000*(T.filter fun y => f y ≤ 1.0002*a).card := by
  let A := T.filter fun y => f y ≤ 1.0002*a
  let B := T.filter fun y => ¬ f y ≤ 1.0002*a
  have eq : ((A.card:ℝ)+B.card) = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=T) (p:=fun y => f y ≤ 1.0002*a)
  have lb : (B.card:ℝ)*(1.0002*a) ≤ (T.card:ℝ)*a := by
    have cut : ∑ y ∈ B, f y ≤ ∑ y ∈ T, f y :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => hf y)
    refine le_trans ?_ (cut.trans avg)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => le_of_not_ge (mem_filter.mp hy).2
  have d : (B.card:ℝ)*1.0002 ≤ T.card :=
    (mul_le_mul_iff_left₀ pos).mp (by rwa [mul_assoc])
  have w : (T.card:ℝ) ≤ 10000 * A.card := by
    linarith only [eq,d,Nat.cast_nonneg (α:=ℝ) A.card]
  exact_mod_cast w

/-- The square of the displacement radius about the chosen centre, in units of r². -/
def F (i : ℕ) (a : ℝ) : ℝ := 6.25*2.004^i - 2*a

theorem lower (i : ℕ) {a : ℝ} (ha : a ≤ 1) : 4.25 ≤ F i a := by
  unfold F
  linarith only [ha,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2.004) (n:=i)]

theorem pos (i : ℕ) {a : ℝ} (ha : a ≤ 1) : 0 < F i a :=
  lt_of_lt_of_le (by norm_num) (lower i ha)

theorem next (i : ℕ) {a : ℝ} (ha : 0 ≤ a) : 2.004*(F i a+a) ≤ F (i+1) a := by
  unfold F
  rw [pow_succ]
  linarith only [ha]

theorem dom (i : ℕ) {a : ℝ} (ha : a ≤ 1) : F i 1 ≤ F i a := by
  unfold F
  linarith only [ha]

theorem size {i N : ℕ} {a : ℝ} (ha : 0 ≤ a) (hi : i ≤ N) :
    √(F i a) + 4 ≤ 2.5 * 1.416^N + 4 := by
  have le : 2.004^i ≤ ((1.416:ℝ)^N)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2.004:ℝ)≤1.416^2) i).trans
      (pow_le_pow_right₀ (by norm_num) hi)
  have p : √(F i a) ≤ 2.5 * 1.416^N := by
    rw [sqrt_le_iff,mul_pow]
    unfold F
    exact ⟨by positivity,by linarith only [le,ha]⟩
  exact add_le_add p le_rfl

end Six.Centred
end

#print axioms Six.Centred.centre
#print axioms Six.Centred.many
#print axioms Six.Centred.size
