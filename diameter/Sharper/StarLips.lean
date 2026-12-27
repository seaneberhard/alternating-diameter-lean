import StarProd

/-! The L¹ change in a product on independent input blocks. The minimum
of the two factors at each coordinate gives a common lower product.
This allows all three products to be averaged before comparison. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarLips

variable {I Z : Type*}

private lemma prod_drop (S : Finset I) (x y : I → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hy : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i) (hx : ∀ i, x i ≤ A) :
    (∏ i ∈ S, x i) - (∏ i ∈ S, y i) ≤ A ^ (S.card - 1) * ∑ i ∈ S, (x i - y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    by_cases hs : s = ∅
    · simp [hs]
    have hcard : 1 ≤ s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    have hp : (∏ i ∈ s, x i) ≤ A ^ s.card := by
      rw [← Finset.prod_const]
      exact prod_le_prod₀ (fun i _ => (hy i).trans (hyx i)) (fun i _ => hx i)
    rw [prod_insert hj, prod_insert hj, sum_insert hj, card_insert_of_notMem hj,
        Nat.add_sub_cancel]
    calc
      _ = (x j - y j) * (∏ i ∈ s, x i) +
          y j * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i)) := by ring
      _ ≤ (x j - y j) * A ^ s.card +
          A * (A ^ (s.card - 1) * ∑ i ∈ s, (x i - y i)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (hyx j))) ?_
        exact (mul_le_mul_of_nonneg_left ih (hy j)).trans
          (mul_le_mul_of_nonneg_right ((hyx j).trans (hx j))
            (mul_nonneg (pow_nonneg hA _) (sum_nonneg fun i _ => sub_nonneg.mpr (hyx i))))
      _ = _ := by
        rw [← mul_assoc A, ← pow_succ', Nat.sub_add_cancel hcard]
        ring

theorem product_lipschitz_iid_finset [Finite I] (μ : Law Z) (S : Finset I)
    (f g : I → Z → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ i z, 0 ≤ g i z)
    (hfA : ∀ i, μ.ex (f i) ≤ A) (hgA : ∀ i, μ.ex (g i) ≤ A) :
    (μ.iid I).ex (fun w => |(∏ i ∈ S, f i (w i)) - (∏ i ∈ S, g i (w i))|) ≤
      A ^ (S.card - 1) * ∑ i ∈ S, μ.ex (fun z => |f i z - g i z|) := by
  let m : I → Z → ℝ := fun i z => min (f i z) (g i z)
  have hm (i : I) (z : Z) : 0 ≤ m i z := le_min (hf i z) (hg i z)
  have mf (i : I) (z : Z) : m i z ≤ f i z := min_le_left _ _
  have mg (i : I) (z : Z) : m i z ≤ g i z := min_le_right _ _
  have hm0 (i : I) : 0 ≤ μ.ex (m i) := μ.ex_nonneg _ (hm i)
  have split_mean (i : I) :
      μ.ex (f i) - μ.ex (m i) + (μ.ex (g i) - μ.ex (m i)) =
        μ.ex (fun z => |f i z - g i z|) := by
    rw [← Law.ex_sub, ← Law.ex_sub, ← Law.ex_add]
    apply Law.ex_congr
    intro z
    dsimp only [m]
    rcases le_total (f i z) (g i z) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc
    _ ≤ ((μ.iid I).ex (fun w => ∏ i ∈ S, f i (w i)) -
          (μ.iid I).ex (fun w => ∏ i ∈ S, m i (w i))) +
        ((μ.iid I).ex (fun w => ∏ i ∈ S, g i (w i)) -
          (μ.iid I).ex (fun w => ∏ i ∈ S, m i (w i))) := by
      rw [← Law.ex_sub, ← Law.ex_sub, ← Law.ex_add]
      apply Law.ex_mono
      intro w
      have hmP : ∀ i ∈ S, 0 ≤ m i (w i) := fun i _ => hm i _
      have h₁ : (∏ i ∈ S, m i (w i)) ≤ ∏ i ∈ S, f i (w i) :=
        prod_le_prod₀ hmP (fun i _ => mf i _)
      have h₂ : (∏ i ∈ S, m i (w i)) ≤ ∏ i ∈ S, g i (w i) :=
        prod_le_prod₀ hmP (fun i _ => mg i _)
      apply abs_le.mpr
      constructor <;> linarith only [h₁, h₂]
    _ ≤ A ^ (S.card - 1) * (∑ i ∈ S, (μ.ex (f i) - μ.ex (m i))) +
        A ^ (S.card - 1) * (∑ i ∈ S, (μ.ex (g i) - μ.ex (m i))) := by
      simp only [StarProd.iid_prod_finset]
      exact add_le_add
        (prod_drop S _ _ hA hm0 (fun i => μ.ex_mono (mf i)) hfA)
        (prod_drop S _ _ hA hm0 (fun i => μ.ex_mono (mg i)) hgA)
    _ = _ := by rw [← mul_add, ← sum_add_distrib]; simp only [split_mean]

variable [Fintype I] [Finite Z] [Nonempty Z]

theorem product_lipschitz_finset (S : Finset I) (f g : I → Z → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ i z, 0 ≤ g i z)
    (hfA : ∀ i, (unif Z).ex (f i) ≤ A) (hgA : ∀ i, (unif Z).ex (g i) ≤ A) :
    (unif (I → Z)).ex (fun w => |(∏ i ∈ S, f i (w i)) - (∏ i ∈ S, g i (w i))|) ≤
      A ^ (S.card - 1) * ∑ i ∈ S, (unif Z).ex (fun z => |f i z - g i z|) := by
  rw [unif_fun I Z]
  exact product_lipschitz_iid_finset (unif Z) S f g A hA hf hg hfA hgA

theorem product_lipschitz (f g : I → Z → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ i z, 0 ≤ g i z)
    (hfA : ∀ i, (unif Z).ex (f i) ≤ A) (hgA : ∀ i, (unif Z).ex (g i) ≤ A) :
    (unif (I → Z)).ex (fun w => |(∏ i, f i (w i)) - (∏ i, g i (w i))|) ≤
      A ^ (Fintype.card I - 1) * ∑ i, (unif Z).ex (fun z => |f i z - g i z|) := by
  simpa only [card_univ] using product_lipschitz_finset univ f g A hA hf hg hfA hgA

end Diameter250.Faster.Independent.StarLips
end
