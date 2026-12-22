import Reduction.ReadInsertBase

/-!
# The uniform insertion in Lemma 9.2

The input list is sampled with replacement. At any fixed position the
inserted letter and the other positions parametrise the completed list
bijectively, even when several of its entries agree.
-/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t d : ℕ} {B : Finset (A n)} {F : Finset (Fin n)} {g : A n}

/-- Completing a uniform list by a fresh uniform letter at a given slot. -/
theorem insert_pool (hf : F.Nonempty) (i : Fin (t+1)) (f : Block n (t+1) → ℝ) :
    (Law.uniform (pool_ready hf t)).mean (fun D =>
      (Law.uniform hf).mean fun x => f (i.insertNth x D)) =
      (Law.uniform (pool_ready hf (t+1))).mean f := by
  let c : Fin n × Block n t → Block n (t+1) := fun p => i.insertNth p.1 p.2
  have inj : Function.Injective c :=
    (Fin.insertNthEquiv (fun _ : Fin (t+1) => Fin n) i).injective
  have sub : (F ×ˢ pool F t).image c ⊆ pool F (t+1) := by
    intro z hz
    obtain ⟨⟨x,D⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hD⟩ := mem_product.mp h
    apply pool_mem.mpr
    intro j
    cases j using Fin.succAboveCases i
    · simpa only [c,Fin.insertNth_apply_same] using hx
    · rename_i j
      simpa only [c,Fin.insertNth_apply_succAbove] using pool_mem.mp hD j
  have eq : (F ×ˢ pool F t).image c = pool F (t+1) := by
    apply eq_of_subset_of_card_le sub
    simp only [card_image_of_injective _ inj,card_product,pool_card,pow_succ',le_refl]
  refine (Law.swap (Law.uniform (pool_ready hf t)) (Law.uniform hf)
      (fun D x => f (i.insertNth x D))).trans ?_
  refine (Law.uniform_pair hf (pool_ready hf t) (fun p => f (c p))).symm.trans ?_
  change ((F ×ˢ pool F t).card:ℝ)⁻¹ * (∑ p ∈ F ×ˢ pool F t, f (c p)) =
    ((pool F (t+1)).card:ℝ)⁻¹ * ∑ D ∈ pool F (t+1), f D
  rw [← eq,card_image_of_injective _ inj,sum_image inj.injOn]

/-- Holding the power fixed does not bias the letter inserted at the correct guess. -/
theorem insert_shift (hf : (colour g d).Nonempty) (i : Fin (t+1))
    (D : Block n t) (j : ℕ) (f : Block n (t+1) → ℝ) :
    (Law.uniform hf).mean (fun x => f (i.insertNth ((g^j).val x) D)) =
      (Law.uniform hf).mean (fun x => f (i.insertNth x D)) :=
  Law.reindex_uniform hf (g^j).val
    (fun x hx => mem_colour.mpr ((period_shift g x j).trans (mem_colour.mp hx)))
    (g^j).val.injective.injOn (fun x => f (i.insertNth x D))

/-- For the correct guess, the test position, the word Y and the completed
input list are independent and uniform. In particular the position can be
averaged last, after fixing both the completed input and its image under Y. -/
theorem insert_uniform (hb : B.Nonempty) (hf : (colour g d).Nonempty) (hn : 1 ≤ n)
    (f : Fin (t+1) → A n → Block n (t+1) → ℝ) :
    (one hb hf hn t).mean (fun a => (Law.uniform hf).mean fun x =>
      f a.1.1 a.1.2.1 (a.1.1.insertNth ((g^(a.2+1)).val x) a.1.2.2)) =
    (Law.uniform hb).mean (fun Y => (Law.uniform (pool_ready hf (t+1))).mean fun D =>
      (Law.uniform (univ_nonempty (α:=Fin (t+1)))).mean fun i => f i Y D) := by
  have hi := univ_nonempty (α:=Fin (t+1))
  have hj : (range (n^4)).Nonempty := nonempty_range_iff.mpr (by positivity)
  have hD := pool_ready hf t
  rw [Law.uniform_pair (hi.product (hb.product hD)) hj,
    Law.uniform_pair hi (hb.product hD)]
  refine Eq.trans ?_ ((Law.swap (Law.uniform hi) (Law.uniform hb)
    (fun i Y => (Law.uniform (pool_ready hf (t+1))).mean (f i Y))).trans ?_)
  · apply Law.congr
    intro i _
    rw [Law.uniform_pair hb hD]
    apply Law.congr
    intro Y _
    refine Eq.trans ?_ (insert_pool hf i (f i Y))
    apply Law.congr
    intro D _
    refine Eq.trans ?_ (Law.const (Law.uniform hj) _)
    apply Law.congr
    intro j _
    exact insert_shift hf i D (j+1) (f i Y)
  · apply Law.congr
    intro Y _
    exact Law.swap (Law.uniform hi) (Law.uniform (pool_ready hf (t+1))) (fun i => f i Y)

end Babai.Alt.Reading.Insert
end

