import Ten.MaskedRows

/-!
# Filling the slots outside one cube

For n ≥ 2s, a cube on any subset of s slots can be completed with
fixed letters in the other slots. Only its opposite corners are needed
to count the letters to be avoided.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I X : Type*}

def sub (S : Finset I) (x : I ↪ X) : ↥S ↪ X :=
  ⟨fun i => x i,fun _ _ h => Subtype.ext (x.injective h)⟩

def pull (S : Finset I) (f : Row ↥S X) : Row I X := fun x => f (sub S x)

variable [Fintype I] [Fintype X] (S : Finset I) (v : Finset ↥S → ↥S ↪ X)
    (hv : Cube v) (large : 2 * Fintype.card I ≤ Fintype.card X)

include hv large

theorem fresh :
    ∃ z : {i // i ∉ S} ↪ X, ∀ i A j, z i ≠ v A j := by
  let B := (univ.image (v ∅)) ∪ (univ.image (v univ))
  have bound : B.card ≤ 2 * S.card := by
    refine (card_union_le _ _).trans ?_
    exact (Nat.add_le_add card_image_le card_image_le).trans (by simp [two_mul])
  have hc : Fintype.card {i // i ∉ S} ≤ Fintype.card {x // x ∉ B} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe]
    have := card_le_univ S
    omega
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨⟨fun i => (z i).val,fun _ _ e => z.injective (Subtype.ext e)⟩,?_⟩
  intro i A j e
  apply (z i).property
  change (z i).val = v A j at e
  rw [e]
  by_cases h : j ∈ A
  · exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,hv _ _ j (by simp [h])⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,hv _ _ j (by simp [h])⟩)

theorem fill :
    ∃ u : Finset ↥S → I ↪ X, (∀ A, sub S (u A) = v A) ∧
      ∀ (i : ↥S) A (j : I), j ≠ i.val → u (insert i A) j = u A j := by
  obtain ⟨z,hz⟩ := fresh S v hv large
  let u (A : Finset ↥S) : I ↪ X :=
    ⟨fun i => if h : i ∈ S then v A ⟨i,h⟩ else z ⟨i,h⟩, by
      intro i j e
      dsimp only at e
      split at e <;> split at e
      · exact congrArg Subtype.val ((v A).injective e)
      · exact False.elim (hz _ _ _ e.symm)
      · exact False.elim (hz _ _ _ e)
      · exact congrArg Subtype.val (z.injective e)⟩
  refine ⟨u,fun A => Function.Embedding.ext fun i => ?_,?_⟩
  · change (if h : i.val ∈ S then v A ⟨i.val,h⟩ else z ⟨i.val,h⟩) = v A i
    exact dite_eq_left i.property
  · intro i A j hj
    change (if h : j ∈ S then v (insert i A) ⟨j,h⟩ else z ⟨j,h⟩) =
      (if h : j ∈ S then v A ⟨j,h⟩ else z ⟨j,h⟩)
    by_cases h : j ∈ S
    · have hn : (⟨j,h⟩ : ↥S) ≠ i := fun e => hj (congrArg Subtype.val e)
      rw [dite_eq_left h,dite_eq_left h]
      exact hv (insert i A) A ⟨j,h⟩ (by simp [hn])
    · rw [dite_eq_right h,dite_eq_right h]

end Ten.Harmonic

#print axioms Ten.Harmonic.fill
