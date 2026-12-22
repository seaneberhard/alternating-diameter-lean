import Reduction.ReadInsertBase

/-! Lemma 9.1 and Proposition 9.4. The product in the record recovers Y
once X is known. Reindexing every guess by X⁻¹ V identifies both the raw
lists and the event that a true answer survives deletion. -/
noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder
variable {n t : ℕ} {F : Finset (Fin n)} {g V X : A n} {l : Rule n t}
  {w : ℝ} {v : Tape n t} {x : Fin n}

lemma slip_inj (g V X : A n) : Function.Injective (slip (t:=t) g V X) := by
  rintro ⟨⟨i,Y,D⟩,u⟩ ⟨⟨i',Y',D'⟩,u'⟩ he
  simp only [slip,Prod.mk.injEq] at he
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,e,_⟩ := he
  rw [mul_right_cancel (mul_right_cancel (mul_right_cancel e))]

/-- The first projection is injective on each fibre of the record. -/
theorem recovers (g V : A n) (B : Finset (A n)) (F : Finset (Fin n)) (t : ℕ) :
    Report.Recovers (B ×ˢ pool (tests B F t) 3) (code g V) := by
  rintro ⟨X,v⟩ _ ⟨X',v'⟩ _ e h
  change X = X' at h
  subst X'
  exact Prod.ext rfl (funext fun i => slip_inj g V X (congrFun e i))

theorem choices_width (g : A n) (l : Rule n t) {w : ℝ} (hw : 0 ≤ w)
    (a : Record n t) (x : Fin n) : ((choices g l w a x).card:ℝ) ≤ w := by
  unfold choices
  split
  · assumption
  rwa [card_empty,Nat.cast_zero]

lemma checks_slip (g V X : A n) (l : Rule n t) (a : Test n t) (x z : Fin n) :
    checks g l (slip g V X a) x ((X⁻¹ * V).val z) ↔ pass g l a x z := by
  have e : (a.1.2.1*g^(a.2+1)*V⁻¹*X).val ((X⁻¹ * V).val z) =
      a.1.2.1.val ((g^(a.2+1)).val z) := by
    change (a.1.2.1*g^(a.2+1)*V⁻¹*X*(X⁻¹*V)).val z = (a.1.2.1*g^(a.2+1)).val z
    rw [← mul_assoc,mul_inv_cancel_right,inv_mul_cancel_right]
  simp only [checks,slip,e,pass,allows]

lemma raw_eq (g V X : A n) (l : Rule n t) (v : Tape n t) (x : Fin n) :
    rawList g l (code g V (X,v)) x = movedSet (X⁻¹ * V) (guesses g l v x) := by
  ext y
  rw [movedSet,mem_map_equiv,rawList,guesses,mem_filter,mem_filter]
  refine and_congr (by simp) ?_
  change (∀ i, checks g l (slip g V X (v i)) x y) ↔ allPass g l v x ((X⁻¹ * V).val.symm y)
  exact forall_congr' fun i => by
    simpa only [Equiv.apply_symm_apply] using
      checks_slip g V X l (v i) x ((X⁻¹ * V).val.symm y)

/-- In z coordinates the full test, including deletion, uses only the tape. -/
theorem choices_iff (g V X : A n) (l : Rule n t) (w : ℝ) (v : Tape n t) (x z : Fin n) :
    (X⁻¹).val (V.val z) ∈ choices g l w (code g V (X,v)) x ↔
      allPass g l v x z ∧ ((guesses g l v x).card:ℝ) ≤ w := by
  change (X⁻¹ * V).val z ∈ _ ↔ _
  rw [choices,raw_eq,moved_card]
  split
  next h =>
    rw [movedSet,mem_map_equiv,Equiv.symm_apply_apply,and_iff_left h,guesses,mem_filter]
    simp
  next h => simp [h]

/-- The correctly listed letters are exactly the members of the auxiliary good set. -/
theorem good_iff (g V X : A n) (F : Finset (Fin n)) (l : Rule n t)
    (w : ℝ) (v : Tape n t) (x : Fin n) :
    x ∈ good g F l w v ↔ x ∈ F ∧ (X⁻¹).val (V.val x) ∈ choices g l w (code g V (X,v)) x := by
  rw [good,mem_filter,choices_iff]

theorem correct (hx : x ∈ good g F l w v) :
    (X⁻¹).val (V.val x) ∈ choices g l w (code g V (X,v)) x :=
  ((good_iff g V X F l w v x).mp hx).2

end Babai.Alt.Reading.Insert
end

