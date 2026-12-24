import GroupDiameter.Halves

/-! # A crude bound on the number of partitions

The first ⌊√h⌋ rows and columns determine a diagram of size h.
-/
noncomputable section
open Finset YoungDiagram
namespace Diameter250.Parts

lemma row_bound (Y : YoungDiagram) (i : ℕ) : Y.rowLen i ≤ Y.card := by
  by_contra! b
  have a := add_lt_card (mem_iff_lt_rowLen.mpr b)
  change i + Y.card < Y.card at a
  omega

lemma column_bound (Y : YoungDiagram) (i : ℕ) : Y.colLen i ≤ Y.card := by
  by_contra! b
  have a := add_lt_card (mem_iff_lt_colLen.mpr b)
  change Y.card + i < Y.card at a
  omega

def fringe {h : ℕ} (s : ℕ) (Y : ofCard h) : (Fin s → Fin (h+1)) × (Fin s → Fin (h+1)) :=
  (fun i => ⟨Y.val.rowLen i,Nat.lt_succ_of_le ((row_bound _ _).trans_eq (mem_ofCard.mp Y.2))⟩,
    fun j => ⟨Y.val.colLen j,Nat.lt_succ_of_le ((column_bound _ _).trans_eq (mem_ofCard.mp Y.2))⟩)

lemma injective {h s : ℕ} (ok : h < (s+1)*(s+1)) :
    Function.Injective (fringe (h:=h) s) := by
  intro U V eq
  apply Subtype.ext
  apply YoungDiagram.ext_mem
  rintro ⟨i,j⟩
  by_cases a : i < s
  · have r : U.val.rowLen i = V.val.rowLen i :=
      congrArg Fin.val (congrFun (congrArg Prod.fst eq) ⟨i,a⟩)
    rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen,r]
  by_cases b : j < s
  · have r : U.val.colLen j = V.val.colLen j :=
      congrArg Fin.val (congrFun (congrArg Prod.snd eq) ⟨j,b⟩)
    rw [mem_iff_lt_colLen,mem_iff_lt_colLen,r]
  have no (W : ofCard h) : (i,j) ∉ W.val := by
    intro e
    have t := (succ_mul_succ_le_card e).trans_eq (mem_ofCard.mp W.2)
    exact ok.not_ge ((Nat.mul_le_mul (Nat.succ_le_succ (le_of_not_gt a))
      (Nat.succ_le_succ (le_of_not_gt b))).trans t)
  exact iff_of_false (no U) (no V)

theorem shapes (h : ℕ) : Fintype.card (ofCard h) ≤ (h+1)^(2*h.sqrt) := by
  have b := Fintype.card_le_of_injective _ (injective (Nat.lt_succ_sqrt h))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add,two_mul] using b

end Diameter250.Parts
