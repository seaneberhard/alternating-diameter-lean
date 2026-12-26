import Reduction.ReadInsertBase

/-! Section 9, testing a guess. The width is bounded for every observed
word, including wrong guesses and empty fibres. For the true guess, the
list at the inserted position is exactly the prediction made when reading
the completed input from left to right. -/
noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t : ℕ} {S : Finset (A n)} {r W : ℝ} {F : Finset (Fin n)}

/-- A candidate contributes to at most one next letter. The nonemptiness
condition in the rule prevents spurious answers when the prefix is absent. -/
theorem likely_width (hW : 0 < W) (T D : Block n (t+1)) (i : Fin (t+1)) :
    ((likely S r F W T D i).card:ℝ) ≤ W := by
  let C := candidates S r F T D i
  let L := likely S r F W T D i
  have h (x : Fin n) (hx : x ∈ L) :
      C.Nonempty ∧ (C.card:ℝ) ≤ W * ((C.filter fun z => z i = x).card:ℝ) :=
    (mem_filter.mp hx).2
  change (L.card:ℝ) ≤ W
  by_cases ne : L.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have cp : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h x hx).1)
    have parts : (∑ y ∈ L, ((C.filter fun z => z i = y).card:ℝ)) ≤ C.card := by
      have a := sum_card_fiberwise_eq_card_filter C L (fun z => z i)
      have b := a.trans_le (card_le_card (filter_subset _ _))
      exact_mod_cast b
    apply le_of_mul_le_mul_right _ cp
    calc
      (L.card:ℝ)*C.card = ∑ _y ∈ L, (C.card:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ y ∈ L, W * ((C.filter fun z => z i = y).card:ℝ) :=
        sum_le_sum fun y hy => (h y hy).2
      _ ≤ W*C.card := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left parts hW.le
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero]
    exact hW.le

theorem rule_width (hW : 0 < W) (i : Fin (t+1)) (D U : Block n t) (y : Fin n) :
    (((rule S r F W : Rule n t) i D U y).card:ℝ) ≤ W :=
  likely_width hW (i.insertNth y U) (i.insertNth y D) i

/-- The placeholder used in the training list is never inspected, because
the prefix stops just before the chosen position. -/
theorem candidates_insert (T : Block n (t+1)) (i : Fin (t+1)) (D : Block n t)
    (x y : Fin n) :
    candidates S r F T (i.insertNth x D) i = candidates S r F T (i.insertNth y D) i := by
  have pre (j : Fin (t+1)) (hj : j < i) :
      (i.insertNth x D : Block n (t+1)) j = (i.insertNth y D : Block n (t+1)) j := by
    rw [Fin.insertNth_apply_below hj, Fin.insertNth_apply_below hj]
  unfold candidates
  apply filter_congr
  intro z _
  exact ⟨fun h j hj => (h j hj).trans (pre j hj),
    fun h j hj => (h j hj).trans (pre j hj).symm⟩

/-- In the true experiment the same letter is inserted before and after
applying Y. This identity holds pointwise, even with repeated inputs. -/
theorem rule_hit (i : Fin (t+1)) (D : Block n t) (Y : A n) (x : Fin n) :
    x ∈ (rule S r F W : Rule n t) i D (outcome (Y,D)) (Y.val x) ↔
    x ∈ likely S r F W (outcome (Y,i.insertNth x D)) (i.insertNth x D) i := by
  have e : (i.insertNth (Y.val x) (outcome (Y,D)) : Block n (t+1)) =
      outcome (Y,i.insertNth x D) := by
    funext j
    cases j using Fin.succAboveCases i <;> simp [outcome]
  unfold rule
  rw [e]
  unfold likely
  rw [candidates_insert (S:=S) (r:=r) (F:=F) _ i D (Y.val x) x]

#print axioms rule_width
#print axioms rule_hit

end Babai.Alt.Reading.Insert
end
