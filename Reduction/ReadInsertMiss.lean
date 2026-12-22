import Reduction.ReadInsertBase
import Reduction.ReadBudget

/-! Lemma 9.2. The completed list belongs to the candidate set at each
position. Passing to the next prefix retains exactly the candidates with
the correct letter. This identifies the actual test with the logarithmic
telescope in training_loss, including the last position. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t : ℕ} {S : Finset (A n)} {r W : ℝ} {F : Finset (Fin n)}
  {T D : Block n (t+1)}

lemma miss_iff (hd : D ∈ listImages S r T F) (i : Fin (t+1)) :
    D i ∉ likely S r F W T D i ↔ failsAt (listImages S r T F) D W i.val := by
  let C := candidates S r F T D i
  have ne : C.Nonempty := ⟨D,mem_filter.mpr ⟨hd,fun _ _ => rfl⟩⟩
  have inside : D i ∈ F := (mem_filter.mp hd).2 i
  have now : leftCount (listImages S r T F) D i.val = (C.card:ℝ) := by
    simp only [leftCount,C,candidates,Fin.lt_def]
  have nextCount : leftCount (listImages S r T F) D (i.val+1) =
      ((C.filter fun z => z i = D i).card:ℝ) := by
    have eq : ((listImages S r T F).filter fun z =>
        ∀ j : Fin (t+1), j.val < i.val+1 → z j = D j) =
        C.filter fun z => z i = D i := by
      ext z
      simp only [C,candidates,mem_filter,Fin.lt_def]
      constructor
      · rintro ⟨hz,h⟩
        exact ⟨⟨hz,fun j hj => h j (by omega)⟩,h i (by omega)⟩
      · rintro ⟨⟨hz,h⟩,hi⟩
        refine ⟨hz,fun j hj => ?_⟩
        by_cases e : j = i
        · subst j; exact hi
        exact h j (by omega)
    unfold leftCount
    rw [eq]
  unfold failsAt
  rw [now,nextCount]
  change D i ∉ (F.filter fun x => C.Nonempty ∧
    (C.card:ℝ) ≤ W * ((C.filter fun z => z i = x).card:ℝ)) ↔ _
  simp only [mem_filter,inside,ne,true_and,not_le]

lemma miss_count (hd : D ∈ listImages S r T F) :
    (univ.filter fun i => D i ∉ likely S r F W T D i).card =
      ((range (t+1)).filter (failsAt (listImages S r T F) D W)).card := by
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(miss_iff hd i).mp (mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    obtain ⟨u,miss⟩ := mem_filter.mp hj
    let i : Fin (t+1) := ⟨j,mem_range.mp u⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(miss_iff hd i).mpr miss⟩,rfl⟩

/-- Count the misses before sampling the position, with repetitions allowed. -/
theorem miss_bound (hw : 1 < W) (hd : D ∈ listImages S r T F) :
    ((univ.filter fun i => D i ∉ likely S r F W T D i).card:ℝ) * log W ≤
      log ((listImages S r T F).card:ℝ) := by
  rw [miss_count hd]
  exact training_loss hd (zero_lt_one.trans hw)

end Babai.Alt.Reading.Insert
end
