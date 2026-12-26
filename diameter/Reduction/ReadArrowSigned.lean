import Reduction.ReadPlainSigned
import Reduction.ReadArrows
import Reduction.Records

/-! Lemma 10.2. Number the distinct letters of the four tuples once.
The same numbering works for every relabelling. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading.Arrow
variable {n p q : ℕ} {P : Tuples n p} {u : Tuples n q → ℝ}

/-- Factor the four evaluations through the tuple of distinct arrow
endpoints. The resulting signed sum costs at most the factorial of
the number of endpoints, even if some of the four tuples coincide. -/
theorem signed (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    ∃ (X : Tuples n m) (f : Tuples n m → ℝ),
      |∑ x, f x| ≤ (m.factorial : ℝ) ∧ Avoids P f ∧
      ∀ v : A n, f (v • X) =
        u (v • z) * u (v • (T • z)) * (u (v • z') * u (v • (T • z'))) := by
  let U := arrowLabels T z ∪ arrowLabels T z'
  let Z (j : Bool × Bool) : Tuples n q :=
    if j.1 then (if j.2 then z else T • z) else (if j.2 then z' else T • z')
  have mem (j : Bool × Bool) (k : Fin q) : Z j k ∈ U := by
    rcases j with ⟨a,b⟩
    cases a <;> cases b
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
  have all (x : Fin n) (hx : x ∈ U) : ∃ j k, Z j k = x := by
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨k,_,hk⟩ := mem_image.mp h
        exact ⟨(true,true),k,hk⟩
      obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(true,false),k,hk⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(false,true),k,hk⟩
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact ⟨(false,false),k,hk⟩
  let e := U.equivFin.symm
  let X : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let E (j : Bool × Bool) : Tuples U.card q :=
    ⟨fun k => e.symm ⟨Z j k,mem j k⟩,
      fun _ _ h => (Z j).injective (congrArg Subtype.val (e.symm.injective h))⟩
  have base (j : Bool × Bool) (k : Fin q) : X (E j k) = Z j k :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z j k,mem j k⟩)
  let a := fun j k => E j k
  have cov : Incidence.covers a := by
    intro i
    obtain ⟨j,k,hk⟩ := all (X i) (e i).property
    exact ⟨j,(Incidence.mem_letters _ _ _).mpr ⟨k,X.injective ((base j k).trans hk)⟩⟩
  let f (x : Tuples n U.card) := ∏ j, u (face (E j) x)
  refine ⟨X,f,?_,?_,?_⟩
  · have eq (x : Tuples n U.card) : f x = Incidence.form a u x := by
      unfold f Incidence.form
      apply prod_congr rfl
      intro j _
      exact (padded_at u (face (E j) x)).symm
    simp_rw [eq]
    simpa only [Fintype.card_fin] using Plain.signed a hu norm cov
  · intro x hx i l
    obtain ⟨j,hj⟩ := cov l
    obtain ⟨k,hk⟩ := (Incidence.mem_letters _ _ _).mp hj
    have nz : u (face (E j) x) ≠ 0 := by
      intro bad
      exact hx (prod_eq_zero (mem_univ j) bad)
    rw [← hk]
    exact off _ nz i k
  · intro v
    have move (j : Bool × Bool) : face (E j) (v • X) = v • Z j :=
      congrArg (fun y : Tuples n q => v • y)
        (show face (E j) X = Z j from Function.Embedding.ext (base j))
    unfold f
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,move]
    rfl

end Babai.Alt.Reading.Arrow
end
