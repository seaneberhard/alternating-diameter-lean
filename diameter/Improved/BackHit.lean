import Improved.Chance

/-!
# Images coming back to a short list

For a relabelled permutation Y and a prescribed set of 32 sources, a return
of all the images to a short list forces either 20 fixed points or four
disjoint nonloop arrows. The second random relabelling in the decoder is
independent of this test.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code.Draw
open Classical
variable {n k q j m t : ℕ} {u : A n} {T D U : Finset (Fin n)}
  {B : Finset (A n)} {μ : Babai.Law B}

variable (h : Draw μ m t q)
include h

lemma prescribed (hj : j ≤ 12*q) (hu : U.card = j) (D : Finset (Fin n)) :
    μ.prob (fun W => ∀ z ∈ U, (W⁻¹).val z ∈ D) ≤
      (D.card:ℝ)^j*((1+(n:ℝ)⁻¹)*(n.descFactorial j:ℝ)⁻¹) := by
  let test := fun (f : ↥U → ↥D) (W : A n) => ∀ z : ↥U, (W⁻¹).val z = (f z).val
  have c : ((univ : Finset (↥U → ↥D)).card:ℝ) = (D.card:ℝ)^j := by
    simp [hu]
  rw [←c]
  refine μ.union_bound univ test ?_ ?_
  · intro W _ hw
    exact ⟨fun z => ⟨_,hw z z.property⟩,mem_univ _,fun _ => rfl⟩
  intro f _
  by_cases e : ∃ V, test f V
  · obtain ⟨V,hV⟩ := e
    let a : Tuples n j := (Fintype.equivFinOfCardEq (α:=↥U) (by simp [hu])).symm.toEmbedding.trans
      (Function.Embedding.subtype fun x => x ∈ U)
    refine le_trans (μ.prob_mono ?_) (h.spread.inverse.upper hj a (V⁻¹ • a))
    intro W _ hw
    apply Function.Embedding.ext
    intro i
    have hi : a i ∈ U := ((Fintype.equivFinOfCardEq (α:=↥U) (by simp [hu])).symm i).property
    exact (hw ⟨_,hi⟩).trans (hV ⟨_,hi⟩).symm
  apply μ.cap
  intro W _
  rw [bit_no (fun pr => e ⟨W,pr⟩)]
  positivity

lemma nonloops (hj : 2*j ≤ 12*q) (hu : U.card = j) (D : Finset (Fin n)) (u : A n) :
    μ.prob (fun W => Uncrossed 1 (signal u W).val U ∧
        ∀ z ∈ U, (signal u W).val z ∈ D) ≤
      (D.card:ℝ)^j*((n:ℝ)^j*((1+(n:ℝ)⁻¹)*(n.descFactorial (2*j):ℝ)⁻¹)) := by
  let test := fun (f : ↥U → ↥D) (W : A n) => Uncrossed 1 (signal u W).val U ∧
    ∀ z : ↥U, (signal u W).val z = (f z).val
  have c : ((univ : Finset (↥U → ↥D)).card:ℝ) = (D.card:ℝ)^j := by
    simp [hu]
  rw [←c]
  refine μ.union_bound univ test ?_ ?_
  · intro W _ hw
    exact ⟨fun z => ⟨_,hw.2 z z.property⟩,mem_univ _,hw.1,fun _ => rfl⟩
  intro f _
  by_cases e : ∃ V, test f V
  · obtain ⟨V,hV⟩ := e
    refine le_trans (μ.prob_mono ?_) ((h.spread.inverse.matches
      (by positivity) hj hu hV.1 (graph u)).trans ?_)
    · intro W _ hw z hz
      apply signal_graph.mp
      exact (hw.2 ⟨_,hz⟩).trans (hV.2 ⟨_,hz⟩).symm
    gcongr
    exact graph_le u
  apply μ.cap
  intro W _
  rw [bit_no (fun pr => e ⟨W,pr⟩)]
  positivity

def returnsTo (u : A n) (U D : Finset (Fin n)) (W : A n) :=
  ∀ x ∈ U, (signal u W).val x ∈ D

lemma return_count (hu : (fixed u).card = m) (hs : U.card = 32) (hd : D.card = t) :
    μ.prob (returnsTo u U D) ≤
      ((32:ℕ).choose 20:ℝ)*((m:ℝ)^20*((1+(n:ℝ)⁻¹)*(n.descFactorial 20:ℝ)⁻¹)) +
      ((32:ℕ).choose 4:ℝ)*((t:ℝ)^4*((n:ℝ)^4*((1+(n:ℝ)⁻¹)*(n.descFactorial 8:ℝ)⁻¹))) := by
  have ql := h.trial.repeats
  let pf := fun (I : Finset (Fin n)) (W : A n) => ∀ x ∈ I, (W⁻¹).val x ∈ fixed u
  let pm := fun (I : Finset (Fin n)) (W : A n) =>
    Uncrossed 1 (signal u W).val I ∧ ∀ x ∈ I, (signal u W).val x ∈ D
  let P := fun W => ∃ I ∈ U.powersetCard 20, pf I W
  let Q := fun W => ∃ I ∈ U.powersetCard 4, pm I W
  have f : μ.prob P ≤ ((32:ℕ).choose 20:ℝ)*
      ((m:ℝ)^20*((1+(n:ℝ)⁻¹)*(n.descFactorial 20:ℝ)⁻¹)) := by
    rw [←hs,←card_powersetCard,←hu]
    exact μ.union_bound _ pf (fun _ _ e => e)
      (fun _ he => h.prescribed (by omega) (mem_powersetCard.mp he).2 _)
  have z : μ.prob Q ≤ ((32:ℕ).choose 4:ℝ)*
      ((t:ℝ)^4*((n:ℝ)^4*((1+(n:ℝ)⁻¹)*(n.descFactorial 8:ℝ)⁻¹))) := by
    rw [←hs,←card_powersetCard,←hd]
    exact μ.union_bound _ pm (fun _ _ e => e)
      (fun _ he => h.nonloops (by omega) (mem_powersetCard.mp he).2 _ _)
  refine (μ.split_le ?_).trans (add_le_add f z)
  intro W _ hw
  let A := U.filter fun x => (signal u W).val x = x
  by_cases e : 20 ≤ A.card
  · obtain ⟨I,hi,hc⟩ := exists_subset_card_eq e
    exact .inl ⟨I,mem_powersetCard.mpr ⟨hi.trans (filter_subset _ _),hc⟩,
      fun _ a => signal_fixed.mp (mem_filter.mp (hi a)).2⟩
  have hc : 3*4 ≤ (U \ A).card := by
    rw [card_sdiff_of_subset (show A ⊆ U from filter_subset _ _)]
    omega
  have hn : ∀ x ∈ U \ A, (1 : Perm (Fin n)) x ≠ (signal u W).val x := by
    intro x hx ex
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,ex.symm⟩)
  obtain ⟨I,hi,ic,sep⟩ := uncross hn hc
  exact .inr ⟨I,mem_powersetCard.mpr ⟨hi.trans sdiff_subset,ic⟩,sep,
    fun x a => hw x ((hi.trans sdiff_subset) a)⟩

end Diameter250.Code.Draw
