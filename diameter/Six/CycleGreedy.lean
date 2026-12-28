import Six.CycleSingle

/-!
# Counting ordered choices of disjoint hits

Paper.tex, lines 145–165. One can count ordered choices directly. Each
earlier edge forbids at most four choices, since both shifted paths are
injective. This avoids the cost of choosing colours and dividing by
factorials.
-/

noncomputable section
open Finset Babai Babai.Alt
open Six.CycleSample
namespace Six.CycleGreedy

variable {α : Type*} [DecidableEq α] {T j H : ℕ}

lemma avoid (f : Fin T → Bool → α) (hf : ∀ s, Function.Injective (fun i => f i s))
    (P : Finset (Fin T)) (R : Finset α) :
    P.card ≤ (P.filter (fun i => ∀ s, f i s ∉ R)).card + 2*R.card := by
  let A (s : Bool) := P.filter fun i => f i s ∈ R
  have h (s : Bool) : (A s).card ≤ R.card :=
    card_le_card_of_injOn (fun i => f i s) (fun _ hi => (mem_filter.mp hi).2) (hf s).injOn
  have sub : P.filter (fun i => ¬ ∀ s, f i s ∉ R) ⊆ A true ∪ A false := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_filter.mp hi
    push Not at h'
    obtain ⟨s,hs⟩ := h'
    cases s
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hs⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hs⟩)
  have m := (card_le_card sub).trans (card_union_le _ _)
  have := card_filter_add_card_filter_not (s := P) (p := fun i => ∀ s, f i s ∉ R)
  have := h true
  have := h false
  omega

lemma pack (f : Fin T → Bool → α) (hf : ∀ s, Function.Injective (fun i => f i s))
    (hs : ∀ i, Function.Injective (f i)) (P : Finset (Fin T))
    (R : Finset α) (bound : H + 4*j + 2*R.card ≤ P.card) :
    ∃ F : (Fin j → Fin H) ↪ (Fin j → Fin T), ∀ x,
      (∀ i, F x i ∈ P) ∧ (∀ i s, f (F x i) s ∉ R) ∧
        Function.Injective (fun p : Fin j × Bool => f (F x p.1) p.2) := by
  induction j generalizing R with
  | zero =>
    exact ⟨⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩,
      fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun p => Fin.elim0 p.1⟩⟩
  | succ j ih =>
    let D := P.filter (fun i => ∀ s, f i s ∉ R)
    have hd : H ≤ D.card := by have := avoid f hf P R; unfold D; omega
    let g := (Fin.castLEEmb hd).trans D.equivFin.symm.toEmbedding
    let K (a : Fin H) := R ∪ univ.image (f (g a).val)
    have hk (a) : (K a).card ≤ R.card + 2 :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans
        (by simp : (univ : Finset Bool).card ≤ 2)) _)
    choose F hF using fun a => ih (K a) (by have := hk a; omega)
    let G (x : Fin (j+1) → Fin H) : Fin (j+1) → Fin T :=
      Fin.cons (g (x 0)).val (F (x 0) (fun i => x i.succ))
    have inj : Function.Injective G := by
      intro x y he
      have e : x 0 = y 0 := g.injective (Subtype.ext (by simpa [G] using congrFun he 0))
      have e' : (fun i : Fin j => x i.succ) = fun i => y i.succ := by
        apply (F (y 0)).injective
        funext i
        simpa [G,e] using congrFun he i.succ
      funext i
      cases i using Fin.cases
      · exact e
      exact congrFun e' _
    refine ⟨⟨G,inj⟩,?_⟩
    intro x
    let a := x 0
    let y := fun i : Fin j => x i.succ
    have e := mem_filter.mp (g a).property
    obtain ⟨hp,hr,hf'⟩ := hF a y
    have diff (i : Fin j) (s t : Bool) : f (F a y i) s ≠ f (g a).val t :=
      fun e => hr i s (mem_union_right _ (mem_image.mpr ⟨t,mem_univ _,e.symm⟩))
    change (∀ i, G x i ∈ P) ∧ (∀ i s, f (G x i) s ∉ R) ∧
      Function.Injective (fun p : Fin (j+1) × Bool => f (G x p.1) p.2)
    refine ⟨?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact e.1
      | succ i => exact hp i
    · intro i s
      cases i using Fin.cases with
      | zero => exact e.2 s
      | succ i => exact fun h => hr i s (mem_union_left _ h)
    rintro ⟨i,s⟩ ⟨k,t⟩ h
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact Prod.ext rfl (hs _ h)
      | succ k => exact (diff k t s h.symm).elim
    | succ i =>
      cases k using Fin.cases with
      | zero => exact (diff i s t h).elim
      | succ k =>
        have eq : (i,s) = (k,t) := hf' h
        cases eq
        rfl

end Six.CycleGreedy
end
