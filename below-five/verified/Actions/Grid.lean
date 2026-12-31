import Actions.Range

/-!
# A full symmetric action supplies the adjacent shifts

Label the block with a rectangular array indexed by batches and
positions within a batch. Swap consecutive rows.
-/
open Finset Equiv Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P Z : Finset Ω} {L b : ℕ} {R : ℝ}

def Full (f : G →* Perm Ω) (d : Gauge G) (R : ℝ) (P Z : Finset Ω) :=
  ∀ σ : Perm Z, ∃ g : G, d.dist g ≤ R ∧ Fixes f g P ∧ ∀ z : Z, f g z = (σ z).val

theorem in_front (B : ℕ → Finset Ω) (j : ℕ) (z : Ω) :
    z ∈ front B j ↔ ∃ i < j, z ∈ B i := by
  induction j with
  | zero => simp [front,span]
  | succ j ih =>
    rw [next,mem_union,ih]
    constructor
    · rintro (⟨i,h,t⟩|u)
      · exact ⟨i,by omega,t⟩
      exact ⟨j,by omega,u⟩
    · rintro ⟨i,h,t⟩
      by_cases e : i=j
      · subst i
        exact Or.inr t
      exact Or.inl ⟨i,by omega,t⟩

section
variable (e : Fin L × Fin b ≃ Z)

def row (i : ℕ) :=
  Z.filter fun z => ∃ h : z ∈ Z, (e.symm ⟨z,h⟩).1.val = i

theorem in_row (i : ℕ) (z : Ω) :
    z ∈ row e i ↔ ∃ h : z ∈ Z, (e.symm ⟨z,h⟩).1.val = i := by
  rw [row,mem_filter]
  exact ⟨And.right,fun ⟨h,t⟩ => ⟨h,h,t⟩⟩

theorem row_card (i : ℕ) (_ : i < L) : (row e i).card ≤ b := by
  let inc (t : row e i) : Z := ⟨t.val,(mem_filter.mp t.property).1⟩
  let F (t : row e i) := (e.symm (inc t)).2
  have first (t : row e i) : (e.symm (inc t)).1.val = i := by
    obtain ⟨_,h⟩ := (in_row e i _).mp t.property
    exact h
  have inj : Function.Injective F := by
    intro u v h
    have a := e.symm.injective (Prod.ext (Fin.ext ((first u).trans (first v).symm)) h)
    have h' : (inc u).val = (inc v).val := congrArg Subtype.val a
    exact Subtype.ext h'
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective F inj

theorem all_rows : front (row e) L = Z := by
  ext z
  rw [in_front]
  constructor
  · rintro ⟨i,_,hi⟩
    exact (mem_filter.mp hi).1
  intro h
  exact ⟨_,(e.symm ⟨z,h⟩).1.isLt,(in_row e _ _).mpr ⟨h,rfl⟩⟩

theorem exchanges (full : Full f d R P Z) : Shifts f d P (row e) L R := by
  intro i hi
  let a : Fin L := ⟨i,by omega⟩
  let b' : Fin L := ⟨i+1,hi⟩
  let σ : Perm Z := e.symm.trans ((prodCongr (swap a b') (Equiv.refl (Fin b))).trans e)
  have act (x : Fin L) (y : Fin b) : σ (e (x,y)) = e (swap a b' x,y) := by
    simp [σ]
  obtain ⟨g,hg,fix,eq⟩ := full σ
  have send (x : Fin L) (y : Fin b) : f g (e (x,y)) = (e (swap a b' x,y)).val := by
    rw [eq,act]
  refine ⟨g,⟨hg,fix,?_⟩,?_⟩
  · intro z hz
    obtain ⟨j,hj,hz⟩ := (in_front _ _ _).mp hz
    obtain ⟨h,t⟩ := (in_row e _ _).mp hz
    let v : Z := ⟨z,h⟩
    obtain ⟨⟨x,y⟩,q⟩ := e.surjective v
    change (e.symm v).1.val = j at t
    rw [← q,e.symm_apply_apply] at t
    have xa : x ≠ a := by
      intro u
      have : x.val=i := congrArg Fin.val u
      change x.val = j at t
      omega
    have xb : x ≠ b' := by
      intro u
      have : x.val=i+1 := congrArg Fin.val u
      change x.val = j at t
      omega
    change f g v.val = v.val
    rw [← q,send,swap_apply_of_ne_of_ne xa xb]
  · intro z hz
    obtain ⟨h,t⟩ := (in_row e _ _).mp hz
    let v : Z := ⟨z,h⟩
    obtain ⟨⟨x,y⟩,q⟩ := e.surjective v
    change (e.symm v).1.val = i+1 at t
    rw [← q,e.symm_apply_apply] at t
    have eqx : x=b' := Fin.ext t
    subst x
    refine ⟨(e (a,y)).val,(in_row e _ _).mpr ⟨(e (a,y)).property,?_⟩,?_⟩
    · change (e.symm (e (a,y))).1.val=i
      rw [e.symm_apply_apply]
    rw [send,swap_apply_left,q]

#print axioms exchanges
end
end JoinActions
end
