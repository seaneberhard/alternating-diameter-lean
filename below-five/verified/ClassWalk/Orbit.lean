import ClassWalk.Variance

/-!
# An edge from a proper part of a conjugacy orbit
-/
open Subgroup Finset
open scoped Classical
noncomputable section
namespace ClassWalk
variable {G : Type*} [Group G] [Fintype G]
    {T : Finset G} {x y z p : G} {m k j r : ℕ} {μ : G → ℝ}


def orbit (T : Finset G) (p : G) : Finset G := univ.filter fun y =>
  ∃ a ∈ Subgroup.closure (T : Set G), a*p*a⁻¹=y

lemma mem : z ∈ orbit T p ↔ ∃ a ∈ Subgroup.closure (T : Set G), a*p*a⁻¹=z := by
  simp [orbit]

lemma self (T : Finset G) (p : G) : p ∈ orbit T p := by
  exact mem.mpr ⟨1,Subgroup.one_mem _,by simp⟩

lemma move {a : G} (ha : a ∈ T) (h : x ∈ orbit T p) : rev a x ∈ orbit T p := by
  obtain ⟨b,hb,rfl⟩ := mem.mp h
  exact mem.mpr ⟨a⁻¹*b, Subgroup.mul_mem _
    (Subgroup.inv_mem _ (Subgroup.subset_closure ha)) hb, by unfold rev;group⟩

lemma invMove {a : G} (ha : a ∈ T) (h : rev a x ∈ orbit T p) : x ∈ orbit T p := by
  obtain ⟨b,hb,e⟩ := mem.mp h
  refine mem.mpr ⟨a*b,Subgroup.mul_mem _ (Subgroup.subset_closure ha) hb,?_⟩
  simpa [rev,mul_assoc] using congrArg (fun y => a*y*a⁻¹) e

omit [Fintype G] in
lemma gen {S : Finset G} (stable : ∀ a ∈ T, ∀ x, rev a x ∈ S ↔ x ∈ S)
    (a : G) (ha : a ∈ Subgroup.closure (T : Set G)) :
    ∀ x, rev a x ∈ S ↔ x ∈ S := by
  induction ha using Subgroup.closure_induction with
  | mem g h => exact stable g h
  | one => simp [rev]
  | mul g t _ _ u v =>
    intro z
    rw [show rev (g*t) z = rev t (rev g z) by simp [rev,mul_assoc],v,u]
  | inv g _ u =>
    intro z
    simpa [rev,mul_assoc] using (u (rev g⁻¹ z)).symm

lemma boundary {S : Finset G} (h : S ⊆ orbit T p)
    (e : S.Nonempty) (small : S.card < (orbit T p).card) :
    ∃ a ∈ T, ∃ z, (z ∈ S ∧ rev a z ∉ S) ∨ (rev a z ∈ S ∧ z ∉ S) := by
  by_contra! bad
  have stable : ∀ a ∈ T, ∀ x, rev a x ∈ S ↔ x ∈ S := by
    intro a ha x
    exact ⟨(bad a ha x).2,(bad a ha x).1⟩
  obtain ⟨x,hx⟩ := e
  obtain ⟨a,ha,rfl⟩ := mem.mp (h hx)
  have hp : p ∈ S := by
    simpa [rev, mul_assoc] using (gen stable a ha _).mpr hx
  apply small.not_ge
  apply card_le_card
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem.mp hy
  simpa [rev,mul_assoc] using (gen stable b⁻¹ (Subgroup.inv_mem _ hb) _).mpr hp

end ClassWalk
end
