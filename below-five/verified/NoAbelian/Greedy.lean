import Ten.HalfSupport

/-!
# An arbitrary set of short generators has a small generating subset

An escape at every stage doubles a set of short words. There is no
assumption on the structure of the group or the number of generators.
-/
open Finset Ten.Law
open scoped Classical
noncomputable section
namespace NoAbelian
variable {G : Type*} [Group G] {Y : Set G} {S : Finset G} {h i : ℕ} {d : Gauge G} {A B : ℝ}

def Ready (Y : Set G) (h : ℕ) :=
  ∃ S : Finset G, (S:Set G) ⊆ Y ∧ S.card ≤ h ∧ Subgroup.closure (S:Set G) = Subgroup.closure Y

theorem chain (pos : 0 ≤ A) (short : ∀ g ∈ Y, d.dist g ≤ A)
    (bad : ¬Ready Y h) (le : i ≤ h) :
    ∃ S F : Finset G, (S:Set G) ⊆ Y ∧ S.card ≤ i ∧ F.card = 2^i ∧
    ∀ x ∈ F, x ∈ Subgroup.closure (S:Set G) ∧ d.dist x ≤ i*A := by
  induction i with
  | zero =>
    refine ⟨∅,{1},by simp,by simp,by simp,?_⟩
    intro x hx
    rw [mem_singleton.mp hx,d.unit]
    exact ⟨Subgroup.one_mem _,by simp⟩
  | succ i ih =>
    obtain ⟨S,F,sub,c,card,inside⟩ := ih (by omega)
    have out : ∃ g ∈ Y, g ∉ Subgroup.closure (S:Set G) := by
      by_contra! no
      exact bad ⟨S,sub,by omega,le_antisymm (Subgroup.closure_mono sub)
        ((Subgroup.closure_le _).mpr no)⟩
    obtain ⟨g,mem,ne⟩ := out
    have dis : Disjoint F (F.image (fun x => g*x)) := by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
      have z := Subgroup.mul_mem _ ((inside _ hy).1) (Subgroup.inv_mem _ (inside x hx).1)
      rw [mul_inv_cancel_right] at z
      exact ne z
    have inc : Subgroup.closure (S:Set G) ≤ Subgroup.closure (↑(insert g S):Set G) :=
      Subgroup.closure_mono (by rw [coe_insert]; exact Set.subset_insert _ _)
    refine ⟨insert g S,F ∪ F.image (fun x => g*x),?_,?_,?_,?_⟩
    · rw [coe_insert]
      exact Set.insert_subset mem sub
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ c)
    · rw [card_union_of_disjoint dis,card_image_of_injective F (mul_right_injective g),
        card,pow_succ,mul_two]
    intro y hy
    rw [Nat.cast_succ]
    rcases mem_union.mp hy with hy|hy
    · exact ⟨inc (inside _ hy).1,by linarith only [pos,(inside _ hy).2]⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (show g ∈ (↑(insert g S):Set G)
      from mem_insert_self _ _)) (inc (inside x hx).1),
      by linarith only [short g mem,(inside _ hx).2,d.triangle g x]⟩

theorem compact (pos : 0 ≤ A) (short : ∀ g ∈ Y, d.dist g ≤ A)
    (cap : ∀ F : Finset G, (∀ x ∈ F, d.dist x ≤ h*A) → F.card < 2^h) :
    Ready Y h := by
  by_contra no
  obtain ⟨_,F,_,_,card,inside⟩ := chain pos short no le_rfl
  exact (cap F (fun x hx => (inside _ hx).2)).ne card

#print axioms compact
end NoAbelian
end
