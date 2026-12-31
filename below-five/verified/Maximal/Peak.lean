import Mathlib.GroupTheory.Nilpotent

/-!
# Abelian sections and subgroups maximal for abelianization

We give the commutator case of the ab-maximal argument of Thompson.
The argument selecting a subgroup follows Sabatini, Lemma 2,
https://arxiv.org/html/2107.13506v2 . No classification is needed.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

variable {Q : Type*} [Group Q] [Finite Q]

def mass (H : Subgroup G) := (⁅H,H⁆ : Subgroup G).relIndex H

def Peak (G : Type*) [Group G] := ∀ H : Subgroup G, H ≠ ⊤ → mass H < (_root_.commutator G).index

omit [Finite G] in
theorem mass_top : mass (⊤ : Subgroup G) = (_root_.commutator G).index :=
  relIndex_top_right _

omit [Finite G] [Finite Q] in
theorem mass_map {f : G →* Q} (inj : Function.Injective f) (H : Subgroup G) :
    mass (H.map f) = mass H := by
  rw [mass,←map_commutator,relIndex_map_map_of_injective _ _ inj,mass]

omit [Finite G] in
theorem mass_eq (H : Subgroup G) : mass H = (_root_.commutator H).index := by
  have h := mass_map H.subtype_injective ⊤
  rw [Subgroup.map_top,H.range_subtype,mass_top] at h
  exact h

theorem rel_ne {H K : Subgroup G} : H.relIndex K ≠ 0 := by
  intro z
  have h := relIndex_mul_card H K
  rw [z,zero_mul] at h
  exact Nat.card_pos.ne' h.symm

theorem peak_exists (H : Subgroup G) :
    ∃ K : Subgroup G, mass H ≤ mass K ∧ Peak K := by
  let := Fintype.ofFinite (Subgroup G)
  let V := Finset.univ.filter (fun K : Subgroup G => mass H ≤ mass K)
  have h : H ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
  obtain ⟨K,hK,least⟩ := Finset.exists_min_image V (fun K => Nat.card K) ⟨H,h⟩
  have high := (Finset.mem_filter.mp hK).2
  refine ⟨K,high,?_⟩
  intro J small
  rw [← mass_eq K]
  by_contra! le
  have i : J.map K.subtype ∈ V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [mass_map K.subtype_injective]
    exact high.trans le
  have t : J.map K.subtype < K := by
    have w : J.map K.subtype ≤ K := by
      exact (J.map_le_range _).trans_eq K.range_subtype
    refine lt_of_le_of_ne w (fun eq => small ?_)
    have z := comap_map_eq_self_of_injective K.subtype_injective J
    rw [eq] at z
    exact z.symm.trans K.subgroupOf_self
  exact (card_lt_of_lt t).not_ge (least _ i)

theorem Peak.nilpotent (h : Peak G) : Group.IsNilpotent G := by
  refine (Group.isNilpotent_of_finite_tfae (G:=G) |>.out 1 3).mpr ?_
  intro H co
  apply Subgroup.Normal.of_commutator_le
  by_contra no
  have e : H ⊔ _root_.commutator G = ⊤ :=
    co.2 _ (lt_of_le_of_ne le_sup_left (fun t => no (le_sup_right.trans t.ge)))
  have le : ⁅H,H⁆ ≤ _root_.commutator G := commutator_mono le_top le_top
  have c := relIndex_le_of_le_left (L:=H) le rel_ne
  rw [←relIndex_sup_right,e,relIndex_top_right] at c
  exact (h H co.lt_top.ne).not_ge c

omit [Finite Q] in
theorem Peak.descend (h : Peak G) (f : G →* Q) (surj : Function.Surjective f)
    (ker : f.ker ≤ _root_.commutator G) : Peak Q := by
  intro M ne
  let H := M.comap f
  have eq : H.map f = M := map_comap_eq_self_of_surjective surj M
  have small : H ≠ ⊤ := by
    intro z
    rw [z,map_top_of_surjective _ surj] at eq
    exact ne eq.symm
  have a := h H small
  have b : mass M ≤ mass H := by
    rw [←eq,mass,←map_commutator,relIndex_map_map,
      sup_of_le_left (show f.ker ≤ H from M.ker_le_comap f)]
    exact relIndex_le_of_le_left le_sup_left rel_ne
  rw [←map_commutator_of_surjective surj,index_map_eq _ surj ker]
  exact b.trans_lt a

#print axioms peak_exists
#print axioms Peak.nilpotent
#print axioms Peak.descend
end SparseAction
end
