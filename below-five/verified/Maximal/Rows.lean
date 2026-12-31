import Maximal.Tally

/-!
# The commutator pairing with the derived subgroup

For commuting modulo a central subgroup, taking the commutator
with one fixed element is multiplicative on the other subgroup.
-/
open Subgroup
open scoped Classical commutatorElement
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

variable {Z D : Subgroup G}

omit [Finite G] in
def row (a : G) {M : Type*} [Group M] (f : M →* G)
    (good : ∀ x, ⁅a,f x⁆ ∈ center G) : M →* G where
  toFun x := ⁅a,f x⁆
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,commutatorElement_mul_right_eq_mul_conj,mul_assoc _ (f x) ⁅a,f y⁆,
      mem_center_iff.mp (good y) (f x),←mul_assoc _ ⁅a,f y⁆ (f x), mul_assoc _ (f x),mul_inv_cancel,mul_one]

omit [Finite G] in
theorem full_row {M : Type*} [Group M] (f : M →* G) (Z : Subgroup G)
    (simple : ∀ T : Subgroup G, T ≤ Z → T ≠ ⊥ → Z ≤ T)
    (inside : ∀ y, f y ∈ Z) (nz : ¬∀ y, f y = 1) : f.range = Z := by
  have h : f.range ≤ Z := by
    rintro _ ⟨y,rfl⟩
    exact inside y
  exact le_antisymm h (simple _ h (fun eq => nz (fun y =>
    (eq_bot_iff_forall _).mp eq _ ⟨y,rfl⟩)))

theorem count_rows (D Z : Subgroup G) (pos : 1 < Nat.card Z)
    (inside : ⁅(⊤ : Subgroup G),D⁆ ≤ Z) (central : Z ≤ center G)
    (simple : ∀ T : Subgroup G, T ≤ Z → T ≠ ⊥ → Z ≤ T) :
    Nat.card (centralizer (D : Set G)) * Nat.card D =
      Nat.card ((center G).subgroupOf D) * Nat.card G := by
  let : Fintype G := Fintype.ofFinite G
  have p (x : G) (y : D) : ⁅x,D.subtype y⁆ ∈ Z :=
    inside (commutator_mem_commutator (mem_top _) y.property)
  have q (y : D) (x : G) : ⁅y.val,(MonoidHom.id G) x⁆ ∈ Z := by
    rw [MonoidHom.id_apply,←commutatorElement_inv]
    exact Z.inv_mem (p x y)
  refine pairing Z pos (centralizer (D : Set G)) ((center G).subgroupOf D)
    (fun x => row x D.subtype fun y => central (p x y))
    (fun y => row y.val (MonoidHom.id G) fun x => central (q y x)) ?_ ?_ ?_ ?_ ?_
  · intro x y
    exact (commutatorElement_eq_one_iff_mul_comm (g₁:=x) (g₂:=y.val)).trans
      (eq_comm.trans commutatorElement_eq_one_iff_mul_comm.symm)
  · intro x hx y
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp hx _ y.property).symm
  · intro x hx
    apply full_row _ _ simple (p x)
    exact fun triv => hx (mem_centralizer_iff.mpr (fun z hz =>
      (commutatorElement_eq_one_iff_mul_comm.mp (triv ⟨z,hz⟩)).symm))
  · intro y hy x
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hy x).symm
  · intro y hy
    apply full_row _ _ simple (q y)
    exact fun triv => hy (mem_center_iff.mpr (fun x =>
      (commutatorElement_eq_one_iff_mul_comm.mp (triv x)).symm))

#print axioms count_rows
end SparseAction
end
