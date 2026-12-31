import PrimeCounts.Result
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A prime-order automorphism fixes a large cyclic subgroup

Intersect C and its image. This intersection is preserved by the
automorphism, since inside the image both it and its translate have
the same order. This argument needs neither a Sylow subgroup nor a
characteristic cyclic subgroup of the entire group.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace PrimeCounts
variable {G : Type*} [Group G] [Finite G] {H K D : Subgroup G} {v : G} {p : ℕ}

theorem product (h : H ≤ D) (k : K ≤ D) :
    Nat.card H * Nat.card K ≤ Nat.card (H ⊓ K : Subgroup G) * Nat.card D := by
  have eq := H.relIndex_mul_card D
  rw [inf_eq_left.mpr h] at eq
  have nz : H.relIndex D ≠ 0 := by
    intro e
    rw [e,zero_mul] at eq
    exact (Nat.card_pos (α:=D)).ne eq
  have low := relIndex_le_of_le_right (H:=H) k nz
  calc
    _ = Nat.card H * (H.relIndex K * Nat.card (H ⊓ K : Subgroup G)) :=
      congrArg (Nat.card H * ·) (H.relIndex_mul_card K).symm
    _ ≤ Nat.card H * (H.relIndex D * Nat.card (H ⊓ K : Subgroup G)) := by gcongr
    _ = _ := by rw [←mul_assoc,mul_comm (Nat.card H),eq,mul_comm]

theorem equal [IsCyclic D] (h : H ≤ D) (k : K ≤ D) (e : Nat.card H = Nat.card K) :
    H = K := by
  have t : H.subgroupOf D = K.subgroupOf D := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (subgroupOfEquivOfLe h).toEquiv,
        Nat.card_congr (subgroupOfEquivOfLe k).toEquiv,e]
  exact (map_subgroupOf_eq_of_le h).symm.trans ((congrArg (map D.subtype) t).trans
    (map_subgroupOf_eq_of_le k))

theorem fixed_cyclic [IsCyclic K] (prime : p.Prime) (pow : v^p = 1)
    (norm : v ∈ normalizer (K:Set G)) (miss : ¬p ∣ (Nat.card K).totient) :
    v ∈ centralizer (K:Set G) := by
  let w : normalizer (K:Set G) := ⟨v,norm⟩
  have e : w^p = 1 := Subtype.ext pow
  have h : (K.normalizerMonoidHom w)^p = 1 := by rw [←map_pow,e,map_one]
  have o := orderOf_dvd_natCard (K.normalizerMonoidHom w)
  rw [IsCyclic.card_mulAut] at o
  have one : K.normalizerMonoidHom w = 1 := by
    rw [←orderOf_eq_one_iff]
    exact ((Nat.dvd_prime prime).mp (orderOf_dvd_of_pow_eq_one h)).resolve_right
      (fun eq => miss (eq ▸ o))
  have ker := MonoidHom.mem_ker.mpr one
  rw [normalizerMonoidHom_ker] at ker
  exact ker

theorem fixed_part (h : H ≤ D) [IsCyclic H] (prime : p.Prime) (pow : v^p = 1)
    (norm : v ∈ normalizer (D:Set G)) (miss : ¬p ∣ (Nat.card H).totient) :
    ∃ K : Subgroup G, K ≤ H ∧ v ∈ centralizer (K:Set G) ∧
      Nat.card H ^ 2 ≤ Nat.card K * Nat.card D := by
  let f := (MulAut.conj v).toMonoidHom
  let J := H.map f
  let I := H ⊓ J
  have inj : Function.Injective f := (MulAut.conj v).injective
  have perm : D.map f = D := mem_normalizer_iff_map_conj_eq.mp norm
  have sub : J ≤ D := (map_mono h).trans_eq perm
  have size : Nat.card J = Nat.card H := card_map_of_injective inj
  have cyc : IsCyclic J := isCyclic_of_surjective (H.equivMapOfInjective f inj)
    (H.equivMapOfInjective f inj).surjective
  have onI : v ∈ normalizer (I:Set G) := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    exact equal (D:=J) (map_mono inf_le_left) inf_le_right (card_map_of_injective inj)
  have : IsCyclic I := Subgroup.isCyclic_of_le (show I ≤ H from inf_le_left)
  refine ⟨I,inf_le_left,fixed_cyclic prime pow onI (fun e => miss (e.trans
    (Nat.totient_dvd_of_dvd (card_dvd_of_le (show I ≤ H from inf_le_left))))),?_⟩
  rw [pow_two]
  have upper := product h sub
  rwa [size] at upper

#print axioms fixed_part
end PrimeCounts
end
