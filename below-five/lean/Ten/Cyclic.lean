import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index

namespace Ten.Cyclic
variable {G : Type*} [Group G] [Finite G]

/-- Two finite subgroups lose at most the ambient cardinality on intersection. -/
theorem product_le (U V : Subgroup G) :
    Nat.card U * Nat.card V ≤ Nat.card G * Nat.card ↥(U ⊓ V) := by
  have h : U.relIndex V ≤ U.index := by
    rw [← U.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top
      (by rw [U.relIndex_top_right]; exact Subgroup.index_ne_zero)
  calc
    _ = Nat.card U * (U.relIndex V * Nat.card ↥(U ⊓ V)) := by
      rw [U.relIndex_mul_card V]
    _ ≤ Nat.card U * (U.index * Nat.card ↥(U ⊓ V)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = _ := by rw [← mul_assoc, mul_comm (Nat.card U), U.index_mul_card]

/-- Subgroups in the same finite cyclic overgroup are determined by size. -/
theorem common_cyclic {V X Y : Subgroup G} [IsCyclic V] (hx : X ≤ V)
    (hy : Y ≤ V) (h : Nat.card X = Nat.card Y) : X = Y := by
  have hsub : X.subgroupOf V = Y.subgroupOf V := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hx).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hy).toEquiv, h]
  ext x
  by_cases hv : x ∈ V
  · change (⟨x, hv⟩ : V) ∈ X.subgroupOf V ↔ (⟨x, hv⟩ : V) ∈ Y.subgroupOf V
    rw [hsub]
  · exact iff_of_false (fun h => hv (hx h)) (fun h => hv (hy h))

/-- An automorphism of order coprime to φ(|G|) fixes every invariant
cyclic subgroup pointwise, including when the ambient group is nonabelian. -/
theorem fixes_invariant (a : MulAut G) (X : Subgroup G) [IsCyclic X]
    (hx : X.map a.toMonoidHom = X)
    {m : ℕ} (ha : a ^ m = 1) (hc : Nat.Coprime m (Nat.card G).totient) :
    ∀ x ∈ X, a x = x := by
  let r : MulAut X := (a.subgroupMap X).trans (MulEquiv.subgroupCongr hx)
  have he (x : X) : (r x : G) = a x := rfl
  have hr (n : ℕ) (x : X) : ((r ^ n) x : G) = (a ^ n) x := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, he, ih]
  have hp : r ^ m = 1 := by
    ext x
    exact (hr m x).trans (by rw [ha]; rfl)
  have hd : orderOf r ∣ (Nat.card G).totient := by
    have hd' := orderOf_dvd_natCard r
    rw [IsCyclic.card_mulAut] at hd'
    exact hd'.trans (Nat.totient_dvd_of_dvd X.card_subgroup_dvd_card)
  have hone : r = 1 := orderOf_eq_one_iff.mp
    ((hc.of_dvd_left (orderOf_dvd_of_pow_eq_one hp)).eq_one_of_dvd hd)
  intro x h
  exact (he ⟨x,h⟩).symm.trans (by rw [hone]; rfl)

/-- Section 23. A cyclic subgroup U and its image intersect in a
subgroup fixed pointwise by a. This gives the sharp quadratic lower bound. -/
theorem fixed_count (a : MulAut G) (U : Subgroup G) [IsCyclic U]
    {m : ℕ} (ha : a ^ m = 1) (hc : Nat.Coprime m (Nat.card G).totient) :
    Nat.card U ^ 2 ≤ Nat.card G * Nat.card {x : G // a x = x} := by
  let V := U.map a.toMonoidHom
  let X := U ⊓ V
  have : IsCyclic V := isCyclic_of_surjective (a.subgroupMap U)
    (a.subgroupMap U).surjective
  have : IsCyclic X := Subgroup.isCyclic_of_le (show X ≤ U from inf_le_left)
  have hx : X.map a.toMonoidHom = X := by
    apply common_cyclic (V := V)
    · exact Subgroup.map_mono (show X ≤ U from inf_le_left)
    · exact inf_le_right
    · exact (Nat.card_congr (a.subgroupMap X).toEquiv).symm
  have hf := fixes_invariant a X hx ha hc
  have hk : Nat.card X ≤ Nat.card {x : G // a x = x} := by
    exact Nat.card_le_card_of_injective (fun x : X => (⟨x, hf x x.property⟩ : {x : G // a x = x}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {x : G // a x = x} => z.val) h))
  have hv : Nat.card U = Nat.card V := Nat.card_congr (a.subgroupMap U).toEquiv
  calc
    _ = Nat.card U * Nat.card V := by rw [pow_two, ← hv]
    _ ≤ Nat.card G * Nat.card X := product_le U V
    _ ≤ _ := Nat.mul_le_mul_left _ hk

#print axioms fixed_count

end Ten.Cyclic
