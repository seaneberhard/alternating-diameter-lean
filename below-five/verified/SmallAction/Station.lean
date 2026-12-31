import SmallAction.Large
import SmallAction.Pair

/-!
# A move along a branch

Keep an abelian quotient J/H and one H-orbit, invariant under J,
on which the kernel of H has order at most b. Either fixing one
point cuts every resulting orbit at least in half, or fixing two
points adds a factor of two to the abelian quotient.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

variable {V W' : Subgroup G}

structure Station (b : ℕ) (H J : Subgroup G) (x : Ω) : Prop where
  sub : H ≤ J
  ab : ⁅J,J⁆ ≤ H
  invariant : stable J (orbit H x)
  small : Nat.card (kernel H (orbit H x)) ≤ b

structure Step (H J : Subgroup G) (x : Ω) (V W : Subgroup G) : Prop where
  below : V ≤ H
  inside : W ≤ J
  sub : V ≤ W
  ab : ⁅W,W⁆ ≤ V
  price : Nat.card H ≤ (Nat.card Ω * Nat.card Ω) * Nat.card V
  gain : 2*H.relIndex J ≤ V.relIndex W ∨
    (H.relIndex J ≤ V.relIndex W ∧
      ∀ z ∈ orbit H x, 2*Nat.card (orbit V z) ≤ Nat.card (orbit H x))

theorem pin_transfer [Finite Ω] (sub : H ≤ J) (same : orbit J x = orbit H x) :
    (pin H x).relIndex (pin J x) = H.relIndex J := by
  have e := pin_score sub x
  rw [same] at e
  exact Nat.eq_of_mul_eq_mul_right (orbit_pos H x) e

variable [Finite G] [Fintype Ω]

theorem Station.nontrivial (a : Station b H J x) (big : b < Nat.card H) :
    2 ≤ Nat.card (orbit H x) := by
  have z : ∃ y ∈ orbit H x, y ≠ x := by
    by_contra! same
    have h : H ≤ kernel H (orbit H x) := by
      intro g hg
      refine ⟨hg,fun y hy => ?_⟩
      rw [same y hy]
      exact same _ (mem_orbit x (⟨g,hg⟩:H))
    exact big.not_ge ((card_le_of_le h).trans a.small)
  obtain ⟨y,hy,ne⟩ := z
  have l : ({y,x}:Set Ω) ⊆ orbit H x := by
    intro u hu
    rcases hu with rfl|rfl
    · exact hy
    · exact mem_orbit_self _
  exact (Set.ncard_pair ne).ge.trans (Set.ncard_le_ncard l)

theorem Station.take (a : Station b H J x) (big : b < Nat.card H) :
    ∃ V W : Subgroup G, Step H J x V W := by
  have h₀ : orbit J x = orbit H x := Set.Subset.antisymm
    (a.invariant.orbit_sub (mem_orbit_self x)) (fun _ ⟨g,p⟩ => ⟨⟨g.val,a.sub g.property⟩,p⟩)
  have p := pin_transfer a.sub h₀
  have price (L : Subgroup G) (y : Ω) : Nat.card L ≤ Nat.card Ω * Nat.card (pin L y) := by
    rw [Nat.card_eq_fintype_card (α:=Ω)]
    exact record_le _ _
  by_cases thin : ∀ z ∈ orbit H x, 2*Nat.card (orbit (pin H x) z) ≤ Nat.card (orbit H x)
  · refine ⟨pin H x,pin J x,pin_le _ _,pin_le _ _,pin_sub a.sub _,pin_ab a.ab _,?_,
      .inr ⟨p.ge,thin⟩⟩
    have pos : 0 < Nat.card Ω := Nat.card_pos_iff.mpr ⟨⟨x⟩,inferInstance⟩
    exact (price H x).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos))
  push Not at thin
  obtain ⟨y,mem,large⟩ := thin
  have ne : x ≠ y := by
    rintro rfl
    have t : orbit (pin H x) x = {x} := by
      apply Set.Subset.antisymm
      · rintro z ⟨g,rfl⟩
        exact g.property.2
      exact Set.singleton_subset_iff.mpr (mem_orbit_self x)
    have c : Nat.card (orbit (pin H x) x) = 1 := by simp [t]
    have d := a.nontrivial big
    omega
  have q := unique_large (a.invariant.sub (pin_le J x)) (pin_sub a.sub x)
    (pin_ab a.ab x) mem large
  refine ⟨pin (pin H x) y,duo J x y,(pin_le _ _).trans (pin_le _ _),duo_le _ _ _,
    (pin_sub (pin_sub a.sub x) y).trans (pin_pair _ _ _),duo_ab a.ab x y,?_,.inl ?_⟩
  · rw [mul_assoc]
    exact (price H x).trans (Nat.mul_le_mul_left _ (price (pin H x) y))
  · rw [←p,←pin_transfer (pin_sub a.sub x) q]
    exact pair_gain a.sub ne (swapping mem large)

#print axioms Station.take
end SparseAction
end
