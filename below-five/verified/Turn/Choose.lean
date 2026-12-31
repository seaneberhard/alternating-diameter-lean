import Turn.Gain

/-!
# Shrink the available orbits or enlarge an elementary abelian quotient

The choice of a pair or a triple makes it possible to keep
the quotient order coprime to the order of the group of vectors.
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}

structure Place (q : ℕ) (H J : Subgroup G) (x : Ω) : Prop where
  sub : H ≤ J
  ab : ⁅J,J⁆ ≤ H
  pow : Killed J H q
  stable : SparseAction.stable J (orbit H x)

structure Change (q : ℕ) (H J : Subgroup G) (x : Ω) (V U : Subgroup G) : Prop where
  below : V ≤ H
  inside : U ≤ J
  sub : V ≤ U
  ab : ⁅U,U⁆ ≤ V
  pow : Killed U V q
  price : Nat.card H ≤ Nat.card (orbit H x)^3 * Nat.card V
  gain : 2*H.relIndex J ≤ V.relIndex U ∨
    (H.relIndex J ≤ V.relIndex U ∧
      ∀ z ∈ orbit H x, 4*Nat.card (orbit V z) ≤ 3*Nat.card (orbit H x))

variable [Finite G] [Finite Ω]

theorem Place.choose (a : Place q H J x) (d : q = 2 ∨ q = 3)
    (big : 2 ≤ Nat.card (orbit H x)) : ∃ V U, Change q H J x V U := by
  let X := Nat.card (orbit H x)
  have pos : 0 < X := orbit_pos H x
  have h₀ : orbit J x = orbit H x := Set.Subset.antisymm
    (a.stable.orbit_sub (mem_orbit_self x)) (fun _ ⟨g,p⟩ => ⟨⟨g.val,a.sub g.property⟩,p⟩)
  have p := pin_transfer a.sub h₀
  have one : Nat.card H ≤ X * Nat.card (pin H x) := (record _ _).symm.le
  by_cases thin : ∀ z ∈ orbit H x, 4*Nat.card (orbit (pin H x) z) ≤ 3*X
  · refine ⟨pin H x,pin J x,pin_le _ _,pin_le _ _,pin_sub a.sub _,pin_ab a.ab _,
      a.pow.pin_step _,one.trans (Nat.mul_le_mul_right _ ?_),.inr ⟨p.ge,thin⟩⟩
    simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1 ≤ 3)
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
    omega
  have wide : X < 2*Nat.card (orbit (pin H x) y) := by omega
  have b := unique_large (a.stable.sub (pin_le J x)) (pin_sub a.sub x) (pin_ab a.ab x) mem wide
  have second := (pin_le H x).trans le_rfl
  have two : Nat.card H ≤ X^2*Nat.card (pin (pin H x) y) := by
    rw [pow_two,mul_assoc]
    exact one.trans (Nat.mul_le_mul_left _ (fee second mem))
  have up := two.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)))
  have yh := pin_sub (pin_sub a.sub x) y
  have yb := pin_ab (pin_ab a.ab x) y
  have yj := (pin_le (pin J x) y).trans (pin_le _ _)
  have sy := (pin_le (pin H x) y).trans (pin_le _ _)
  have score := (pin_transfer (pin_sub a.sub x) b).trans p
  rcases d with rfl|rfl
  · refine ⟨pin (pin H x) y,duo J x y,sy,duo_le _ _ _,yh.trans (pin_pair _ _ _),
      duo_ab a.ab x y,a.pow.two_step _ _,up,.inl ?_⟩
    rw [←score]
    exact pair_gain a.sub ne (swapping mem wide)
  by_cases stop : ∀ z ∈ orbit H x, 4*Nat.card (orbit (pin (pin H x) y) z) ≤ 3*X
  · exact ⟨_,_,sy,yj,yh,yb,(a.pow.pin_step x).pin_step y,up,.inr ⟨score.ge,stop⟩⟩
  push Not at stop
  obtain ⟨z,hz,third⟩ := stop
  have c := unique_large (a.stable.sub yj) yh yb hz
    (show X < 2*Nat.card (orbit (pin (pin H x) y) z) by omega)
  have strong : X^3 < 2*Nat.card (orbit H (x,y,z)) := by
    rw [third_size]
    exact (large_count large third).resolve_right pos.ne'
  refine ⟨three H x y z,trio J x y z,(pin_le _ _).trans sy,trio_le _ _ _ _,
    (pin_sub yh z).trans (pin_trio _ _ _ _),trio_ab a.ab x y z,a.pow.three_step _ _ _,?_,.inl ?_⟩
  · rw [pow_succ,mul_assoc]
    exact two.trans (Nat.mul_le_mul_left _ (fee sy hz))
  rw [←score,←pin_transfer yh c]
  exact trio_gain a.sub ne (rotate mem hz strong)

#print axioms Place.choose
end Turn
end
