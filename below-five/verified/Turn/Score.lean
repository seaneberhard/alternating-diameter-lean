import Turn.Choose

/-!
# The quotient order divided by the fourth power of the orbit size
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}


theorem shrink {a b : ℕ} (h : 4*b ≤ 3*a) : 2*b^3 ≤ a^3 := by
  have t := Nat.pow_le_pow_left h 3
  rw [mul_pow,mul_pow] at t
  omega

theorem score {X Y Z q t r : ℕ} (a : Y ≤ X) (z : Z ≤ X)
    (h : 2*q ≤ t ∨ (q ≤ t ∧ 4*Y ≤ 3*X)) (g : t*Y ≤ r*Z) :
    2*q*Y^4 ≤ r*X^4 := by
  have b : 2*q*Y^3 ≤ t*X^3 := by
    rcases h with m|⟨m,e⟩
    · exact Nat.mul_le_mul m (Nat.pow_le_pow_left a _)
    rw [mul_comm 2 q,mul_assoc]
    exact Nat.mul_le_mul m (shrink e)
  calc
    _ = 2*q*Y^3*Y := by ring
    _ ≤ t*X^3*Y := Nat.mul_le_mul_right _ b
    _ = t*Y*X^3 := by ring
    _ ≤ r*X*X^3 := Nat.mul_le_mul_right _ (g.trans (Nat.mul_le_mul_left _ z))
    _ = _ := by ring

variable [Finite G] [Finite Ω]

theorem advance_score (a : Place q H J x) (step : Change q H J x V U) (mem : y ∈ orbit H x) :
    ∃ J' : Subgroup G, Place q V J' y ∧
      2*H.relIndex J*Nat.card (orbit V y)^4 ≤ V.relIndex J'*Nat.card (orbit H x)^4 := by
  let J' := keep U (orbit V y)
  have sub : V ≤ J' := (orbital_stable V y).into step.sub
  have inside : J' ≤ U := keep_le _ _
  have e : ⁅J',J'⁆ ≤ V := (commutator_mono inside inside).trans step.ab
  have l : orbit U y ⊆ orbit H x := (a.stable.sub step.inside).orbit_sub mem
  have m : orbit V y ⊆ orbit H x := ((orbital_stable H x).sub step.below).orbit_sub mem
  refine ⟨J',?_⟩
  refine ⟨⟨sub,e,fun _ h => step.pow _ (inside h),keep_stable _ _⟩,?_⟩
  exact score (Set.ncard_le_ncard m) (Set.ncard_le_ncard l)
    (step.gain.imp_right (fun h => ⟨h.1,h.2 y mem⟩)) (restrict_score step.sub step.ab y)

#print axioms score
#print axioms advance_score
end Turn
end
