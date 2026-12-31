import Turn.Rotate

/-!
# Price of adjoining a rotation and a point stabilizer
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}


variable [Finite G]

theorem trio_gain (sub : H ≤ J) (ne : x ≠ y)
    (cycle : ∃ g ∈ H, g • x = y ∧ g • y = z ∧ g • z = x) :
    2*(three H x y z).relIndex (three J x y z) ≤
      (three H x y z).relIndex (trio J x y z) := by
  have large : three J x y z ≠ trio J x y z := by
    intro eq
    obtain ⟨g,hg,p,q⟩ := cycle
    have mem : g ∈ three J x y z := eq.ge ⟨sub hg,.inr (.inl ⟨p,q⟩)⟩
    exact ne ((show g • x=x from mem.1.1.2).symm.trans p)
  let K := three J x y z
  have one : K.relIndex (trio J x y z) ≠ 1 :=
    fun h => large (le_antisymm (pin_trio _ _ _ _) (relIndex_eq_one.mp h))
  have pos : K.relIndex (trio J x y z) ≠ 0 := rel_ne
  have low : 2 ≤ K.relIndex (trio J x y z) := by omega
  have le : three H x y z ≤ K := pin_sub (pin_sub (pin_sub sub x) y) z
  rw [mul_comm,←relIndex_mul_relIndex _ _ _ le (pin_trio _ _ _ _)]
  exact Nat.mul_le_mul_left _ low

omit [Finite G] in
theorem large_count {a b c : ℕ} (first : 3*a < 4*b) (second : 3*a < 4*c) :
    a^3 < 2*(a*b*c) ∨ a = 0 := by
  by_cases pa : a = 0
  · exact .inr pa
  left
  have t : 0 < c := by omega
  have u : 0 < a := by omega
  have v := Nat.mul_lt_mul_of_pos_right first t
  have w := Nat.mul_lt_mul_of_pos_left second u
  have z : a*a < 2*(b*c) := by
    linarith only [v,w,show 0 ≤ b*c from Nat.zero_le _]
  simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using
    Nat.mul_lt_mul_of_pos_right z u

omit [Finite G] in
theorem fee [Finite Ω] (sub : U ≤ H) (m : y ∈ orbit H x) :
    Nat.card U ≤ Nat.card (orbit H x) * Nat.card (pin U y) := by
  have t := ((orbital_stable H x).sub sub).orbit_sub m
  exact (record U y).symm.le.trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard t))

#print axioms trio_gain
#print axioms large_count
end Turn
end
