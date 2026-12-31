import SmallAction.Double

/-!
# The size bound for an action with bounded abelian sections

Run the induction until the quotient bound prevents the next step.
The degree used in charging a pair of pins is the original degree.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

variable [Finite G] [Fintype Ω] {d : ℕ}

theorem descend (u : Bounds G b) (room : b*b < 2^(k+1)) (d : ℕ)
    (a : Station b H J x)
    (big : (Nat.card Ω * Nat.card Ω)^d * threshold b k < Nat.card H) :
    2^d * H.relIndex J ≤ b * Nat.card (orbit H x)^2 := by
  induction d generalizing H J x with
  | zero =>
    rw [pow_zero,one_mul]
    have e := (relIndex_le_of_le_left (L:=J) a.ab rel_ne).trans (u.ab J)
    exact e.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (orbit_pos _ _)))
  | succ d ih =>
    have p : 0 < Nat.card Ω := Nat.card_pos_iff.mpr ⟨⟨x⟩,inferInstance⟩
    have high : b < Nat.card H :=
      (threshold_ge u.pos k).trans_lt ((Nat.le_mul_of_pos_left _
        (Nat.pow_pos (Nat.mul_pos p p))).trans_lt big)
    obtain ⟨V,W,t⟩ := a.take high
    have v : (Nat.card Ω*Nat.card Ω)^d * threshold b k < Nat.card V := by
      by_contra! no
      apply big.not_ge
      rw [pow_succ',mul_assoc]
      exact t.price.trans (Nat.mul_le_mul_left _ no)
    have low := ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos p p))).trans_lt v)
    obtain ⟨J',y,next,doubled⟩ := advance u room a t low
    have z := ih next v
    apply le_of_mul_le_mul_right _ (show 0 < Nat.card (orbit V y)^2 from Nat.pow_pos (orbit_pos V y))
    calc
      _ = 2^d*(2*H.relIndex J*Nat.card (orbit V y)^2) := by rw [pow_succ]; ring
      _ ≤ 2^d*(V.relIndex J'*Nat.card (orbit H x)^2) := Nat.mul_le_mul_left _ doubled
      _ = 2^d*V.relIndex J'*Nat.card (orbit H x)^2 := by ring
      _ ≤ b*Nat.card (orbit V y)^2*Nat.card (orbit H x)^2 := Nat.mul_le_mul_right _ z
      _ = _ := by ring

theorem estimate (pos : 0 < Nat.card Ω) (u : Bounds G b) (room : b*b < 2^(k+1))
    (steps : b * Nat.card Ω ^ 2 < 2^d)
    (small : Nat.card (kernel (⊤ : Subgroup G) (Set.univ:Set Ω)) ≤ b) :
    Nat.card G ≤ (Nat.card Ω*Nat.card Ω)^d * threshold b k := by
  by_contra! big
  have t : (Nat.card Ω*Nat.card Ω)^d * threshold b k < Nat.card (⊤ : Subgroup G) :=
    big.trans_eq card_top.symm
  have high : threshold b k < Nat.card (⊤ : Subgroup G) :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos pos pos))).trans_lt t
  obtain ⟨x,_,s⟩ := choose_orbit u room high small
  have a : Station b (⊤ : Subgroup G) ⊤ x := ⟨le_rfl,le_top,orbital_stable _ _,s⟩
  have e := descend u room d a t
  rw [relIndex_self,mul_one] at e
  exact steps.not_ge (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.card_le_card_of_injective (Subtype.val : orbit (⊤:Subgroup G) x → Ω)
      Subtype.val_injective) _)))

#print axioms estimate
end SparseAction
end
