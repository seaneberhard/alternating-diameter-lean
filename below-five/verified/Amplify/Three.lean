import Incidences.Exclude

/-!
# Killing a subgroup of order at most the degree by three pins

Keep the identity contribution separate in each averaging step.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}
variable [Fintype Ω] [Finite G]


theorem select_letter (s : Sparse G Ω F) (pos : 0 < Fintype.card Ω) (H : Subgroup G) :
    ∃ x : Ω, Fintype.card Ω * Nat.card (pin H x) ≤ Fintype.card Ω + Nat.card H * F := by
  have : Nonempty Ω := Fintype.card_pos_iff.mp pos
  obtain ⟨x,_,lo⟩ := Finset.exists_min_image univ (fun x : Ω => Nat.card (pin H x)) univ_nonempty
  refine ⟨x,le_trans ?_ (sum_count s H)⟩
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun y hy => lo y hy)

def Room (m F : ℕ) := m*F + F^2*(F+1) < m^2

theorem Room.positive {m : ℕ} (room : Room m F) : F < m := by
  unfold Room at room
  by_contra! big
  exact room.not_ge ((pow_two m).le.trans ((Nat.mul_le_mul_left _ big).trans
    (Nat.le_add_right _ _)))

theorem three_letters (s : Sparse G Ω F) (room : Room (Fintype.card Ω) F)
    (low : Nat.card H ≤ Fintype.card Ω) :
    ∃ x y z : Ω, pin (pin (pin H x) y) z = ⊥ := by
  have p : 0 < Fintype.card Ω := Nat.zero_lt_of_lt room.positive
  obtain ⟨x,hx⟩ := select_letter s p H
  obtain ⟨y,hy⟩ := select_letter s p (pin H x)
  obtain ⟨z,hz⟩ := select_letter s p (pin (pin H x) y)
  have a : Nat.card (pin H x) ≤ F+1 := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,mul_one,add_comm]
    exact hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _)
  refine ⟨x,y,z,?_⟩
  by_contra ne
  have b := (Nat.mul_le_mul_left (Fintype.card Ω) (show 2 ≤ Nat.card (pin (pin (pin H x) y) z) from card_two ne)).trans hz
  rw [mul_two] at b
  have c := Nat.le_of_add_le_add_left b
  have d := hy.trans (Nat.add_le_add_left (Nat.mul_le_mul_right F a) _)
  unfold Room at room
  apply room.not_ge
  calc
    _ = Fintype.card Ω * Fintype.card Ω := sq _
    _ ≤ Fintype.card Ω * (Nat.card (pin (pin H x) y)*F) := Nat.mul_le_mul_left _ c
    _ ≤ (Fintype.card Ω+(F+1)*F)*F := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ d
    _ = _ := by ring

def CrossBound (G : Type*) [Group G] (n : ℕ) :=
  ∀ R S : Subgroup G, n < Nat.card R → n < Nat.card S → ⁅R,S⁆ = ⊥ → False

omit [Finite G] in
theorem CrossBound.ab (t : CrossBound G b) (h : ⁅H,H⁆ = ⊥) : Nat.card H ≤ b :=
  le_of_not_gt fun u => t H H u u h

end SparseAction
end
