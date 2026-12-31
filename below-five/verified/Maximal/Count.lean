import Maximal.Action

/-!
# Averaging point stabilizers

Two successive choices suffice to separate a subgroup of order
at most the degree when F(F+1) is smaller than the degree.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

variable [Fintype Ω] [Finite G]

omit [Finite G] [Fintype Ω] in
theorem pin_count (H : Subgroup G) (x : Ω) [Fintype H] :
    Nat.card (pin H x) = ∑ g : H, if g.val • x = x then (1:ℕ) else 0 := by
  let e : (pin H x).subgroupOf H ≃* pin H x := subgroupOfEquivOfLe (pin_le _ _)
  rw [←Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [mem_subgroupOf,mem_pin]

theorem sum_count (s : Sparse G Ω F) (H : Subgroup G) :
    ∑ x : Ω, Nat.card (pin H x) ≤ Fintype.card Ω + Nat.card H * F := by
  let : Fintype H := Fintype.ofFinite H
  simp_rw [pin_count H]
  rw [sum_comm]
  have c (g : H) : (∑ x : Ω, if g.val • x = x then (1:ℕ) else 0) ≤
      (if g = 1 then Fintype.card Ω else 0) + F := by
    by_cases a : g=1
    · simp [a]
    · simpa [a,fixed] using s g.val (fun e => a (Subtype.ext e))
  apply le_trans (sum_le_sum (fun g _ => c g))
  simp [sum_add_distrib,Nat.card_eq_fintype_card]

theorem select (s : Sparse G Ω F) (room : F*(F+1) < Fintype.card Ω) (H : Subgroup G) :
    ∃ x : Ω, Fintype.card Ω * Nat.card (pin H x) ≤ Fintype.card Ω + Nat.card H * F := by
  have pos : 0 < Fintype.card Ω := Nat.zero_le _ |>.trans_lt room
  have : Nonempty Ω := Fintype.card_pos_iff.mp pos
  obtain ⟨x,_,lo⟩ := Finset.exists_min_image univ (fun x : Ω => Nat.card (pin H x)) univ_nonempty
  refine ⟨x,le_trans ?_ (sum_count s H)⟩
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun y hy => lo y hy)

theorem two_letters (s : Sparse G Ω F) (room : F*(F+1) < Fintype.card Ω)
    (low : Nat.card H ≤ Fintype.card Ω) :
    ∃ x y : Ω, pin (pin H x) y = ⊥ := by
  obtain ⟨x,hx⟩ := select s room H
  obtain ⟨y,hy⟩ := select s room (pin H x)
  have p : 0 < Fintype.card Ω := (Nat.zero_le _).trans_lt room
  have small : Nat.card (pin H x) ≤ F+1 := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,mul_one,add_comm]
    exact hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _)
  refine ⟨x,y,?_⟩
  by_contra ne
  have b : 2 ≤ Nat.card (pin (pin H x) y) := card_two ne
  have z := (Nat.mul_le_mul_left _ b).trans (hy.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ small) _))
  rw [mul_comm (F+1),mul_two] at z
  omega

theorem clash (s : Sparse G Ω F) (room : F*(F+1) < Fintype.card Ω)
    (a : Fintype.card Ω < Nat.card R) (b : Fintype.card Ω < Nat.card S)
    (comm : ⁅R,S⁆ = ⊥) : False := by
  obtain ⟨x,h⟩ := select s room R
  have z := small_orbit s b comm x
  have p : 0 < Nat.card R := Nat.card_pos
  have small : Fintype.card Ω * Nat.card (pin R x) ≤ Nat.card R * (F+1) := by
    rw [mul_add,mul_one,add_comm]
    exact h.trans (Nat.add_le_add_right a.le _)
  have result : Fintype.card Ω * Nat.card R ≤ F*(F+1) * Nat.card R := by
    calc
      _ = Nat.card (orbit R x) * (Fintype.card Ω * Nat.card (pin R x)) := by
        rw [mul_left_comm,record]
      _ ≤ F*(Nat.card R*(F+1)) := Nat.mul_le_mul z small
      _ = _ := by ring
  exact room.not_ge (le_of_mul_le_mul_right result p)

#print axioms two_letters
#print axioms clash
end SparseAction
end
