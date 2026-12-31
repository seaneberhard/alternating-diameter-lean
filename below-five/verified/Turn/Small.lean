import Turn.Windows

/-!
# The singleton case and index accounting
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}
variable {B : Type*} [CommGroup B] {f : G →* MulAut B} {W T L : Subgroup B}
    {obs : Ω → Subgroup B}

def Small (f : G →* MulAut B) (n r : ℕ) :=
  ∃ H : Subgroup G, ∃ W : Subgroup B,
    H.index ≤ r ∧ W ≠ ⊥ ∧ Nat.card W ≤ n ∧ Invariant f H W

theorem Small.raise {r t : ℕ} (s : Small f n r) (up : r ≤ t) : Small f n t := by
  obtain ⟨H,W,h,m⟩ := s
  exact ⟨H,W,h.trans up,m⟩

theorem Window.one [Finite B] (w : Window f obs H x W) (all : ∀ y ∈ orbit H x, y = x)
    (size : Nat.card (B ⧸ obs x) ≤ n) : Small f n H.index := by
  let read := fun a : W => QuotientGroup.mk' (obs x) a.val
  have inj : Function.Injective read := by
    intro a b e
    have m : a.val/b.val ∈ obs x := QuotientGroup.eq_iff_div_mem.mp e
    exact Subtype.ext (div_eq_one.mp (w.see _ (W.div_mem a.property b.property)
      (fun y hy => (all y hy).symm ▸ m)))
  exact ⟨H,W,le_rfl,w.ne,(Nat.card_le_card_of_injective read inj).trans size,w.inv⟩

theorem two [Finite Ω] (fail : ¬ ∀ y ∈ orbit H x, y = x) : 2 ≤ Nat.card (orbit H x) := by
  push Not at fail
  obtain ⟨y,m,e⟩ := fail
  have sub : ({y,x} : Set Ω) ⊆ orbit H x := by
    intro a h
    rcases h with rfl|rfl
    · exact m
    exact mem_orbit_self _
  exact (Set.ncard_pair e).ge.trans (Set.ncard_le_ncard sub)

theorem Change.index [Finite G] (h : Change q H J x V U) (size : Nat.card (orbit H x) ≤ n) :
    V.index ≤ n^3 * H.index := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card V from Nat.card_pos)
  rw [index_mul_card]
  have c := h.price.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _))
  calc
    _ = H.index * Nat.card H := (index_mul_card _).symm
    _ ≤ H.index * (n^3*Nat.card V) := Nat.mul_le_mul_left _ c
    _ = _ := by ring

theorem pay {v h : ℕ} (cost : v ≤ n^3*h) (m : Small f n (n^(3*d)*v)) :
    Small f n (n^(3*(d+1))*h) := by
  apply m.raise
  rw [Nat.mul_succ,pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ cost

#print axioms Window.one
#print axioms Change.index
end Turn
end
