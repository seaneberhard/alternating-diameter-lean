import Turn.Small

/-!
# The descent gives a small invariant subgroup at small index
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

variable [Finite G] [Finite Ω] [Finite B]

theorem descend (q23 : q = 2 ∨ q = 3) (sec : Sections G q b)
    (obeys : Obeys f obs) (d : ℕ) (a : Place q H J x) (w : Window f obs H x W)
    (bound : Nat.card (orbit H x) ≤ n)
    (size : ∀ y ∈ orbit H x, Nat.card (B ⧸ obs y) ≤ n) :
    Small f n (n^(3*d)*H.index) ∨
      2^d * H.relIndex J ≤ b * Nat.card (orbit H x)^4 := by
  induction d generalizing H J x W with
  | zero =>
    right
    rw [pow_zero,one_mul]
    exact (sec H J a.sub a.ab a.pow).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (orbit_pos H x)))
  | succ d ih =>
    by_cases short : ∀ y ∈ orbit H x, y=x
    · left
      apply (w.one short (size x (mem_orbit_self x))).raise
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos ((orbit_pos H x).trans_le bound))
    obtain ⟨V,U,t⟩ := a.choose q23 (two short)
    obtain ⟨y,mem,T,obs'⟩ := w.child obeys t.below
    obtain ⟨J',p,doubled⟩ := advance_score a t mem
    have sub := ((orbital_stable H x).sub t.below).orbit_sub mem
    have small := (Set.ncard_le_ncard sub).trans bound
    rcases ih p obs' small (fun _ m => size _ (sub m)) with done|z
    · exact .inl (pay (t.index bound) done)
    right
    apply le_of_mul_le_mul_right _ (show 0 < Nat.card (orbit V y)^4 from Nat.pow_pos (orbit_pos V y))
    calc
      _ = 2^d*(2*H.relIndex J*Nat.card (orbit V y)^4) := by rw [pow_succ]; ring
      _ ≤ 2^d*(V.relIndex J'*Nat.card (orbit H x)^4) := Nat.mul_le_mul_left _ doubled
      _ = 2^d*V.relIndex J'*Nat.card (orbit H x)^4 := by ring
      _ ≤ b*Nat.card (orbit V y)^4*Nat.card (orbit H x)^4 := Nat.mul_le_mul_right _ z
      _ = _ := by ring

theorem finish (q23 : q = 2 ∨ q = 3) (sec : Sections G q b)
    (obeys : Obeys f obs) (limit : b*n^4 < 2^d)
    (w : Window f obs ⊤ x W) (bound : Nat.card (orbit (⊤:Subgroup G) x) ≤ n)
    (size : ∀ y ∈ orbit (⊤:Subgroup G) x, Nat.card (B ⧸ obs y) ≤ n) :
    Small f n (n^(3*d)) := by
  have a : Place q (⊤:Subgroup G) ⊤ x :=
    ⟨le_rfl,le_top,fun _ _ => mem_top _,orbital_stable _ _⟩
  rcases descend q23 sec obeys d a w bound size with done|z
  · rwa [index_top,mul_one] at done
  rw [relIndex_self,mul_one] at z
  exact False.elim (limit.not_ge
    (z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))))

#print axioms descend
#print axioms finish
end Turn
end
