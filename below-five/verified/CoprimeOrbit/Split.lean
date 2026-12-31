import Mathlib.GroupTheory.Nilpotent

/-!
# Splitting by one coprime automorphism

All abelian groups in this argument are written multiplicatively.
The moving part is the image of the difference from the identity.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}

def FixedOn (f : G →* MulAut B) (U : Subgroup G) (W : Subgroup B) :=
  ∀ a ∈ U, ∀ x ∈ W, f a x = x

def Invariant (f : G →* MulAut B) (U : Subgroup G) (W : Subgroup B) :=
  ∀ a ∈ U, ∀ x ∈ W, f a x ∈ W

def Compatible (f : G →* MulAut B) (U : Subgroup G) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ x, f a (f b x) = f b (f a x)

theorem Compatible.of_comm (c : ⁅U,U⁆ = ⊥) (f : G →* MulAut B) :
    Compatible f U := by
  intro a ha b hb x
  have h := mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp c ha) _ hb
  change b * a = a * b at h
  simpa only [map_mul,MulAut.mul_apply] using congrArg (fun g => f g x) h.symm

def delta (W : Subgroup B) (f : G →* MulAut B) (a : G) : W →* B where
  toFun x := f a x.val / x.val
  map_one' := by simp
  map_mul' x y := by simp only [Subgroup.coe_mul,map_mul,div_mul_div_comm]

def still (W : Subgroup B) (f : G →* MulAut B) (a : G) :=
  (delta W f a).ker.map W.subtype

def moved (W : Subgroup B) (f : G →* MulAut B) (a : G) :=
  (delta W f a).range

theorem mem_still : x ∈ still W f a ↔ x ∈ W ∧ f a x = x := by
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z.property,div_eq_one.mp h⟩
  rintro ⟨m,e⟩
  exact ⟨⟨x,m⟩,div_eq_one.mpr e,rfl⟩

theorem mem_moved : x ∈ moved W f a ↔ ∃ y ∈ W, f a y / y = x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨⟨y,hy⟩,rfl⟩

theorem orders (W : Subgroup B) (f : G →* MulAut B) (a : G) :
    Nat.card (still W f a) * Nat.card (moved W f a) = Nat.card W := by
  unfold still moved
  rw [Subgroup.card_map_of_injective W.subtype_injective,card_ker_mul_card_range]

theorem still_le (W : Subgroup B) (f : G →* MulAut B) (a : G) : still W f a ≤ W :=
  fun _ h => (mem_still.mp h).1

theorem moved_le (s : Invariant f U W) (ha : a ∈ U) : moved W f a ≤ W := by
  intro x hx
  obtain ⟨y,m,rfl⟩ := mem_moved.mp hx
  exact W.div_mem (s _ ha _ m) m

theorem keep_still (s : Invariant f U W) (c : Compatible f U) (ha : a ∈ U) :
    Invariant f U (still W f a) := by
  intro b hb x hx
  obtain ⟨m,e⟩ := mem_still.mp hx
  exact mem_still.mpr ⟨s _ hb _ m,by rw [c a ha b hb,e]⟩

theorem keep_moved (s : Invariant f U W) (c : Compatible f U) (ha : a ∈ U) :
    Invariant f U (moved W f a) := by
  intro b hb x hx
  obtain ⟨y,m,rfl⟩ := mem_moved.mp hx
  exact mem_moved.mpr ⟨_,s _ hb y m,by rw [map_div,c a ha b hb]⟩

theorem apart (cp : Nat.Coprime (Nat.card U) (Nat.card B)) (ha : a ∈ U)
    (m : x ∈ still W f a) (r : x ∈ moved W f a) : x = 1 := by
  have fix := (mem_still.mp m).2
  obtain ⟨y,_,e⟩ := mem_moved.mp r
  have pow (i : ℕ) : f (a^i) y = x^i * y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',map_mul,MulAut.mul_apply,ih,map_mul,map_pow,fix,
        div_eq_iff_eq_mul.mp e,pow_succ,mul_assoc]
  have b := pow (Nat.card U)
  rw [orderOf_dvd_iff_pow_eq_one.mp (U.orderOf_dvd_natCard ha),map_one,MulAut.one_apply] at b
  have ux : x^Nat.card U = 1 := mul_right_cancel (b.symm.trans (one_mul y).symm)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cp
    (orderOf_dvd_of_pow_eq_one ux) (orderOf_dvd_natCard _))

#print axioms apart
end CoprimeOrbit
end
