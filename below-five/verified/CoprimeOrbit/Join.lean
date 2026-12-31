import CoprimeOrbit.Split

/-!
# Combining a regular vector and a list of witnesses

For a nontrivial automorphism, at least one of two complementary
invariant summands must detect it.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}

open Finset
variable {P Q : Finset B}

structure Certificate (f : G →* MulAut B) (U : Subgroup G) (W : Subgroup B)
    (x : B) (P : Finset B) : Prop where
  mem : x ∈ W
  bound : 2^P.card ≤ Nat.card W
  list : ∀ z ∈ P, z ≠ 1
  regular : ∀ a ∈ U, f a x = x → ∀ y ∈ W, f a y = y
  seen : ∀ a ∈ U, (∀ z ∈ P, z ∉ moved W f a) → ∀ y ∈ W, f a y = y

theorem agrees (s : Invariant f U W) (t : Invariant f U Y)
    (sep : ∀ z ∈ W, z ∈ Y → z = 1)
    (hx : x ∈ W) (hy : y ∈ Y) (ha : a ∈ U)
    (h : f a (x*y) = x*y) : f a x = x ∧ f a y = y := by
  rw [map_mul] at h
  have eq : f a x / x = y / f a y := by
    rw [div_eq_div_iff_mul_eq_mul, h, mul_comm]
  have z := sep _ (W.div_mem (s _ ha _ hx) hx) (eq.symm ▸ Y.div_mem hy (t _ ha _ hy))
  exact ⟨div_eq_one.mp z,(div_eq_one.mp (eq.symm.trans z)).symm⟩

theorem both [Finite B] (s : Y ≤ W) (t : T ≤ W) (sep : ∀ z ∈ Y, z ∈ T → z = 1)
    (card : Nat.card Y * Nat.card T = Nat.card W)
    (h : ∀ z ∈ Y, f a z = z) (k : ∀ z ∈ T, f a z = z) :
    ∀ z ∈ W, f a z = z := by
  let m := fun z : Y × T => (⟨z.1.val*z.2.val,W.mul_mem (s z.1.property)
    (t z.2.property)⟩ : W)
  have inj : Function.Injective m := by
    rintro ⟨i,j⟩ ⟨l,r⟩ e
    have u : i.val*j.val = l.val*r.val := congrArg Subtype.val e
    have w : i.val/l.val = r.val/j.val := by
      rw [div_eq_div_iff_mul_eq_mul,u,mul_comm]
    have z := sep _ (Y.div_mem i.property l.property)
      (w.symm ▸ T.div_mem r.property j.property)
    exact Prod.ext (Subtype.ext (div_eq_one.mp z))
      (Subtype.ext (div_eq_one.mp (w.symm.trans z)).symm)
  have surj := ((Nat.bijective_iff_injective_and_card m).mpr ⟨inj,by rw [Nat.card_prod,card]⟩).2
  intro z hz
  obtain ⟨⟨u,v⟩,e⟩ := surj ⟨z,hz⟩
  have p : u.val * v.val = z := congrArg Subtype.val e
  rw [←p,map_mul,h _ u.property,k _ v.property]

theorem moved_mono (s : Y ≤ W) (a : G) : moved Y f a ≤ moved W f a := by
  intro u hu
  obtain ⟨v,h,rfl⟩ := mem_moved.mp hu
  exact mem_moved.mpr ⟨v,s h,rfl⟩

theorem combine [Finite B] (s : Y ≤ W) (t : T ≤ W)
    (u : Invariant f U Y) (v : Invariant f U T)
    (sep : ∀ z ∈ Y, z ∈ T → z = 1) (card : Nat.card Y * Nat.card T = Nat.card W)
    (l : Certificate f U Y x P) (r : Certificate f U T y Q) :
    Certificate f U W (x*y) (P ∪ Q) := by
  refine ⟨W.mul_mem (s l.mem) (t r.mem),?_,?_,?_,?_⟩
  · apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (card_union_le P Q))
    rw [pow_add,←card]
    exact Nat.mul_le_mul l.bound r.bound
  · intro z hz
    exact (mem_union.mp hz).elim (l.list z) (r.list z)
  · intro a ha eq
    obtain ⟨p,q⟩ := agrees u v sep l.mem r.mem ha eq
    exact both s t sep card (l.regular _ ha p) (r.regular _ ha q)
  intro a ha no
  exact both s t sep card
    (l.seen _ ha (fun z hz m => no z (mem_union_left _ hz) (moved_mono s a m)))
    (r.seen _ ha (fun z hz m => no z (mem_union_right _ hz) (moved_mono t a m)))

#print axioms combine
end CoprimeOrbit
end
