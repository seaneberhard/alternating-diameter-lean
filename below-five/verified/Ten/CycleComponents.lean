import Ten.SymmetricChoices
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Choose
import Ten.CouponBound

/-!
# Alternating groups on initial segments

For i ≥ 2 a representative for the image j of i can be chosen as
the identity or as a single three-cycle in the first i+1 letters.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Equiv Equiv.Perm Finset

abbrev Alt (n : ℕ) := alternatingGroup (Fin n)

variable {n : ℕ}

def segment (n i : ℕ) : Subgroup (Alt n) where
  carrier := {g | ∀ x : Fin n, i ≤ x.val → g.val x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x hi
    change g.val (h.val x) = x
    rw [hh x hi,hg x hi]
  inv_mem' := by
    intro g hg x hi
    change (g.val⁻¹) x = x
    rw [Perm.inv_def,Equiv.symm_apply_eq]
    exact (hg x hi).symm

theorem inc {i j : ℕ} (h : i ≤ j) : segment n i ≤ segment n j :=
  fun _ hg x hx => hg x (h.trans hx)

theorem beginning {i : ℕ} (h : i ≤ 2) : segment n i = ⊥ := by
  apply le_bot_iff.mp
  intro g hg
  suffices g.val = 1 from Subgroup.mem_bot.mpr (Subtype.ext this)
  have size : g.val.support.card ≤ 2 := by
    let toSmall : ↥g.val.support → Fin 2 := fun x => ⟨x.val.val,by
      by_contra! e
      exact (mem_support.mp x.prop) (hg x.val (h.trans e))⟩
    have inj : Function.Injective toSmall :=
      fun _ _ q => Subtype.ext (Fin.ext (congrArg (fun v : Fin 2 => v.val) q))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective toSmall inj
  by_contra bad
  have sw := card_support_eq_two.mp (le_antisymm size (one_lt_card_support_of_ne_one bad))
  have h₁ := mem_alternatingGroup.mp g.prop
  have h₂ := sw.sign_eq
  rw [h₁] at h₂
  exact (by decide : (1:ℤˣ) ≠ -1) h₂

theorem complete : segment n n = ⊤ := by
  apply top_unique
  intro g _ x h
  exact (x.isLt.not_ge h).elim

theorem stays {i : ℕ} {g : Alt n} (hg : g ∈ segment n i) {x : Fin n}
    (h : x.val < i) : (g.val x).val < i := by
  by_contra! bad
  have e := g.val.injective (hg _ bad)
  rw [e] at bad
  exact h.not_ge bad

theorem pick {i : Fin n} (hi : 2 ≤ i.val) (j : Fin (i.val+1)) :
    ∃ g : Alt n, g ∈ segment n (i.val+1) ∧ (g.val i).val = j.val ∧
      (g = 1 ∨ g.val.IsThreeCycle) ∧ (j.val = i.val → g = 1) := by
  by_cases e : j.val = i.val
  · exact ⟨1,(segment n _).one_mem,e.symm,Or.inl rfl,fun _ => rfl⟩
  let y : Fin n := ⟨j.val,by omega⟩
  let k : Fin n := ⟨if j.val = 0 then 1 else 0,by split <;> omega⟩
  have yv : y.val = j.val := rfl
  have kv : k.val < i.val ∧ k.val ≠ y.val := by
    change ((if j.val = 0 then 1 else 0) < i.val) ∧ (if j.val = 0 then 1 else 0) ≠ j.val
    split <;> omega
  have ik : i ≠ k := by omega
  have iy : i ≠ y := by omega
  have ky : k ≠ y := by omega
  have cyc := isThreeCycle_swap_mul_swap_same ik iy ky
  let g : Alt n := ⟨swap i k * swap i y,cyc.mem_alternatingGroup⟩
  refine ⟨g,?_,?_,Or.inr cyc,fun h => (e h).elim⟩
  · intro x hx
    change (swap i k) ((swap i y) x) = x
    rw [swap_apply_of_ne_of_ne (by omega : x ≠ i) (by omega : x ≠ y)]
    exact swap_apply_of_ne_of_ne (by omega) (by omega)
  · change ((swap i k) ((swap i y) i)).val = j.val
    rw [swap_apply_left,swap_apply_of_ne_of_ne iy.symm ky.symm]

end Ten.Coupon
end

/-!
## The coset bijection and the component law

Averaging the section over conjugation keeps all the moves short.
Its independent quotient is positive. It commutes with the previous
components because they are supported on smaller segments.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

open Equiv Equiv.Perm

variable {n : ℕ} (i : Fin n) (t : Fin (i.val+1) → Alt n)
    (near : ∀ j, t j ∈ segment n (i.val+1))
    (atLetter : ∀ j, ((t j).val i).val = j.val)

include near atLetter in
theorem cosetPair :
    ∃ e : (Fin (i.val+1) × segment n i.val) ≃ segment n (i.val+1),
      ∀ j h, (e (j,h)).val = t j * h.val := by
  let f := fun x : Fin (i.val+1) × segment n i.val =>
    (⟨t x.1 * x.2.val, (segment n _).mul_mem (near _) (inc (Nat.le_succ _) x.2.prop)⟩ :
      segment n (i.val+1))
  have e (x : Fin (i.val+1) × segment n i.val) :
      ((f x).val.val i).val = x.1.val := by
    change (((t x.1).val (x.2.val.val i))).val = _
    rw [x.2.prop i le_rfl]
    exact atLetter _
  have inject : Function.Injective f := by
    rintro ⟨j,h⟩ ⟨k,g⟩ eq
    have a : j = k := Fin.ext (by
      simpa only [e] using congrArg
        (fun u : segment n (i.val+1) => (u.val.val i).val) eq)
    subst k
    have b : t j * h.val = t j * g.val := congrArg Subtype.val eq
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel b))
  have onto : Function.Surjective f := by
    intro g
    let j : Fin (i.val+1) := ⟨(g.val.val i).val,stays g.prop (Nat.lt_succ_self _)⟩
    let h := (t j)⁻¹ * g.val
    have hm : h ∈ segment n (i.val+1) := (segment n _).mul_mem
      ((segment n _).inv_mem (near j)) g.prop
    have h0 : h ∈ segment n i.val := by
      intro x hx
      rcases hx.eq_or_lt with eq|lt
      · have eq' := Fin.ext eq
        subst x
        change ((t j).val)⁻¹ (g.val.val i) = i
        have a : (t j).val i = g.val.val i := Fin.ext (atLetter j)
        rw [← a,Perm.inv_def,Equiv.symm_apply_apply]
      · exact hm x lt
    exact ⟨(j,⟨h,h0⟩),Subtype.ext (mul_inv_cancel_left _ _)⟩
  exact ⟨Equiv.ofBijective f ⟨inject,onto⟩,fun _ _ => rfl⟩

structure Component (i : Fin n) (p : Law (Alt n)) : Prop where
  moves : ∀ g, p.w g ≠ 0 → g = 1 ∨ g.val.IsThreeCycle
  small : Supported p (segment n (i.val+1))
  invariant : Invariant p (segment n i.val)
  stays : 1/(n:ℝ) ≤ p.w 1
  fill : p.gram.prod (uniform (segment n i.val)) = uniform (segment n (i.val+1))

theorem component : ∃ p, Component i p := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_cases hi : 2 ≤ i.val
  · choose t near image moves fixed using pick hi
    let H := segment n i.val
    let K := segment n (i.val+1)
    have sub : H ≤ K := inc (Nat.le_succ _)
    let p := symmSample H t
    have support : Supported p K := by
      intro g hg
      obtain ⟨a,j,eq⟩ := sampleSupport hg
      rw [eq]
      exact K.mul_mem (K.mul_mem (sub a.prop) (near j)) (K.inv_mem (sub a.prop))
    obtain ⟨e,he⟩ := cosetPair i t near image
    refine ⟨p,?_,support,sampleInvariant _ _,?_,
      gramSpread _ _ support (symmSpread H K sub e he)⟩
    · intro g hg
      obtain ⟨a,j,eq⟩ := sampleSupport hg
      rw [eq]
      rcases moves j with h|h
      · left;simp [h]
      · right
        simpa only [Subgroup.coe_mul,Subgroup.coe_inv,IsThreeCycle,cycleType_conj] using h
    · have h := sampleHold H (fixed ⟨i.val,Nat.lt_succ_self _⟩ rfl)
      rw [Fintype.card_fin] at h
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (show i.val+1 ≤ n by omega))).trans h
  · refine ⟨Law.unitLaw (Alt n),?_,?_,?_,?_,?_⟩
    · intro g hg
      left
      simpa [Law.unitLaw] using hg
    · intro g hg
      have : g = 1 := by simpa [Law.unitLaw] using hg
      rw [this];exact (segment _ _).one_mem
    · intro h _ f
      simp [Law.unitLaw]
    · simp only [Law.unitLaw]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
    · have rev : (Law.unitLaw (Alt n)).rev = Law.unitLaw (Alt n) := by
        apply meanExt
        intro f
        rw [Law.mean_rev]
        simp [Law.unitLaw]
      rw [beginning (by omega : i.val ≤ 2),beginning (by omega : i.val+1 ≤ 2),
        Law.gram,rev,unitLeft,unitLeft]

end Ten.Coupon
end

/-!
## A walk on the alternating group with a short return time

Each step is the quotient of two independent choices from a common
random component. The choices are identities or three-cycles.
The pointwise bound holds at every group element.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Coupon

variable {n : ℕ} (p : Fin n → Law (Alt n)) (hp : ∀ i, Component i (p i))

include hp in
theorem orderedProduct (j : ℕ) (h : j ≤ n) :
    ∃ L : List (Fin n), L.Nodup ∧ L.length = j ∧ (∀ i ∈ L, i.val < j) ∧
      fill (fun i => (p i).gram) L (Law.unitLaw (Alt n)) = uniform (segment n j) := by
  induction j with
  | zero =>
    refine ⟨[],by simp,rfl,by simp,?_⟩
    rw [beginning (by decide : 0 ≤ 2),unifBottom]
    rfl
  | succ j ih =>
    obtain ⟨L,nd,sz,low,e⟩ := ih (by omega)
    let x : Fin n := ⟨j,h⟩
    have fresh : x ∉ L := fun mem => lt_irrefl j (low x mem)
    refine ⟨x::L,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [sz],?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|u
      · exact Nat.lt_succ_self j
      · exact (low _ u).trans (Nat.lt_succ_self j)
    · rw [fillCons,e]
      exact (hp x).fill

include hp in
theorem pair (i j : Fin n) (h : j.val < i.val) :
    (p i).gram.prod (p j).gram = (p j).gram.prod (p i).gram := by
  have a := (hp i).invariant
  exact commute (invariantProd (invariantRev a) a)
    (fun g hg => inc (show j.val+1 ≤ i.val from h) (supportGram (hp j).small g hg))

include hp in
theorem pairComm (i j : Fin n) :
    (p i).gram.prod (p j).gram = (p j).gram.prod (p i).gram := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (pair p hp j i h).symm
  · rw [Fin.ext h]
  · exact pair p hp i j h

include hp in
theorem walk [NeZero n] (hn : 2 ≤ (n:ℝ)) {m : ℕ} (hm : 5*(n:ℝ)*log (n:ℝ) ≤ m)
    (g : Alt n) :
    (Fintype.card (Alt n):ℝ) * ((avg (fun i => (p i).gram)).power m).w g ≤ 3/2 := by
  obtain ⟨L,nd,sz,_,done⟩ := orderedProduct p hp n le_rfl
  rw [complete] at done
  have fl : flat (fill (fun i => (p i).gram) L (Law.unitLaw (Alt n))) := by
    rw [done]
    exact unifTop
  apply mixed _ (pairComm p hp) _ _ _ _ L nd _ fl
  · intro i
    rw [Fintype.card_fin]
    exact gramHold (by linarith only [hn]) (hp i).stays
  · simpa only [Fintype.card_fin] using hn
  · simpa only [Fintype.card_fin] using hm
  · simpa only [Fintype.card_fin] using sz

end Ten.Coupon
end

#print axioms Ten.Coupon.beginning
#print axioms Ten.Coupon.pick
#print axioms Ten.Coupon.component
#print axioms Ten.Coupon.orderedProduct
#print axioms Ten.Coupon.walk
