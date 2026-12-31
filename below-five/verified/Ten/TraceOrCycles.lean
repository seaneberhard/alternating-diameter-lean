import Ten.IntervalOutcomes
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.BigOperators.Field
import Ten.CouponBound
import Ten.CycleComponents
import Mathlib.Data.Fin.VecNotation

/-!
# Disagreements of a permutation and its conjugate

An overlap counts points in both supports. A crossing counts an
edge of the first permutation going from the complement of the
second support into it. Both directions of crossing are needed.
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
def overlap (g u : Perm X) := g.support.filter fun i => u i ∈ g.support

def crossing (g u : Perm X) :=
  g.support.filter fun i => u i ∈ g.support ∧ u (g⁻¹ i) ∉ g.support

def oneSide (g u : Perm X) :=
  g.support.filter fun i => u i ∉ g.support ∧ u (g i) ∈ g.support

def otherSide (g u : Perm X) :=
  univ.filter fun i => i ∉ g.support ∧ u i ∈ g.support ∧ u⁻¹ (g (u i)) ∈ g.support

theorem side (g u : Perm X) : (oneSide g u).card ≤ (crossing g u).card := by
  refine card_le_card_of_injOn g ?_ g.injective.injOn
  intro i hi
  obtain ⟨mem,neg,pos⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨Perm.apply_mem_support.mpr mem,pos,?_⟩
  simpa using neg

theorem other (g u : Perm X) : (otherSide g u).card ≤ (crossing g u⁻¹).card := by
  refine card_le_card_of_injOn (g ∘ u) ?_ (g.injective.comp u.injective).injOn
  intro i hi
  obtain ⟨_,neg,mem,pos⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨Perm.apply_mem_support.mpr mem,pos,?_⟩
  simpa using neg

omit [Fintype X] [DecidableEq X] in
def turn (g u : Perm X) := u⁻¹ * g * u

omit [Fintype X] [DecidableEq X] in
def compareAt (g u : Perm X) := (turn g u * g)⁻¹ * (g * turn g u)

theorem doesTurn : turn g u x = x ↔ u x ∉ g.support := by
  rw [turn,Perm.mul_apply,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_eq]
  simp only [Perm.mem_support,not_not]

theorem moves : x ∈ (compareAt g u).support ↔ g (turn g u x) ≠ turn g u (g x) := by
  rw [Perm.mem_support,compareAt,Perm.mul_apply,Ne,Perm.inv_def,Equiv.symm_apply_eq]
  rfl

end Ten.Shrink
end

/-!
## Two useful estimates for the support of a commutator
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
theorem places (g u : Perm X) :
    (compareAt g u).support ⊆ (overlap g u ∪ oneSide g u) ∪ otherSide g u := by
  intro i hi
  have dis := moves.mp hi
  by_cases h : i ∈ g.support
  · apply mem_union.mpr
    left
    apply mem_union.mpr
    by_cases p : u i ∈ g.support
    · exact .inl (mem_filter.mpr ⟨h,p⟩)
    refine .inr (mem_filter.mpr ⟨h,p,?_⟩)
    by_contra off
    rw [doesTurn.mpr p,doesTurn.mpr off] at dis
    exact dis rfl
  have e : g i = i := by simpa only [Perm.mem_support,not_not] using h
  refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h,?_,?_⟩))
  · by_contra off
    rw [doesTurn.mpr off,e,doesTurn.mpr off] at dis
    exact dis rfl
  rw [e] at dis
  exact Perm.mem_support.mpr dis

theorem compareSize (g u : Perm X) :
    (compareAt g u).support.card ≤
    (overlap g u).card + (crossing g u).card + (crossing g u⁻¹).card := by
  have a := (card_le_card (places g u)).trans (card_union_le _ _)
  exact a.trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left (side g u) _)) (other g u))

theorem notOne (off : u x ∉ g.support) (on : u (g x) ∈ g.support) :
    compareAt g u ≠ 1 := by
  have h : x ∈ (compareAt g u).support := by
    apply moves.mpr
    rw [doesTurn.mpr off]
    exact fun e => doesTurn.mp e.symm on
  exact fun e => Perm.mem_support.mp h (by rw [e]; rfl)

theorem crossSize (g u : Perm X) :
    (crossing g u).card ≤ (overlap g u).card := by
  refine card_le_card fun i hi => mem_filter.mpr ?_
  exact ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩

theorem reverseOverlap (g u : Perm X) : (overlap g u⁻¹).card ≤ (overlap g u).card := by
  refine card_le_card_of_injOn (u⁻¹ : Perm X) ?_ (u⁻¹).injective.injOn
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨b,by simpa using a⟩

theorem tripleSize (g u : Perm X) :
    (compareAt g u).support.card ≤ 3*(overlap g u).card := by
  have a := compareSize g u
  have b := crossSize g u
  have c := (crossSize g u⁻¹).trans (reverseOverlap g u)
  omega

end Ten.Shrink
end

#print axioms Ten.Shrink.side
#print axioms Ten.Shrink.other
#print axioms Ten.Shrink.doesTurn
#print axioms Ten.Shrink.moves
#print axioms Ten.Shrink.places
#print axioms Ten.Shrink.compareSize
#print axioms Ten.Shrink.notOne
#print axioms Ten.Shrink.crossSize
#print axioms Ten.Shrink.reverseOverlap
#print axioms Ten.Shrink.tripleSize

/-!
# Restriction of a finite distribution to a positive event
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
section
variable {I : Type*} [Fintype I] (p : Law I) (A : I → Prop) (h : 0 < prob p A)

def given (h : 0 < prob p A) : Law I where
  w i := p.w i * chance (A i) / prob p A
  nn i := div_nonneg (mul_nonneg (p.nn i) (chancePos _)) h.le
  total := by
    rw [← sum_div]
    exact div_self h.ne'

theorem joint (B : I → Prop) :
    prob (given p A h) B = prob p (fun i => A i ∧ B i) / prob p A := by
  unfold prob mean
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [given,div_mul_eq_mul_div,mul_assoc]
  by_cases ha : A i <;> simp [chance,ha,prob,mean]

theorem givenIn {i : I} (e : (given p A h).w i ≠ 0) : p.w i ≠ 0 ∧ A i := by
  by_contra bad
  by_cases ha : A i
  · have z : p.w i = 0 := by by_contra nz; exact bad ⟨nz,ha⟩
    simp [given,z] at e
  simp [given,chance,ha] at e

theorem takeBelow (f : I → ℝ) {r : ℝ} (bound : mean p f ≤ r) :
    ∃ i, p.w i ≠ 0 ∧ f i ≤ r := by
  by_contra! large
  obtain ⟨i,hi⟩ : ∃ i, p.w i ≠ 0 := by
    by_contra! no
    have htotal := p.total
    simp [no] at htotal
  have e : ∑ i, p.w i * r < ∑ i, p.w i * f i := by
    refine sum_lt_sum (fun i _ => ?_) ⟨i,mem_univ i,
      mul_lt_mul_of_pos_left (large i hi) (lt_of_le_of_ne (p.nn i) (Ne.symm hi))⟩
    by_cases h : p.w i = 0
    · rw [h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (large i h).le (p.nn i)
  rw [← sum_mul,p.total,one_mul] at e
  exact (not_lt_of_ge bound) e
end

end Ten.Shrink
end

/-!
## Conditioning on the images of two distinct letters

Only the displayed pair lower bound and upper bounds on triples
and quadruples are used to shrink a support.
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
def pins (a b c d : X) (u : L) := u.val a = c ∧ u.val b = d

structure Four (p : Law L) : Prop where
  lower : ∀ a b c d : X, a ≠ b → c ≠ d →
    0.999/(Fintype.card X:ℝ)^2 ≤ prob p (pins a b c d)
  one : ∀ a b c d i z : X, a ≠ b → i ≠ a → i ≠ b →
    prob p (fun u => pins a b c d u ∧ u.val i = z) ≤ 1.001/(Fintype.card X:ℝ)^3
  two : ∀ a b c d i j z w : X, a ≠ b → i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j →
    prob p (fun u => pins a b c d u ∧ u.val i = z ∧ u.val j = w) ≤ 1.001/(Fintype.card X:ℝ)^4

structure Free (q : Law L) (a b : X) : Prop where
  one : ∀ i z : X, i ≠ a → i ≠ b →
    prob q (fun u => u.val i = z) ≤ 1.01/(Fintype.card X:ℝ)
  two : ∀ i j z w : X, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j →
    prob q (fun u => u.val i = z ∧ u.val j = w) ≤ 1.01/(Fintype.card X:ℝ)^2

theorem positive (h : Four p) (ab : a ≠ b) (cd : c ≠ d) : 0 < prob p (pins a b c d) := by
  have : Nonempty X := ⟨a⟩
  exact lt_of_lt_of_le (by positivity) (h.lower _ _ _ _ ab cd)

theorem conditioned (h : Four p) (ab : a ≠ b) (cd : c ≠ d) :
    Free (given p (pins a b c d) (positive h ab cd)) a b := by
  have : Nonempty X := ⟨a⟩
  have low := h.lower _ _ _ _ ab cd
  constructor
  · intro i z ia ib
    rw [joint]
    refine (div_le_div₀ (by positivity) (h.one _ _ _ _ i z ab ia ib) (by positivity) low).trans ?_
    field_simp
    norm_num
  intro i j z w ia ib ja jb ij
  rw [joint]
  refine (div_le_div₀ (by positivity) (h.two _ _ _ _ i j z w ab ia ib ja jb ij)
    (by positivity) low).trans ?_
  field_simp
  norm_num

end Ten.Shrink
end

/-!
## Reversing a conditioning event
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
omit [Fintype X] [DecidableEq X] in
theorem back (u : L) : pins a b c d u⁻¹ ↔ pins c d a b u := by
  simp only [pins,Subgroup.coe_inv,Perm.inv_def,Equiv.symm_apply_eq]
  exact and_congr eq_comm eq_comm

theorem revProb (p : Law L) (A : L → Prop) :
    prob p.rev A = prob p (fun g => A g⁻¹) :=
  Law.mean_rev _ _

theorem backProb (sym : p.rev = p) :
    prob p (pins a b c d) = prob p (pins c d a b) := by
  calc
    _ = prob p.rev (pins a b c d) := by rw [sym]
    _ = _ := by simp only [revProb,back]

theorem chooseLaw (h : Four p) (sym : p.rev = p) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ q : Law L, Free q a b ∧ Free q.rev c d ∧
      ∀ u, q.w u ≠ 0 → p.w u ≠ 0 ∧ pins a b c d u := by
  let q := given p _ (positive h ab cd)
  have eq : q.rev = given p _ (positive h cd ab) := by
    apply Coupon.meanExt
    intro f
    refine sum_congr rfl fun u _ => ?_
    have hw : p.w u⁻¹ = p.w u := congrArg (fun σ : Law L => σ.w u) sym
    simp only [q,given,Law.rev,hw,back,backProb (a:=a) (b:=b) (c:=c) (d:=d) sym]
  refine ⟨q,conditioned h ab cd,?_,fun u hu => givenIn _ _ _ hu⟩
  rw [eq]
  exact conditioned h cd ab

end Ten.Shrink
end

/-!
## Marking one edge that the conjugate cannot preserve
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
theorem edge {g : Perm X} (ne : g ≠ 1) (few : g.support.card < Fintype.card X)
    (h : Four p) (sym : p.rev = p) :
    ∃ (a b c d : X) (q : Law L), Free q a b ∧ Free q.rev c d ∧
      ∀ u, q.w u ≠ 0 → p.w u ≠ 0 ∧ u.val a ∉ g.support ∧ compareAt g u.val ≠ 1 := by
  have pos := Perm.two_le_card_support_of_ne_one ne
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < g.support.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by rw [card_compl]; omega : 0 < g.supportᶜ.card)
  have ab : x ≠ g x := (Perm.mem_support.mp hx).symm
  have cd : y ≠ x := fun e => mem_compl.mp hy (e.symm ▸ hx)
  obtain ⟨q,a,b,l⟩ := chooseLaw h sym ab cd
  refine ⟨_,_,_,_,q,a,b,?_⟩
  intro u hu
  obtain ⟨nz,px,py⟩ := l _ hu
  have off : u.val x ∉ g.support := by rw [px]; exact mem_compl.mp hy
  have on : u.val (g x) ∈ g.support := by rwa [py]
  exact ⟨nz,off,notOne off on⟩

end Ten.Shrink
end

#print axioms Ten.Shrink.given
#print axioms Ten.Shrink.joint
#print axioms Ten.Shrink.givenIn
#print axioms Ten.Shrink.takeBelow
#print axioms Ten.Shrink.positive
#print axioms Ten.Shrink.conditioned
#print axioms Ten.Shrink.back
#print axioms Ten.Shrink.revProb
#print axioms Ten.Shrink.backProb
#print axioms Ten.Shrink.chooseLaw
#print axioms Ten.Shrink.edge

/-!
# A count with a bounded number of exceptional points
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
omit [Fintype X] in
theorem countOutside {I : Type*} [Fintype I] (p : Law I)
    (S B : Finset X) (A : X → I → Prop) {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ i ∈ S, i ∉ B → prob p (A i) ≤ r) :
    mean p (fun u => ((S.filter fun i => A i u).card:ℝ)) ≤ B.card + S.card*r := by
  rw [meanCount]
  calc
    _ ≤ ∑ i ∈ S, ((if i ∈ B then (1:ℝ) else 0)+r) := by
      refine sum_le_sum fun i hi => ?_
      by_cases e : i ∈ B
      · rw [ite_eq_left e]
        refine le_trans (meanUpper p ?_) (le_add_of_nonneg_right hr)
        intro u
        unfold chance
        split <;> norm_num
      rw [ite_eq_right e,zero_add]
      exact bound i hi e
    _ ≤ _ := by
      rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul]
      exact add_le_add_left (Nat.cast_le.mpr (card_le_card (fun i hi => (mem_filter.mp hi).2))) _

theorem impossible {I : Type*} [Fintype I] (p : Law I) {A : I → Prop}
    (h : ∀ i, p.w i ≠ 0 → ¬ A i) : prob p A = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases e : p.w i = 0
  · simp [e]
  simp [chance,h i e]

end Ten.Shrink
end

/-!
## A pointwise version of the counting rule
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
omit [Fintype X] in
theorem byPoints {I : Type*} [Fintype I] (p : Law I) (T : I → Finset X)
    (S B : Finset X) (A : X → I → Prop)
    (ht : ∀ u i, i ∈ T u ↔ i ∈ S ∧ A i u)
    {r : ℝ} (hr : 0 ≤ r) (bound : ∀ i ∈ S, i ∉ B → prob p (A i) ≤ r) :
    mean p (fun u => ((T u).card:ℝ)) ≤ B.card + S.card*r := by
  have eq : T = fun u => S.filter fun i => A i u := by
    funext u
    ext i
    rw [mem_filter]
    exact ht u i
  rw [eq]
  exact countOutside p S B A hr bound

end Ten.Shrink
end

/-!
## Expected size of the overlap after breaking a prescribed edge
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
theorem overlapPrice (g : Perm X) (h : Free q a b)
    (off : ∀ u, q.w u ≠ 0 → u.val a ∉ g.support) :
    mean q (fun u => ((overlap g u.val).card:ℝ)) ≤
      1 + 1.01*(g.support.card:ℝ)^2/Fintype.card X := by
  have bd : 0 ≤ (g.support.card:ℝ)*(1.01/Fintype.card X) := by positivity
  refine (byPoints q (fun u => overlap g u.val) g.support {b} (fun i u => u.val i ∈ g.support) (fun _ _ => mem_filter) bd ?_).trans_eq ?_
  · intro i _ no
    by_cases ia : i = a
    · subst i
      rwa [impossible q off]
    have ib : i ≠ b := by simpa using no
    exact probCount q (B:=fun z u => u.val i = z) g.support
      (fun u e => ⟨_,e,rfl⟩) (fun z _ => h.one i z ia ib)
  simp only [card_singleton,Nat.cast_one]
  ring

end Ten.Shrink
end

/-!
## Expected number of crossings in one direction

Away from four specified letters it suffices to count two images,
one in the support and the other outside.
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
theorem crossPrice (g : Perm X) (h : Free q a b) :
    mean q (fun u => ((crossing g u.val).card:ℝ)) ≤
    4 + 1.01*(g.support.card:ℝ)^2*((Fintype.card X:ℝ)-g.support.card)/(Fintype.card X:ℝ)^2 := by
  let S := g.support
  let B := ({a,b,g a,g b} : Finset X)
  let T := S ×ˢ Sᶜ
  have bd : 0 ≤ (T.card:ℝ)*(1.01/(Fintype.card X:ℝ)^2) := by positivity
  refine (byPoints q (fun u => crossing g u.val) S B (fun i u => u.val i ∈ S ∧ u.val (g⁻¹ i) ∉ S)
    (fun _ _ => mem_filter) bd ?_).trans ?_
  · intro i hi no
    simp only [B,mem_insert,mem_singleton,not_or] at no
    have e : g⁻¹ i ≠ a := by rw [Ne,Perm.inv_def,Equiv.symm_apply_eq];exact no.2.2.1
    have f : g⁻¹ i ≠ b := by rw [Ne,Perm.inv_def,Equiv.symm_apply_eq];exact no.2.2.2
    have r : g⁻¹ i ≠ i := by
      rw [Ne,Perm.inv_def,Equiv.symm_apply_eq]
      exact (Perm.mem_support.mp hi).symm
    refine probCount q (B:=fun (z : X × X) u => u.val i = z.1 ∧ u.val (g⁻¹ i) = z.2) T ?_ ?_
    · intro u hu
      exact ⟨(_, _),mem_product.mpr ⟨hu.1,mem_compl.mpr hu.2⟩,rfl,rfl⟩
    exact fun z _ => h.two i _ _ _ no.1 no.2.1 e f r.symm
  have sm : B.card ≤ 4 := by
    have a₁ := card_insert_le a ({b,g a,g b} : Finset X)
    have a₂ := card_insert_le b ({g a,g b} : Finset X)
    have a₃ := card_insert_le (g a) ({g b} : Finset X)
    unfold B
    rw [card_singleton] at a₃
    omega
  rw [show T = S ×ˢ Sᶜ by rfl,card_product,card_compl,Nat.cast_mul,
    Nat.cast_sub (card_le_univ S)]
  refine add_le_add (by exact_mod_cast sm) (le_of_eq ?_)
  unfold S
  ring

end Ten.Shrink
end

/-!
## A fixed proportional gain up to 45 percent support
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {m N C : ℝ}
def linear (m N : ℝ) :=
  1+1.01*m^2/N + (4+1.01*m^2*(N-m)/N^2) + (4+1.01*m^2*(N-m)/N^2)

def square (m N : ℝ) := 3 * (1+1.01*m^2/N)

theorem linearPrice (hn : 0 < N) (lo : 600 ≤ m) (hi : m ≤ 0.45*N) :
    linear m N ≤ 0.97*m := by
  have g := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 2.1*N-2*m by linarith)
  have h := mul_nonneg (show 0 ≤ m by linarith) g
  unfold linear
  field_simp
  linarith only [h,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg N),
    sq_nonneg N]

theorem tinyPrice (hn : 0 < N) (lo : 0 ≤ m) (hi : m ≤ 10*C)
    (big : 1000*C^2 ≤ N) : square m N < 4 := by
  have a := pow_le_pow_left₀ lo hi 2
  unfold square
  field_simp
  linarith only [a,big,hn]

theorem squarePrice (hn : 0 < N) (hc : 0 < C) (lo : 10*C ≤ m) (hi : 100*C*m ≤ N) :
    C * square m N ≤ m := by
  have a := mul_le_mul_of_nonneg_right hi (show 0 ≤ m by linarith)
  unfold square
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_right lo hn.le,mul_pos hc hn]

end Ten.Shrink
end

/-!
## Two bounds on a short nontrivial commutator

The two bounds may be realised by different conjugates.
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
theorem selectLinear (g : Perm X) (ne : g ≠ 1) (few : g.support.card < Fintype.card X)
    (h : Four p) (sym : p.rev = p) :
    ∃ u : L, p.w u ≠ 0 ∧ compareAt g u.val ≠ 1 ∧
      ((compareAt g u.val).support.card:ℝ) ≤ linear g.support.card (Fintype.card X) := by
  obtain ⟨a,b,c,d,q,h₁,h₂,ok⟩ := edge ne few h sym
  have e := overlapPrice g h₁ (fun u hu => (ok u hu).2.1)
  have z := crossPrice g h₂
  rw [mean,Law.mean_rev] at z
  have tot := add_le_add (add_le_add e (crossPrice g h₁)) z
  change mean q _ + mean q _ + mean q (fun u => ((crossing g (u⁻¹).val).card:ℝ)) ≤ _ at tot
  rw [← meanAdd,← meanAdd] at tot
  obtain ⟨u,hu,bound⟩ := takeBelow q _ tot
  refine ⟨u,(ok u hu).1,(ok u hu).2.2,le_trans ?_ bound⟩
  rw [Subgroup.coe_inv]
  exact_mod_cast compareSize g u.val

theorem selectSquare (g : Perm X) (ne : g ≠ 1) (few : g.support.card < Fintype.card X)
    (h : Four p) (sym : p.rev = p) :
    ∃ u : L, p.w u ≠ 0 ∧ compareAt g u.val ≠ 1 ∧
      ((compareAt g u.val).support.card:ℝ) ≤ square g.support.card (Fintype.card X) := by
  obtain ⟨a,b,c,d,q,h₁,_,ok⟩ := edge ne few h sym
  have e := overlapPrice g h₁ (fun u hu => (ok u hu).2.1)
  obtain ⟨u,hu,bound⟩ := takeBelow q _ e
  refine ⟨u,(ok u hu).1,(ok u hu).2.2,le_trans ?_
    (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 3))⟩
  exact_mod_cast tripleSize g u.val

end Ten.Shrink
end

#print axioms Ten.Shrink.countOutside
#print axioms Ten.Shrink.impossible
#print axioms Ten.Shrink.byPoints
#print axioms Ten.Shrink.overlapPrice
#print axioms Ten.Shrink.crossPrice
#print axioms Ten.Shrink.linearPrice
#print axioms Ten.Shrink.tinyPrice
#print axioms Ten.Shrink.squarePrice
#print axioms Ten.Shrink.selectLinear
#print axioms Ten.Shrink.selectSquare

/-!
# One step in a subgroup, measured by any symmetric subadditive cost
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
variable {D : Law.Gauge L} {R W C : ℝ} {f : L}
omit [Fintype X] [DecidableEq X] in
def nextMove (f v : L) : L :=
  (v⁻¹ * f * v * f)⁻¹ * (f * (v⁻¹ * f * v))

omit [Fintype X] [DecidableEq X] in
theorem nextEq (f v : L) : (nextMove f v).val = compareAt f.val v.val := rfl

omit [Fintype X] [DecidableEq X] in
theorem nextCost {v : L} (hf : D.dist f ≤ R) (hu : D.dist v ≤ R) :
    D.dist (nextMove f v) ≤ 8*R := by
  let z := v⁻¹ * f * v
  have s : D.dist z ≤ 3*R := by
    apply (D.triangle _ _).trans
    have j := D.triangle v⁻¹ f
    rw [D.rev] at j
    linarith
  change D.dist ((z*f)⁻¹ * (f*z)) ≤ _
  apply (D.triangle _ _).trans
  rw [D.rev]
  linarith only [s,hf,D.triangle z f,D.triangle f z]

theorem shortStep {r : ℝ} (hf : D.dist f ≤ R) (inside : p.inside D R)
    (pick : ∃ u : L, p.w u ≠ 0 ∧ compareAt f.val u.val ≠ 1 ∧
      ((compareAt f.val u.val).support.card:ℝ) ≤ r) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*R ∧ (y.val.support.card:ℝ) ≤ r := by
  obtain ⟨u,nz,ne,b⟩ := pick
  refine ⟨nextMove f u,fun e => ne ?_,nextCost hf (inside u nz),b⟩
  rw [← nextEq,e,Subgroup.coe_one]

end Ten.Shrink
end

/-!
## Shrinking costs at most a factor of eight

The first statement works up to 45 percent support. The second
permits any fixed shrinkage factor from a sufficiently small
constant fraction of all letters.
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
variable {D : Law.Gauge L} {R W C : ℝ} {f : L}
theorem coarseStep (h : Four p) (sym : p.rev = p) (inside : p.inside D R)
    (hn : 4000000 ≤ (Fintype.card X:ℝ)) (hf : D.dist f ≤ R) (ne : f ≠ 1)
    (small : (f.val.support.card:ℝ) ≤ 0.45*Fintype.card X) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*R ∧
      (y.val.support.card ≤ 3 ∨ (y.val.support.card:ℝ) ≤ 0.97*f.val.support.card) := by
  have pos : 0 < (Fintype.card X:ℝ) := by linarith
  have few : f.val.support.card < Fintype.card X := Nat.cast_lt.mp
    (show (f.val.support.card:ℝ) < _ by linarith)
  have ne' : f.val ≠ 1 := fun e => ne (Subtype.ext e)
  rcases le_total 600 (f.val.support.card:ℝ) with large|tiny
  · obtain ⟨y,off,dist,price⟩ := shortStep hf inside (selectLinear f.val ne' few h sym)
    exact ⟨y,off,dist,.inr (price.trans (linearPrice pos large small))⟩
  obtain ⟨y,off,dist,price⟩ := shortStep hf inside (selectSquare f.val ne' few h sym)
  have less := price.trans_lt (tinyPrice (C:=60) pos (Nat.cast_nonneg _) (by linarith)
    (by linarith))
  exact ⟨y,off,dist,.inl (Nat.le_of_lt_succ (by exact_mod_cast less))⟩

theorem fineStep (h : Four p) (sym : p.rev = p) (inside : p.inside D R) (hc : 1 ≤ C)
    (hn : 1000*C^2 ≤ (Fintype.card X:ℝ)) (hf : D.dist f ≤ R) (ne : f ≠ 1)
    (small : 100*C*f.val.support.card ≤ (Fintype.card X:ℝ)) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*R ∧
      (y.val.support.card ≤ 3 ∨ C*y.val.support.card ≤ (f.val.support.card:ℝ)) := by
  have cp := zero_lt_one.trans_le hc
  have pos : 0 < (Fintype.card X:ℝ) := lt_of_lt_of_le (by positivity) hn
  have few : f.val.support.card < Fintype.card X := by
    have a := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) f.val.support.card)
    exact Nat.cast_lt.mp (show (f.val.support.card:ℝ) < _ by linarith)
  have ne' : f.val ≠ 1 := fun e => ne (Subtype.ext e)
  obtain ⟨y,off,dist,price⟩ := shortStep hf inside (selectSquare f.val ne' few h sym)
  refine ⟨y,off,dist,?_⟩
  rcases le_total (f.val.support.card:ℝ) (10*C) with tiny|large
  · have less := price.trans_lt (tinyPrice pos (Nat.cast_nonneg _) tiny hn)
    exact .inl (Nat.le_of_lt_succ (by exact_mod_cast less))
  exact .inr ((mul_le_mul_of_nonneg_left price cp.le).trans (squarePrice pos cp large small))

end Ten.Shrink
end

/-!
## Repeating a fixed proportional reduction

A step may instead reach support at most three at any point.
In that case there is no need to take any further commutators.
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
variable {D : Law.Gauge L} {R W C : ℝ} {f : L}
def Rule (D : Law.Gauge L) (M C R : ℝ) : Prop :=
  ∀ (v : L) (W : ℝ), D.dist v ≤ W → v ≠ 1 → R ≤ W → (v.val.support.card:ℝ) ≤ M →
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*W ∧
      (y.val.support.card ≤ 3 ∨ C*y.val.support.card ≤ (v.val.support.card:ℝ))

theorem repeatRule {M : ℝ} (hc : 1 ≤ C) (hr : 0 ≤ R) (rule : Rule D M C R)
    (hf : D.dist f ≤ R) (ne : f ≠ 1) (cap : (f.val.support.card:ℝ) ≤ M) (k : ℕ) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8^k*R ∧
      (y.val.support.card ≤ 3 ∨ C^k*y.val.support.card ≤ (f.val.support.card:ℝ)) := by
  induction k with
  | zero => exact ⟨f,ne,by simpa, .inr (by simp)⟩
  | succ k ih =>
    obtain ⟨v,off,bound,sz⟩ := ih
    have grow : R ≤ 8^k*R := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc]
    rcases sz with small|rat
    · exact ⟨v,off,bound.trans (le_mul_of_one_le_left (hr.trans grow) (by norm_num)),.inl small⟩
    have less := (le_mul_of_one_le_left (Nat.cast_nonneg v.val.support.card)
      (one_le_pow₀ hc)).trans (rat.trans cap)
    obtain ⟨y,ny,paid,shrink⟩ := rule v _ bound off grow less
    refine ⟨y,ny,paid,shrink.imp_right fun step => ?_⟩
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left step (zero_le_one.trans (one_le_pow₀ hc))).trans rat

theorem later {r : ℝ} (inside : p.inside D R) (up : R ≤ r) : p.inside D r :=
  fun u hu => (inside u hu).trans up

end Ten.Shrink
end

/-!
## Coarse and fine rules for repetition
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
variable {D : Law.Gauge L} {R W C : ℝ} {f : L}
theorem firstRule (h : Four p) (sym : p.rev = p) (inside : p.inside D R)
    (hn : 4000000 ≤ (Fintype.card X:ℝ)) :
    Rule D (0.45*Fintype.card X) (100/97) R := by
  intro f W near ne u hi
  obtain ⟨y,off,pay,cut⟩ := coarseStep h sym (later inside u) hn near ne hi
  exact ⟨y,off,pay,cut.imp_right fun step => by linarith only [step]⟩

theorem lastRule (h : Four p) (sym : p.rev = p) (inside : p.inside D R)
    (hc : 1 ≤ C) (hn : 1000*C^2 ≤ (Fintype.card X:ℝ)) :
    Rule D ((Fintype.card X:ℝ)/(100*C)) C R := by
  intro f W near ne u hi
  rw [le_div_iff₀' (by have := zero_lt_one.trans_le hc; positivity)] at hi
  exact fineStep h sym (later inside u) hc hn near ne hi

theorem stageOne (h : Four p) (sym : p.rev = p) (inside : p.inside D R) (hr : 0 ≤ R)
    (hn : 4000000 ≤ (Fintype.card X:ℝ))
    (hf : D.dist f ≤ R) (ne : f ≠ 1) (cap : (f.val.support.card:ℝ) ≤ 0.45*Fintype.card X)
    (hc : 1 ≤ C) {k : ℕ} (fit : 100*C ≤ (100/97:ℝ)^k) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8^k*R ∧
      (y.val.support.card ≤ 3 ∨ (y.val.support.card:ℝ) ≤ (Fintype.card X:ℝ)/(100*C)) := by
  obtain ⟨y,off,cost,size⟩ := repeatRule (by norm_num) hr (firstRule h sym inside hn) hf ne cap k
  refine ⟨y,off,cost,size.imp_right fun sm => ?_⟩
  rw [le_div_iff₀' (by have := zero_lt_one.trans_le hc; positivity)]
  exact (mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg _)).trans
    (sm.trans (Nat.cast_le.mpr (card_le_univ _)))

end Ten.Shrink
end

/-!
## Reaching support three at a cost of any prescribed small power
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
variable {D : Law.Gauge L} {R W C : ℝ} {f : L}
theorem stageTwo {ε : ℝ} (he : 0 < ε) (h : Four p) (sym : p.rev = p)
    (inside : p.inside D R) (hr : 0 ≤ R) (hc : 1 < C) (wide : 8 ≤ C^ε)
    (hn : 1000*C^2 ≤ (Fintype.card X:ℝ)) (hf : D.dist f ≤ R) (ne : f ≠ 1)
    (cap : (f.val.support.card:ℝ) ≤ (Fintype.card X:ℝ)/(100*C)) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*(Fintype.card X:ℝ)^ε*R ∧ y.val.support.card ≤ 3 := by
  have cp := zero_lt_one.trans hc
  have hi : 1 ≤ (Fintype.card X:ℝ) := by nlinarith
  obtain ⟨k,lo,lt⟩ := exists_nat_pow_near hi hc
  obtain ⟨y,ny,cost,size⟩ := repeatRule hc.le hr (lastRule h sym inside hc.le hn)
    hf ne cap (k+1)
  have rate : (8:ℝ)^k ≤ (Fintype.card X:ℝ)^ε := by
    refine (pow_le_pow_left₀ (by norm_num) wide k).trans ?_
    rw [← rpow_mul_natCast cp.le,mul_comm,rpow_natCast_mul cp.le]
    exact rpow_le_rpow (by positivity) lo he.le
  refine ⟨y,ny,cost.trans (mul_le_mul_of_nonneg_right ?_ hr),size.resolve_right ?_⟩
  · rw [pow_succ']
    exact mul_le_mul_of_nonneg_left rate (by norm_num)
  intro bound
  have n1 : y.val ≠ 1 := fun e => ny (Subtype.ext e)
  have pos : 1 ≤ (y.val.support.card:ℝ) := by
    exact_mod_cast (show 1 ≤ y.val.support.card from le_trans (by decide)
      (Perm.two_le_card_support_of_ne_one n1))
  exact lt.not_ge ((le_mul_of_one_le_right (by positivity) pos).trans
    (bound.trans (Nat.cast_le.mpr (card_le_univ _))))

end Ten.Shrink
end

#print axioms Ten.Shrink.nextEq
#print axioms Ten.Shrink.nextCost
#print axioms Ten.Shrink.shortStep
#print axioms Ten.Shrink.coarseStep
#print axioms Ten.Shrink.fineStep
#print axioms Ten.Shrink.repeatRule
#print axioms Ten.Shrink.later
#print axioms Ten.Shrink.firstRule
#print axioms Ten.Shrink.lastRule
#print axioms Ten.Shrink.stageOne
#print axioms Ten.Shrink.stageTwo

/-!
# Transporting a single three-cycle
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
variable {D : Law.Gauge L} {R W C : ℝ} {f : L}
def Triples (D : Law.Gauge L) (R : ℝ) :=
  ∀ a b c d e f : X, [a,b,c].Nodup → [d,e,f].Nodup →
    ∃ u : L, D.dist u ≤ R ∧ u.val a = d ∧ u.val b = e ∧ u.val c = f

theorem shape (g : Perm X) (h : g.IsThreeCycle) :
    ∃ a b c : X, [a,b,c].Nodup ∧ g = swap a b * swap b c := by
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [h.card_support];decide : 0 < g.support.card)
  exact ⟨x,_,_,h.nodup_iff_mem_support.mpr hx,h.eq_swap_mul_swap_iff_mem_support.mpr hx⟩

theorem carry {v : L} (tr : Triples D R) (hf : f.val.IsThreeCycle)
    (hv : v.val.IsThreeCycle) : D.dist v ≤ D.dist f + 2*R := by
  obtain ⟨a,b,c,dist,form⟩ := shape _ hf
  obtain ⟨x,y,z,d',form'⟩ := shape _ hv
  obtain ⟨u,cost,h₁,h₂,h₃⟩ := tr a b c x y z dist d'
  have eq : v = u*f*u⁻¹ := by
    apply Subtype.ext
    change v.val = u.val*f.val*u.val⁻¹
    rw [form',form,← mul_assoc,mul_swap_eq_swap_mul u.val,h₁,h₂,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u.val,h₂,h₃]
    group
  rw [eq]
  apply (D.triangle _ _).trans
  rw [D.rev]
  linarith only [D.triangle u f,cost]

theorem isCycle {v : alternatingGroup X} (ne : v ≠ 1) (small : v.val.support.card ≤ 3) :
    v.val.IsThreeCycle := by
  have lo := Perm.two_le_card_support_of_ne_one (show v.val ≠ 1 from fun e => ne (Subtype.ext e))
  apply card_support_eq_three_iff.mp
  by_contra off
  have swap := Perm.card_support_eq_two.mp (by omega : v.val.support.card = 2)
  have bad := swap.sign_eq.symm.trans (Perm.mem_alternatingGroup.mp v.property)
  exact (by decide : (-1 : ℤˣ) ≠ 1) bad

end Ten.Shrink
end

/-!
## The explicit cost of transporting every three-cycle
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {n k : ℕ}
    {L : Subgroup (Perm X)} {D : Law.Gauge L} {p : Law L}
    {f : L} {R C ε : ℝ}
theorem reachThree (even : L ≤ alternatingGroup X) (he : 0 < ε) (h : Four p) (sym : p.rev = p)
    (inside : p.inside D R) (hr : 0 ≤ R) (hc : 1 < C) (wide : 8 ≤ C^ε)
    (hn : 1000*C^2 ≤ (Fintype.card X:ℝ)) (big : 4000000 ≤ (Fintype.card X:ℝ))
    (fit : 100*C ≤ (100/97:ℝ)^k) (hf : D.dist f ≤ R) (ne : f ≠ 1)
    (cap : (f.val.support.card:ℝ) ≤ 0.45*Fintype.card X) :
    ∃ y : L, y.val.IsThreeCycle ∧
      D.dist y ≤ 8*(Fintype.card X:ℝ)^ε*(8^k*R) := by
  obtain ⟨v,off,cost,small⟩ := stageOne h sym inside hr big hf ne cap hc.le fit
  have rr : R ≤ 8^k*R := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
  rcases small with done|few
  · have lo := one_le_rpow (show 1 ≤ (Fintype.card X:ℝ) by linarith only [big]) he.le
    exact ⟨v,isCycle (v:=⟨v.val,even v.property⟩) (fun e => off (Subtype.ext (congrArg (fun h : alternatingGroup X => h.val) e))) done,cost.trans (le_mul_of_one_le_left (hr.trans rr) (by linarith))⟩
  obtain ⟨y,ny,paid,sz⟩ := stageTwo he h sym (later inside rr) (hr.trans rr)
    hc wide hn cost off few
  exact ⟨y,isCycle (v:=⟨y.val,even y.property⟩) (fun e => ny (Subtype.ext (congrArg (fun h : alternatingGroup X => h.val) e))) sz,paid⟩

theorem reachEvery (even : L ≤ alternatingGroup X) (he : 0 < ε) (h : Four p) (sym : p.rev = p)
    (inside : p.inside D R) (hr : 0 ≤ R) (hc : 1 < C) (wide : 8 ≤ C^ε)
    (hn : 1000*C^2 ≤ (Fintype.card X:ℝ)) (big : 4000000 ≤ (Fintype.card X:ℝ))
    (fit : 100*C ≤ (100/97:ℝ)^k) (hf : D.dist f ≤ R) (ne : f ≠ 1)
    (cap : (f.val.support.card:ℝ) ≤ 0.45*Fintype.card X)
    (tr : Triples D R) (v : L) (hv : v.val.IsThreeCycle) :
    D.dist v ≤ 10*8^k*(Fintype.card X:ℝ)^ε*R := by
  obtain ⟨y,cy,price⟩ := reachThree even he h sym inside hr hc wide hn big fit hf ne cap
  have lo := one_le_rpow (show 1 ≤ (Fintype.card X:ℝ) by linarith only [big]) he.le
  have a := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 8^k from one_le_pow₀ (by norm_num)) lo
  linarith only [carry tr cy hv,price,mul_le_mul_of_nonneg_right a hr]

end Ten.Shrink
end

/-!
## Small support implies cheap three-cycles for any symmetric subadditive cost
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {n k : ℕ}
    {L : Subgroup (Perm X)} {D : Law.Gauge L} {p : Law L}
    {f : L} {R C ε : ℝ}
theorem supportBound {H : Subgroup (Perm (Fin n))} (g : H)
    (fixed : 55*n < 100*Involution.fixedCount (Fin n) g) :
    (g.val.support.card:ℝ) ≤ 0.45*(Fintype.card (Fin n):ℝ) := by
  have a := card_filter_add_card_filter_not (s:=univ) (fun i : Fin n => g.val i = i)
  rw [card_univ,Fintype.card_fin] at a
  have c : Involution.fixedCount (Fin n) g + g.val.support.card = n := by
    have e : g.val.support = univ.filter fun i : Fin n => ¬g.val i = i := by
      ext i
      simp only [mem_filter,mem_univ,true_and,Perm.mem_support]
    have d : Involution.fixedCount (Fin n) g =
        (univ.filter fun i : Fin n => g.val i = i).card := by
      unfold Involution.fixedCount
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and]
      rfl
    rw [e,d]
    exact a
  rw [Fintype.card_fin]
  have b : 100*g.val.support.card ≤ 45*n := by omega
  have h : 100*(g.val.support.card:ℝ) ≤ 45*n := by exact_mod_cast b
  linarith only [h]

theorem allCycles (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L}
      {p : Law L} {R : ℝ}, L ≤ alternatingGroup (Fin n) → Four p → p.rev = p →
      p.inside D R → 0 ≤ R → Triples D R → Reload.SmallAt D R →
      ∀ v : L, v.val.IsThreeCycle → D.dist v ≤ (n:ℝ)^ε*R := by
  let C := (8:ℝ)^(1/(ε/2))
  have hc : 1 < C := one_lt_rpow (by norm_num) (by positivity)
  have e : 8 ≤ C^(ε/2) := by
    unfold C
    rw [← rpow_mul (by norm_num),one_div,inv_mul_cancel₀ (half_pos he).ne',rpow_one]
  obtain ⟨j,_,fit⟩ := exists_nat_pow_near (by linarith : 1 ≤ 100*C)
    (by norm_num : (1:ℝ) < 100/97)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*C^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4000000:ℝ)),
    Reload.largePower (half_pos he) (10*8^(j+1))] with n hn big price
  intro L D p R even h sym inside hr tr sm v hv
  obtain ⟨f,ne,hf,fixed⟩ := sm
  rw [← Fintype.card_fin n] at hn big
  have a := reachEvery even (half_pos he) h sym inside hr hc e hn big fit.le hf ne
    (supportBound f fixed) tr v hv
  rw [Fintype.card_fin] at a big
  have pos : 0 < (n:ℝ) := by linarith
  refine a.trans (mul_le_mul_of_nonneg_right ?_ hr)
  refine (mul_le_mul_of_nonneg_right price (rpow_nonneg pos.le _)).trans_eq ?_
  rw [← rpow_add pos,add_halves]

end Ten.Shrink
end

#print axioms Ten.Shrink.shape
#print axioms Ten.Shrink.carry
#print axioms Ten.Shrink.isCycle
#print axioms Ten.Shrink.reachThree
#print axioms Ten.Shrink.reachEvery
#print axioms Ten.Shrink.supportBound
#print axioms Ten.Shrink.allCycles

/-!
# One initial tuple hypothesis for all the local tests

Only a fixed small relative error is needed here. The law may have
very different masses at its individual group elements.
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
def Accurate (p : Law L) (t : ℕ) :=
  ∀ k ≤ t, ∀ x y, 0.9999/(n.descFactorial k:ℝ) ≤ p.op k x y ∧
    p.op k x y ≤ 1.0001/(n.descFactorial k:ℝ)

def imageProb (p : Law L) (x y : Fin k → Fin n) :=
  prob p (fun u => ∀ i, u.val (x i) = y i)

theorem asEntry (p : Law L) {x y : Fin k → Fin n} (hx : Function.Injective x)
    (hy : Function.Injective y) : imageProb p x y = p.op k ⟨y,hy⟩ ⟨x,hx⟩ := by
  rw [imageProb,prob,mean,Law.op,Twist.matrix,Matrix.of_apply]
  refine sum_congr rfl fun g _ => ?_
  simp only [Function.Embedding.coeFn_mk,chance,eq_comm,mul_ite,mul_one,mul_zero]
  congr 1

theorem closeRatio (n k : ℕ) (big : 10000*k^2 ≤ n) (pn : 0 < n) :
    0.9999*(n:ℝ)^k ≤ (n.descFactorial k:ℝ) := by
  have h : (n:ℝ)*(n:ℝ)^k ≤ (n:ℝ)*n.descFactorial k + (k:ℝ)^2*n^k := by
    exact_mod_cast collisionBound n k
  have e : 10000*(k:ℝ)^2 ≤ n := by exact_mod_cast big
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right e (pow_nonneg (Nat.cast_nonneg n) k)]

end Ten.Start
end

/-!
## Bounds using powers in place of falling factorials
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
theorem lower (h : Accurate p t) (le : k ≤ t) (tn : t ≤ n)
    {x y : Fin k → Fin n} (hx : Function.Injective x) (hy : Function.Injective y) :
    0.999/(n:ℝ)^k ≤ imageProb p x y := by
  rw [asEntry _ hx hy]
  refine le_trans ?_ (h _ le _ _).1
  have a : 0 < (n.descFactorial k:ℝ) := Nat.cast_pos.mpr
    (Nat.descFactorial_pos.mpr (le.trans tn))
  exact div_le_div₀ (by norm_num) (by norm_num) a (by exact_mod_cast Nat.descFactorial_le_pow n k)

theorem upper (h : Accurate p t) (le : k ≤ t) (big : 10000*t^2 ≤ n) (pn : 0 < n)
    {x : Fin k → Fin n} (hx : Function.Injective x) (y : Fin k → Fin n) :
    imageProb p x y ≤ 1.001/(n:ℝ)^k := by
  by_cases hy : Function.Injective y
  · rw [asEntry p hx hy]
    refine (h _ le _ _).2.trans ?_
    have cap : 10000*k^2 ≤ n := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)).trans big
    have e := closeRatio n k cap pn
    have a : 0 < (n.descFactorial k:ℝ) := lt_of_lt_of_le (by positivity) e
    rw [div_le_div_iff₀ a (by positivity)]
    linarith only [e,pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) k]
  unfold imageProb
  rw [impossible p ?_]
  · positivity
  intro g _ matchAll
  exact hy ((funext matchAll : g.val ∘ x = y) ▸ g.val.injective.comp hx)

theorem start {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting L E) (ξ : E) (h : Accurate p t) (cost : a.rmsSq ξ p ≤ W) :
    AtTrace a ξ t (4*W) :=
  startUpper a ξ p (fun x y => (h _ le_rfl x y).2.trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))) cost

end Ten.Start
end

/-!
## The first four marginals
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
theorem injTwo {a b : Fin n} (ab : a ≠ b) : Function.Injective ![a,b] := by
  rw [← List.nodup_ofFn]
  simp [List.ofFn_succ,ab]

theorem injThree {a b c : Fin n} (h : [a,b,c].Nodup) : Function.Injective ![a,b,c] := by
  rw [← List.nodup_ofFn]
  simpa only [List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ] using h

theorem asPair (p : Law L) (a b c d : Fin n) :
    imageProb p ![a,b] ![c,d] = prob p (pins a b c d) := by
  simp [imageProb,Fin.forall_fin_succ]
  rfl

theorem asThree (p : Law L) (a b c d i z : Fin n) :
    imageProb p ![a,b,i] ![c,d,z] = prob p (fun u => pins a b c d u ∧ u.val i = z) := by
  simp [imageProb,pins,Fin.forall_fin_succ,and_assoc]

theorem asFour (p : Law L) (a b c d i j z w : Fin n) :
    imageProb p ![a,b,i,j] ![c,d,z,w] =
    prob p (fun u => pins a b c d u ∧ u.val i = z ∧ u.val j = w) := by
  simp [imageProb,pins,Fin.forall_fin_succ,and_assoc]

end Ten.Start
end

/-!
## The hypotheses of the support and marker arguments
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
theorem four (h : Accurate p t) (ht : 4 ≤ t) (tn : t ≤ n) (big : 10000*t^2 ≤ n) :
    Four p := by
  have pn : 0 < n := by omega
  constructor
  · intro a b c d ab cd
    rw [Fintype.card_fin,← asPair]
    exact lower h (by omega) tn (injTwo ab) (injTwo cd)
  · intro a b c d i z ab ia ib
    rw [Fintype.card_fin,← asThree]
    exact upper h (by omega) big pn (injThree (by simp [ab,ia.symm,ib.symm])) _
  intro a b c d i j z w ab ia ib ja jb ij
  rw [Fintype.card_fin,← asFour]
  refine upper h ht big pn ?_ _
  rw [← List.nodup_ofFn]
  simp [List.ofFn_succ,ab,ia.symm,ib.symm,ja.symm,jb.symm,ij]

theorem triples (h : Accurate p t) (ht : 3 ≤ t) (tn : t ≤ n) (inside : p.inside D R) :
    Triples D R := by
  intro a b c d e f inp out
  have w := lower h ht tn (injThree inp) (injThree out)
  have pn : 0 < n := by omega
  rw [asThree] at w
  by_contra! bad
  have z : prob p (fun u => pins a b d e u ∧ u.val c = f) = 0 := by
    apply impossible
    rintro u nz ⟨⟨ha,hb⟩,hc⟩
    exact bad u (inside _ nz) ha hb hc
  exact (show (0:ℝ) < 0.999/(n:ℝ)^3 by positivity).not_ge (w.trans_eq z)

theorem pairLower (h : Accurate p t) (ht : 2 ≤ t) (tn : t ≤ n) (sym : p.rev = p) :
    Markers.PairLower p (Fin n) := by
  intro a b c d ab cd
  rw [Fintype.card_fin]
  have v := lower h ht tn (injTwo ab) (injTwo cd)
  rw [asPair] at v
  change 1/(2*(n:ℝ)^2) ≤ prob p (fun g => pins a b c d g⁻¹)
  rw [← revProb,sym]
  refine le_trans ?_ v
  have pn : 0 < n := by omega
  field_simp
  norm_num

end Ten.Start
end

/-!
## Prescribing the images of a small finite set
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
theorem sets (h : Accurate p t) (ht : 4096 ≤ t) (big : 10000*t^2 ≤ n) (pn : 0 < n) :
    Prescribes p id (Fin n) := by
  intro S hs f
  let x : Fin S.card → Fin n := fun i => (S.equivFin.symm i).val
  have hx : Function.Injective x := Subtype.val_injective.comp S.equivFin.symm.injective
  have b := upper h (hs.trans ht) big pn hx (f ∘ x)
  rw [Fintype.card_fin,rpow_neg (by positivity),rpow_natCast,← div_eq_mul_inv]
  refine (probMono p ?_).trans (b.trans (div_le_div_of_nonneg_right (by norm_num)
    (by positivity)))
  intro g e i
  exact e (x i) (S.equivFin.symm i).property

end Ten.Start
end

/-!
## The initial length and its elementary size bounds
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
def first (n : ℕ) := ⌈(1000*log (n:ℝ))^2⌉₊

def Ready (p : Law L) (D : Law.Gauge L) (R : ℝ) : Prop :=
  p.rev = p ∧ p.inside D R ∧ Accurate p (first n)

theorem firstSize :
    ∀ᶠ n : ℕ in atTop, 4096 ≤ first n ∧ first n ≤ n ∧ 10000*(first n)^2 ≤ n := by
  filter_upwards [polylog (by norm_num : (0:ℝ) < 1) (4*10^16) 4,
    eventually_ge_atTop 4] with n price hn
  have logn := highLog hn
  have lo : (4096:ℝ) ≤ (1000*log n)^2 := by nlinarith
  have base := lo.trans (Nat.le_ceil _)
  have pos : 4096 ≤ first n := by unfold first; exact_mod_cast base
  have up := Nat.ceil_lt_add_one (sq_nonneg (1000*log (n:ℝ)))
  have b : (first n:ℝ) ≤ 2*(1000*log n)^2 := by unfold first; linarith only [lo,up]
  have e := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
  rw [rpow_one] at price
  have c : 10000*(first n:ℝ)^2 ≤ n := by linarith only [e,price]
  have d : 10000*(first n)^2 ≤ n := by exact_mod_cast c
  exact ⟨pos,by nlinarith,d⟩

end Ten.Start
end

/-!
## The same law supplies the masks, the support test and the first trace
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
theorem Ready.enlarge (h : Ready p D R) (le : R ≤ W) : Ready p D W :=
  ⟨h.1,Shrink.later h.2.1 le,h.2.2⟩

theorem Ready.trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting L E} {ξ : E} (h : Ready p (a.gauge ξ) R) :
    AtTrace a ξ (first n) (4*R^2) :=
  start a ξ h.2.2 (Centres.rmsInside h.2.1)

theorem tests :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L}
      {R : ℝ}, Ready p D R → Four p ∧ Triples D R ∧
        Markers.PairLower p (Fin n) ∧ Prescribes p id (Fin n) := by
  filter_upwards [firstSize] with n sz
  obtain ⟨ht,tn,big⟩ := sz
  rintro L p D R ⟨sym,inside,h⟩
  exact ⟨four h (by omega) tn big,triples h (by omega) tn inside,
    pairLower h (by omega) tn sym,sets h ht big (by omega)⟩

def Cycles (D : Law.Gauge L) (W : ℝ) : Prop :=
  ∀ v : L, v.val.IsThreeCycle → D.dist v ^ 2 ≤ W

theorem smallFinish {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type*}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting L E) (ξ : E)
      {p : Law L} {R W : ℝ}, L ≤ alternatingGroup (Fin n) →
      Ready p (a.gauge ξ) R → 0 ≤ W → R ≤ √W → SmallAt (a.gauge ξ) (√W) →
      Cycles (a.gauge ξ) (W*(n:ℝ)^ε) := by
  filter_upwards [tests,allCycles (half_pos he)] with n test cycle
  intro L E _ _ a ξ p R W even h hw hr small v hv
  obtain ⟨four',tr,_,_⟩ := test (h.enlarge hr)
  have e := cycle even four' h.1 (Shrink.later h.2.1 hr) (sqrt_nonneg _) tr small v hv
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq ?_
  rw [mul_pow,sq_sqrt hw,← rpow_mul_natCast (Nat.cast_nonneg _),mul_comm]
  norm_num

end Ten.Start
end

#print axioms Ten.Start.asEntry
#print axioms Ten.Start.closeRatio
#print axioms Ten.Start.lower
#print axioms Ten.Start.upper
#print axioms Ten.Start.start
#print axioms Ten.Start.injTwo
#print axioms Ten.Start.injThree
#print axioms Ten.Start.asPair
#print axioms Ten.Start.asThree
#print axioms Ten.Start.asFour
#print axioms Ten.Start.four
#print axioms Ten.Start.triples
#print axioms Ten.Start.pairLower
#print axioms Ten.Start.sets
#print axioms Ten.Start.firstSize
#print axioms Ten.Start.Ready.enlarge
#print axioms Ten.Start.Ready.trace
#print axioms Ten.Start.tests
#print axioms Ten.Start.smallFinish

/-!
# Converting every exceptional support into the terminal input
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting L E} {ξ : E} {x y Y ε : ℝ}
def Outcome (a : Acting L E) (ξ : E) (y W : ℝ) : Prop :=
  Cycles (a.gauge ξ) W ∨ Reached a ξ y W

theorem Outcome.weaken (h : Outcome a ξ y R) (le : R ≤ W) : Outcome a ξ y W :=
  h.imp (fun cy v hv => (cy v hv).trans le) (fun r => r.weaken le)

theorem finish (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting L E) (ξ : E)
      {p : Law L} {R W y : ℝ}, L ≤ alternatingGroup (Fin n) →
      Ready p (a.gauge ξ) R → R^2 ≤ W → Advance a ξ y W →
      Outcome a ξ y (W*(n:ℝ)^ε) := by
  filter_upwards [smallFinish.{u} he,eventually_ge_atTop 1] with n go hn
  intro L E _ _ a ξ p R W y even h hr step
  have price := (sq_nonneg R).trans hr
  have le := one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast hn) he.le
  have r : R ≤ √W := (le_abs_self _).trans ((sqrt_sq_eq_abs R).ge.trans (sqrt_le_sqrt hr))
  exact step.imp (go a ξ even h price r)
    (fun t => t.weaken (le_mul_of_one_le_right price le))

theorem step (top : Y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Acting L E) (ξ : E)
      {p : Law L} {x y W R U : ℝ} {t : ℕ}, L ≤ alternatingGroup (Fin n) →
      Ready p (ρ.gauge ξ) U → U^2 ≤ W → x ≤ y → 0 ≤ y → y ≤ Y →
      (1000*log (n:ℝ))^2 ≤ t → (n:ℝ)^x ≤ t → t ≤ n →
      AtTrace ρ ξ t W → R^2 ≤ W →
      ∀ V : Finset L, (∀ g ∈ V, (ρ.gauge ξ).dist g ≤ R) →
      (n:ℝ)^(6*(n:ℝ)^y) ≤ V.card → Outcome ρ ξ y (W*(n:ℝ)^(y-x+ε)) := by
  filter_upwards [advanceVolume.{u} top (half_pos he),finish.{u} (half_pos he),
    eventually_ge_atTop 1] with n go done hn
  intro L E _ _ ρ ξ p x y W R U t even ready paid up lo hi base start tn tr rms V near vol
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have c := go ρ ξ up lo hi base start tn tr rms V near vol
  have e := one_le_rpow np (show 0 ≤ y-x+ε/2 by linarith)
  have s := done ρ ξ even ready (paid.trans
    (le_mul_of_one_le_right ((sq_nonneg _).trans paid) e)) c
  rwa [mul_assoc,← rpow_add (zero_lt_one.trans_le np),
    show y-x+ε/2+ε/2 = y-x+ε by ring] at s

end Ten.Start
end

/-!
## Starting directly from a volume bound

The height variable may range over a closed interval starting at
zero. The accuracy hypothesis goes only up to the initial length.
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting L E} {ξ : E} {x y Y ε : ℝ}
theorem firstVolume (top : Y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting L E) (ξ : E)
      {p : Law L} {y R : ℝ}, L ≤ alternatingGroup (Fin n) →
      Ready p (a.gauge ξ) R → 0 ≤ y → y ≤ Y →
      (n:ℝ)^(6*(n:ℝ)^y) ≤ (Centres.zone a ξ R).card →
      Outcome a ξ y (R^2*(n:ℝ)^(y+ε)) := by
  filter_upwards [step.{u} top (half_pos he),largePower (half_pos he) 4,firstSize,
    eventually_ge_atTop 1] with n go cheap sz hn
  intro L E _ _ a ξ p y R even ready lo hi vol
  obtain ⟨ht,tn,_⟩ := sz
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have l : (n:ℝ)^(0:ℝ) ≤ first n := by
    rw [rpow_zero]
    exact_mod_cast (show 1 ≤ first n by omega)
  have c : R^2 ≤ 4*R^2 := by nlinarith
  have result := go a ξ even ready c lo lo hi (Nat.le_ceil _) l tn
    ready.trace c _ (fun _ h => (mem_filter.mp h).2) vol
  refine result.weaken ?_
  rw [sub_zero,mul_comm 4,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right cheap (rpow_nonneg pn.le _)).trans_eq ?_
  rw [← rpow_add pn,show ε/2+(y+ε/2) = y+ε by ring]

end Ten.Start
end

/-!
## An interval with the initial law as its only auxiliary distribution

The fixed-letter alternative retains both the height and its new
budget. The other alternatives already give a trace or three-cycles.
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Start

open Ten.Three Ten.Shrink Ten.Interval Ten.Reload
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L} {R W : ℝ}
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting L E} {ξ : E} {x y Y ε : ℝ}
theorem row {P : Plan} (r : Row P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting L E) (ξ : E)
      {y z w ω R : ℝ} {g : L} {p : Law L}, L ≤ alternatingGroup (Fin n) →
      P.x ≤ y → y ≤ P.Y → z ≤ P.x+0.001 → 0 < w →
      0.5069 ≤ ω → ω ≤ 0.56 → 2*ω-0.9981 ≤ P.x →
      (∀ i : ℕ, (Periods.count (Fin n) g i:ℝ) ≤ (n:ℝ)^ω) →
      2*r.J*(n:ℝ)^ω*(a.gauge ξ).dist g ≤ r.δ*√w → Reached a ξ P.x w →
      Ready p (a.gauge ξ) R → R^2 ≤ w → R ≤ 0.00005*(r.R*√w) →
      Reached a ξ y (w*(n:ℝ)^(P.charge y+ε)) ∨
      FixedExit a ξ P.x P.β (w*(n:ℝ)^(P.charge y+ε)) ∨
      Outcome a ξ z (w*(n:ℝ)^(P.charge y+ε+0.0032)) := by
  filter_upwards [r.threeExits.{u} (half_pos he),finish.{u} (half_pos he),
    tests,eventually_ge_atTop 1] with n go done test hn
  intro L E _ _ a ξ y z w ω R g p even lo hi endPt hw low high floor cap near tr ready paid sm
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨_,_,pair,pr⟩ := test ready
  have rise : w*(n:ℝ)^(P.charge y+ε/2) ≤ w*(n:ℝ)^(P.charge y+ε) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le np (by linarith)) hw.le
  rcases go a ξ lo hi endPt hw low high floor cap near tr ready.1
      (Shrink.later ready.2.1 sm) pair pr with h|⟨data,fixed⟩|h
  · exact .inl (h.weaken rise)
  · exact .inr (.inl ⟨data.weaken rise,raiseExit fixed (sqrt_le_sqrt rise)⟩)
  have pay := paid.trans (le_mul_of_one_le_right hw.le
    (one_le_rpow np (show 0 ≤ P.charge y+ε/2+0.0032 by linarith only [he,P.chargeNN lo])))
  have e := done a ξ even ready pay h
  rw [mul_assoc,← rpow_add (zero_lt_one.trans_le np),
    show P.charge y+ε/2+0.0032+ε/2 = P.charge y+ε+0.0032 by ring] at e
  exact .inr (.inr e)

end Ten.Start
end

#print axioms Ten.Start.Outcome.weaken
#print axioms Ten.Start.finish
#print axioms Ten.Start.step
#print axioms Ten.Start.firstVolume
#print axioms Ten.Start.row
