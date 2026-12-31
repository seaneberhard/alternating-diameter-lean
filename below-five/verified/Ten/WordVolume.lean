import Ten.RetainedCollisions
import Ten.OperatorEnergy
import Ten.MixedTrace
import Ten.CouponBound
import Ten.DisplacementCharge
import Ten.IntervalPrice
import Ten.FibreProjection

section
/-!
# Unnormalized conditional bounds for a finite sampling procedure

The bound applies on cells of zero probability as well. Conditional
arguments only use a partition according to the next recorded value.
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
def Bounds (p : Law Ω) (S : Finset Ω) (c : ℝ) (A : Ω → Prop) : Prop :=
  (∑ w ∈ S, p.w w * chance (A w)) ≤ c*∑ w ∈ S, p.w w

theorem Bounds.top (p : Law Ω) (S : Finset Ω) (A : Ω → Prop) : Bounds p S 1 A := by
  rw [Bounds,one_mul]
  refine sum_le_sum fun w _ => ?_
  by_cases h : A w
  · simp [chance,h]
  simp [chance,h,p.nn]

theorem Bounds.empty (p : Law Ω) (S : Finset Ω) (A : Ω → Prop)
    (h : ∀ w ∈ S, ¬ A w) : Bounds p S 0 A := by
  rw [Bounds,zero_mul]
  exact sum_nonpos fun w hw => by simp [chance,h w hw]

theorem Bounds.raise (h : Bounds p S c A) (le : c ≤ d) : Bounds p S d A :=
  le_trans h (mul_le_mul_of_nonneg_right le (sum_nonneg fun w _ => p.nn w))

theorem Bounds.restrict (h : Bounds p S c A)
    (le : ∀ w ∈ S, B w → A w) : Bounds p S c B :=
  (sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
    (chanceMono (le w hw)) (p.nn _)).trans h

theorem Bounds.cost (h : Bounds p univ c A) : prob p A ≤ c := by
  rwa [Bounds,p.total,mul_one] at h

def slice (S : Finset Ω) (f : Ω → X) (x : X) := S.filter fun w => f w = x

omit [Fintype Ω] in
theorem overSlices (S : Finset Ω) (f : Ω → X) (g : Ω → ℝ) :
    ∑ x, ∑ w ∈ slice S f x, g w = ∑ w ∈ S, g w := by
  simp only [slice,sum_filter]
  rw [sum_comm]
  simp

theorem Bounds.combine (f : Ω → X)
    (h : ∀ w ∈ S, Bounds p (slice S f (f w)) c A) : Bounds p S c A := by
  have a (x : X) : Bounds p (slice S f x) c A := by
    by_cases e : (slice S f x).Nonempty
    · obtain ⟨w,mem⟩ := e
      obtain ⟨m,rfl⟩ := mem_filter.mp mem
      exact h w m
    rw [not_nonempty_iff_eq_empty.mp e]
    simp [Bounds]
  unfold Bounds at *
  have b := sum_le_sum (s:=univ) fun x _ => a x
  rwa [overSlices,← mul_sum,overSlices] at b

end Ten.Inspection
end

/-!
## Splitting off unsuccessful trials without assuming independence
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
theorem Bounds.split {f : Ω → X} (bad : X → Prop)
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (rare : Bounds p S d (fun w => bad (f w)))
    (all : ∀ w ∈ S, bad (f w) → Bounds p (slice S f (f w)) r A)
    (other : ∀ w ∈ S, ¬ bad (f w) → Bounds p (slice S f (f w)) c A) :
    Bounds p S (c+r*d) A := by
  unfold Bounds at all other rare
  have localBound (x : X) :
      (∑ w ∈ slice S f x, p.w w * chance (A w)) ≤
        c*(∑ w ∈ slice S f x, p.w w) +
        r*∑ w ∈ slice S f x, p.w w * chance (bad (f w)) := by
    by_cases ne : (slice S f x).Nonempty
    · obtain ⟨w,mem⟩ := ne
      obtain ⟨hw,rfl⟩ := mem_filter.mp mem
      by_cases e : bad (f w)
      · have eq (v : Ω) (hv : v ∈ slice S f (f w)) :
            p.w v * chance (bad (f v)) = p.w v := by
          rw [(mem_filter.mp hv).2]
          simp [chance,e]
        rw [sum_congr rfl eq]
        exact (all w hw e).trans
          (le_add_of_nonneg_left (mul_nonneg hc (sum_nonneg fun i _ => p.nn i)))
      exact (other w hw e).trans
        (le_add_of_nonneg_right (mul_nonneg hr (sum_nonneg fun i _ =>
          mul_nonneg (p.nn i) (chancePos _))))
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp
  have a := sum_le_sum (s:=univ) fun x _ => localBound x
  rw [sum_add_distrib,← mul_sum,← mul_sum,overSlices,overSlices,overSlices] at a
  rw [Bounds,add_mul,mul_assoc]
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left rare hr))

end Ten.Inspection
end

/-!
## Finite union estimates inside an arbitrary cell
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
theorem Bounds.add {D : Ω → Prop} (a : Bounds p S c A) (b : Bounds p S d B)
    (cover : ∀ w ∈ S, D w → A w ∨ B w) : Bounds p S (c+d) D := by
  have each (w : Ω) (hw : w ∈ S) :
      p.w w * chance (D w) ≤ p.w w * chance (A w) + p.w w * chance (B w) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.nn w)
    by_cases e : D w
    · rcases cover w hw e with x|x
      · exact (chanceMono (fun _ => x)).trans (le_add_of_nonneg_right (chancePos _))
      exact (chanceMono (fun _ => x)).trans (le_add_of_nonneg_left (chancePos _))
    rw [chance,ite_eq_right e]
    exact add_nonneg (chancePos _) (chancePos _)
  rw [Bounds,add_mul]
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib]
  exact add_le_add a b

omit [Fintype Y] in
theorem Bounds.union (v : Finset Y) (Q : Y → Ω → Prop)
    (a : ∀ y ∈ v, Bounds p S c (Q y))
    (cover : ∀ w ∈ S, A w → ∃ y ∈ v, Q y w) : Bounds p S (v.card*c) A := by
  unfold Bounds at *
  have h := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,← mul_assoc,sum_comm] at h
  refine le_trans (sum_le_sum ?_) h
  intro w hw
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nn w)
  by_cases e : A w
  · obtain ⟨y,mem,t⟩ := cover w hw e
    exact (chanceMono (fun _ => t)).trans (single_le_sum (f:=fun y => chance (Q y w))
      (fun _ _ => chancePos _) mem)
  rw [chance,ite_eq_right e]
  exact sum_nonneg fun _ _ => chancePos _

end Ten.Inspection
end

#print axioms Ten.Inspection.Bounds.top
#print axioms Ten.Inspection.Bounds.empty
#print axioms Ten.Inspection.Bounds.raise
#print axioms Ten.Inspection.Bounds.restrict
#print axioms Ten.Inspection.Bounds.cost
#print axioms Ten.Inspection.overSlices
#print axioms Ten.Inspection.Bounds.combine
#print axioms Ten.Inspection.Bounds.split
#print axioms Ten.Inspection.Bounds.add
#print axioms Ten.Inspection.Bounds.union
end

section
/-!
# Partial observations of the two independent relabellings
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T B : ℕ}
abbrev Mask (X : Type*) := Bool → Finset X

def blank (X : Type*) : Mask X := fun _ => ∅

def width (m : Mask X) := (m false).card + (m true).card

def add (m : Mask X) (i : Bool) (x : X) : Mask X :=
  fun j => if j = i then insert x (m j) else m j

def used (m : Mask X) := m false ∪ m true

theorem startWidth : width (blank X) = 0 := by simp [width,blank]

theorem cardUsed (m : Mask X) : (used m).card ≤ width m := card_union_le _ _

theorem oneWidth (m : Mask X) (i : Bool) (x : X) :
    width (add m i x) ≤ width m + 1 := by
  have le := card_insert_le x (m i)
  cases i <;> simp [width,add] <;> omega

theorem memAdd (m : Mask X) (i : Bool) (x : X) : x ∈ add m i x i := by
  simp [add]

theorem known (i : Bool) (h : x ∈ m i) : x ∈ used m := by
  cases i
  · exact mem_union_left _ h
  · exact mem_union_right _ h

theorem unasked (i : Bool) (h : x ∉ used m) : x ∉ m i := fun e => h (known i e)

theorem oldUsed (i : Bool) (y : X) (h : x ∈ used m) : x ∈ used (add m i y) := by
  have a (j : Bool) (e : x ∈ m j) : x ∈ add m i y j := by
    unfold add
    split
    · exact mem_insert_of_mem e
    exact e
  exact (mem_union.mp h).elim (fun l => known false (a _ l)) (fun r => known true (a _ r))

theorem addOther (i : Bool) (m : Mask X) (x : X) :
    add m i x (!i) = m (!i) := by cases i <;> simp [add]

theorem free [Fintype X] (h : width m < Fintype.card X) : ∃ x, x ∉ used m := by
  by_contra! a
  have b : used m = univ := eq_univ_of_forall a
  have e := cardUsed m
  rw [b,card_univ] at e
  exact (not_le.mpr h) e

end Ten.Inspection
end

/-!
## Partition of the current cell by the next forward query
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T B : ℕ}
def Same (F : Ω → Bool → Perm X) (m : Mask X) (w v : Ω) : Prop :=
  ∀ i, ∀ x ∈ m i, F w i x = F v i x

def cell (F : Ω → Bool → Perm X) (m : Mask X) (w : Ω) :=
  univ.filter (Same F m w)

theorem memCell : v ∈ cell F m w ↔ Same F m w v := by simp [cell]

theorem blankCell (F : Ω → Bool → Perm X) (w : Ω) :
    cell F (blank X) w = univ := by simp [cell,Same,blank]

omit [Fintype Ω] in
theorem Same.flip (h : Same F m w v) : Same F m v w :=
  fun i x e => (h i x e).symm

omit [Fintype Ω] in
theorem Same.thenSame {u : Ω} (h : Same F m w v) (k : Same F m v u) : Same F m w u :=
  fun i x e => (h i x e).trans (k i x e)

theorem sameCell (h : v ∈ cell F m w) : cell F m v = cell F m w := by
  have e := memCell.mp h
  ext u
  rw [memCell,memCell]
  exact ⟨fun k => e.thenSame k,fun k => e.flip.thenSame k⟩

omit [Fintype Ω] in
theorem observe : Same F (add m i x) w v ↔ Same F m w v ∧ F w i x = F v i x := by
  constructor
  · intro h
    refine ⟨fun j y e => h j y ?_, h i x (memAdd _ _ _)⟩
    unfold add
    split
    · exact mem_insert_of_mem e
    exact e
  rintro ⟨h,e⟩ j y mem
  by_cases eq : j = i
  · subst j
    rw [add,ite_eq_left rfl,mem_insert] at mem
    rcases mem with rfl|r
    · exact e
    exact h i y r
  exact h j y (by simpa only [add,ite_eq_right eq] using mem)

theorem forwardCell (i : Bool) (x : X) (h : v ∈ cell F m w) :
    slice (cell F m w) (fun u => F u i x) (F v i x) = cell F (add m i x) v := by
  rw [← sameCell h]
  ext u
  simp only [slice,mem_filter,memCell,observe,eq_comm]

end Ten.Inspection
end

/-!
## A jump in a relabelled template is learned in two queries
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T B : ℕ}
def jump (F : Ω → Bool → Perm X) (i : Bool) (g : Perm X) (w : Ω) : Perm X :=
  (F w i)⁻¹ * g * F w i

omit [Fintype Ω] in
theorem jumpEq (F : Ω → Bool → Perm X) (i : Bool) (g : Perm X) (w : Ω) (x y : X) :
    jump F i g w x = y ↔ g (F w i x) = F w i y := by
  change (F w i).symm (g (F w i x)) = y ↔ _
  exact (F w i).symm_apply_eq

omit [Fintype Ω] in
theorem jumpImage (F : Ω → Bool → Perm X) (i : Bool) (g : Perm X) (w : Ω) (x : X) :
    F w i (jump F i g w x) = g (F w i x) :=
  ((jumpEq _ _ _ _ _ _).mp rfl).symm

def record (F : Ω → Bool → Perm X) (i : Bool) (g : Perm X) (x : X) (w : Ω) :=
  (F w i x,jump F i g w x)

def after (m : Mask X) (i : Bool) (x y : X) := add (add m i x) i y

omit [Fintype Ω] in
theorem afterWidth : width (after m i x y) ≤ width m + 2 :=
  (oneWidth _ _ _).trans (Nat.add_le_add_right (oneWidth _ _ _) _)

theorem observation (i : Bool) (g : Perm X) (x : X) (h : v ∈ cell F m w) :
    slice (cell F m w) (record F i g x) (record F i g x v) =
      cell F (after m i x (jump F i g v x)) v := by
  rw [← sameCell h]
  ext u
  simp only [slice,mem_filter,memCell,after,observe,record,Prod.mk.injEq]
  constructor
  · rintro ⟨a,e,b⟩
    refine ⟨⟨a,e.symm⟩,?_⟩
    rw [jumpImage,← b,jumpImage,e]
  rintro ⟨⟨a,e⟩,c⟩
  refine ⟨a,e.symm,(jumpEq _ _ _ _ _ _).mpr ?_⟩
  rw [← c,jumpImage,e]

end Ten.Inspection
end

/-!
## Point probabilities for the next jump in an alternating path
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T J : ℕ}
variable [Fintype X]
def Fresh (p : Law Ω) (F : Ω → Bool → Perm X) (T : ℕ) (c : ℝ) : Prop :=
  ∀ (m : Mask X) (w : Ω) (i : Bool) (x y : X), width m < T → x ∉ m i →
    Bounds p (cell F m w) c (fun v => F v i x = y)

theorem Fresh.land (h : Fresh p F T c) (ht : width m + 2 ≤ T)
    (fresh : x ∉ m i) (diff : y ≠ x) (g : Perm X) (w : Ω) :
    Bounds p (cell F m w) c (fun v => jump F i g v x = y) := by
  by_cases hy : y ∈ m i
  · refine (h m w i x (g.symm (F w i y)) (by omega) fresh).restrict ?_
    intro v mem e
    apply g.injective
    rw [(jumpEq _ _ _ _ _ _).mp e,g.apply_symm_apply,(memCell.mp mem) i y hy]
  apply Bounds.combine (fun v => F v i x)
  intro v mem
  rw [forwardCell i x mem]
  have ly : y ∉ add m i x i := by simp [add,hy,diff]
  refine (h _ v i y (g (F v i x)) ((oneWidth m i x).trans_lt (by omega)) ly).restrict ?_
  intro u same e
  have q := (memCell.mp same) i x (memAdd m i x)
  rw [q]
  exact ((jumpEq _ _ _ _ _ _).mp e).symm

def stalls (g : Perm X) := univ.filter fun x => g x = x

theorem Fresh.stay (h : Fresh p F T c) (ht : width m + 2 ≤ T)
    (fresh : x ∉ m i) (g : Perm X) (w : Ω) :
    Bounds p (cell F m w) ((stalls g).card*c) (fun v => jump F i g v x = x) := by
  refine Bounds.union (stalls g) (fun y v => F v i x = y)
    (fun y _ => h m w i x y (by omega) fresh) ?_
  intro v _ e
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,(jumpEq _ _ _ _ _ _).mp e⟩,rfl⟩

end Ten.Inspection
end

/-!
## A fresh jump avoids the previously observed labels with high probability
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T J : ℕ}
variable [Fintype X]
def toll (J T : ℕ) (c : ℝ) := ((J:ℝ)+T)*c

theorem tollNN (J T : ℕ) (hc : 0 ≤ c) : 0 ≤ toll J T c := by
  unfold toll
  positivity

theorem Fresh.obstacle (h : Fresh p F T c) (hc : 0 ≤ c)
    (ht : width m + 2 ≤ T) (fresh : x ∉ m i)
    (g : Perm X) (few : (stalls g).card ≤ J) (w : Ω) :
    Bounds p (cell F m w) (toll J T c)
      (fun v => jump F i g v x ∈ insert x (used m)) := by
  have prev : Bounds p (cell F m w) (((used m).erase x).card*c)
      (fun v => jump F i g v x ∈ (used m).erase x) := by
    refine Bounds.union ((used m).erase x) (fun y v => jump F i g v x = y)
      (fun _ hy => h.land ht fresh (mem_erase.mp hy).1 g w)
      (fun _ _ e => ⟨_,e,rfl⟩)
  have both : Bounds p (cell F m w) ((stalls g).card*c + ((used m).erase x).card*c)
      (fun v => jump F i g v x ∈ insert x (used m)) := by
    apply (h.stay ht fresh g w).add prev
    intro v _ e
    rcases mem_insert.mp e with a|a
    · exact .inl a
    by_cases b : jump F i g v x = x
    · exact .inl b
    exact .inr (mem_erase.mpr ⟨b,a⟩)
  have l := (card_le_card (erase_subset x (used m))).trans (cardUsed m)
  apply both.raise
  rw [← add_mul,toll]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show
    (stalls g).card+((used m).erase x).card ≤ J+T by omega)) hc

end Ten.Inspection
end

#print axioms Ten.Inspection.startWidth
#print axioms Ten.Inspection.cardUsed
#print axioms Ten.Inspection.oneWidth
#print axioms Ten.Inspection.memAdd
#print axioms Ten.Inspection.known
#print axioms Ten.Inspection.unasked
#print axioms Ten.Inspection.oldUsed
#print axioms Ten.Inspection.addOther
#print axioms Ten.Inspection.free
#print axioms Ten.Inspection.memCell
#print axioms Ten.Inspection.blankCell
#print axioms Ten.Inspection.Same.flip
#print axioms Ten.Inspection.Same.thenSame
#print axioms Ten.Inspection.sameCell
#print axioms Ten.Inspection.observe
#print axioms Ten.Inspection.forwardCell
#print axioms Ten.Inspection.jumpEq
#print axioms Ten.Inspection.jumpImage
#print axioms Ten.Inspection.afterWidth
#print axioms Ten.Inspection.observation
#print axioms Ten.Inspection.Fresh.land
#print axioms Ten.Inspection.Fresh.stay
#print axioms Ten.Inspection.tollNN
#print axioms Ten.Inspection.Fresh.obstacle
end

section
/-!
# Alternating words of bounded template fixed count
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T J : ℕ}
variable [Fintype X]
abbrev Script (X : Type*) := List (Bool × Perm X)

def valid (J : ℕ) (i : Bool) : Script X → Prop
  | [] => True
  | (j,g)::l => j = i ∧ (stalls g).card ≤ J ∧ valid J (!j) l

def travel (F : Ω → Bool → Perm X) (w : Ω) : Script X → Perm X
  | [] => 1
  | (i,g)::l => travel F w l * jump F i g w

omit [Fintype Ω] [Fintype X] in
theorem travelAppend (F : Ω → Bool → Perm X) (w : Ω) (l k : Script X) :
    travel F w (l++k) = travel F w k * travel F w l := by
  induction l with
  | nil => simp [travel]
  | cons a l ih =>
    rcases a with ⟨i,g⟩
    simp only [List.cons_append,travel,ih,mul_assoc]

omit [Fintype X] in
theorem earlier {u : Ω} (a : v ∈ cell F m w)
    (k : u ∈ cell F (after m i x y) v) : u ∈ cell F m w := by
  have e := (observe.mp (observe.mp (memCell.mp k)).1).1
  exact memCell.mpr ((memCell.mp a).thenSame e)

omit [Fintype X] in
theorem recorded {u : Ω} (g : Perm X)
    (k : u ∈ cell F (after m i x (jump F i g v x)) v) :
    jump F i g u x = jump F i g v x := by
  have a := observe.mp (memCell.mp k)
  apply (jumpEq _ _ _ _ _ _).mpr
  rw [← a.2,jumpImage,(observe.mp a.1).2]

omit [Fintype Ω] [Fintype X] in
theorem protectedLabel {z : X} (hit : y ∈ insert x (used m)) (i : Bool) :
    y ∈ insert z (used (after m i x z)) := by
  apply mem_insert_of_mem
  apply oldUsed
  rcases mem_insert.mp hit with rfl|e
  · exact known _ (memAdd _ _ _)
  exact oldUsed _ _ e

end Ten.Inspection
end

/-!
## Bounding a return and a subsequent event on the same observations
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T J : ℕ}
variable [Fintype X]
variable {L : ℕ}
theorem Fresh.follow (h : Fresh p F T c) (hc : 0 ≤ c)
    (lt : L ≤ T) (hr : 0 ≤ r)
    (future : ∀ (m' : Mask X) (w' : Ω), width m' ≤ L → Bounds p (cell F m' w') r A)
    (l : Script X) (good : valid J i l) (space : width m + 2*l.length ≤ L)
    (start : x ∉ m i) (tgt : y ∈ insert x (used m)) (endpt : l = [] → x ≠ y)
    (forces : ∀ v ∈ cell F m w, A v → travel F v l x = y) :
    Bounds p (cell F m w) (l.length*toll J T c*r) A := by
  induction l generalizing m w i x with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    exact Bounds.empty _ _ _ fun v k a => endpt rfl (forces v k a)
  | cons a l ih =>
    obtain ⟨j,g⟩ := a
    obtain ⟨rfl,few,tail⟩ := good
    rw [List.length_cons] at space
    have a : width m + 2 ≤ T := by omega
    have nn := tollNN J T hc
    have cost : 0 ≤ (l.length:ℝ)*toll J T c*r := by positivity
    have rare := h.obstacle hc a start g few w
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,show
      ((l.length:ℝ)+1)*toll J T c*r = l.length*toll J T c*r + r*toll J T c by ring]
    refine Bounds.split (f:=record F j g x)
      (fun b => b.2 ∈ insert x (used m)) hr cost rare ?_ ?_
    · intro v hv _
      rw [observation j g x hv]
      apply future
      exact afterWidth.trans (by omega)
    intro v hv safe
    change jump F j g v x ∉ insert x (used m) at safe
    rw [observation j g x hv]
    refine ih (m:=after m j x (jump F j g v x)) (w:=v) (i:= !j)
      (x:=jump F j g v x) tail ?_ ?_ (protectedLabel tgt j) ?_ ?_
    · have le := afterWidth (m:=m) (i:=j) (x:=x) (y:=jump F j g v x)
      omega
    · rw [after,addOther,addOther]
      exact unasked _ fun k => safe (mem_insert_of_mem k)
    · intro _ eq
      exact safe (eq.symm ▸ tgt)
    intro u hu e
    have b := forces u (earlier hv hu) e
    rw [travel,Perm.mul_apply,recorded g hu] at b
    exact b

end Ten.Inspection
end

/-!
## Girth estimate for one alternating word tested from k fresh starting labels
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω]
    {p : Law Ω} {S : Finset Ω} {A B : Ω → Prop} {c d r : ℝ}
variable {F : Ω → Bool → Perm X} {m : Bool → Finset X} {w v : Ω}
    {i : Bool} {x y : X} {T J : ℕ}
variable [Fintype X]
theorem Fresh.trials (h : Fresh p F T c) (hc : 0 ≤ c)
    (big : T < Fintype.card X)
    (l : Script X) (good : valid J i l) (ne : l ≠ [])
    (forces : ∀ v, A v → travel F v l = 1)
    (k : ℕ) (space : width m + 2*l.length*k ≤ T) (w : Ω) :
    Bounds p (cell F m w) ((l.length*toll J T c)^k) A := by
  induction k generalizing m w with
  | zero => rw [pow_zero]; exact Bounds.top _ _ _
  | succ k ih =>
    rw [Nat.mul_succ] at space
    obtain ⟨x,e⟩ := free (show width m < Fintype.card X by omega)
    rw [pow_succ']
    have ht := tollNN J T hc
    refine h.follow hc (show T-2*l.length*k ≤ T by omega) (by positivity)
      ?_ l good (by omega) (unasked i e) (mem_insert_self x (used m)) (fun e => (ne e).elim) ?_
    · intro m' w' bound
      exact ih (by omega) w'
    intro v _ a
    rw [forces v a]
    rfl

theorem Fresh.identityRate (h : Fresh p F T c) (hc : 0 ≤ c)
    (big : T < Fintype.card X)
    (l : Script X) (good : valid J i l) (ne : l ≠ [])
    (k : ℕ) (space : 2*l.length*k ≤ T) :
    prob p (fun v => travel F v l = 1) ≤ (l.length*toll J T c)^k := by
  obtain ⟨w⟩ : Nonempty Ω := by
    by_contra! e
    have z := p.total
    simp at z
  have a := h.trials hc big l good ne (A:=fun v => travel F v l = 1)
    (fun _ e => e) k (m:=blank X) (by simpa only [startWidth,zero_add] using space) w
  rw [blankCell] at a
  exact a.cost

end Ten.Inspection
end

#print axioms Ten.Inspection.travelAppend
#print axioms Ten.Inspection.earlier
#print axioms Ten.Inspection.recorded
#print axioms Ten.Inspection.protectedLabel
#print axioms Ten.Inspection.Fresh.follow
#print axioms Ten.Inspection.Fresh.trials
#print axioms Ten.Inspection.Fresh.identityRate
end

section
/-!
# Probability of agreement on an arbitrary subset of letters
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ} {L : Subgroup (Perm (Fin n))}
    {p q : Law L} {c η : ℝ} {s : Finset (Fin n)} {x y : Fin n}
def agree (s : Finset (Fin n)) (g h : L) := ∀ x ∈ s, g.val x = h.val x

theorem agreeBounds (fine : Precise p A T) (hn : 0 < n) (tn : T ≤ n)
    (small : s.card ≤ T) (g : L) :
    (1-1/(n:ℝ)^A)/(n.descFactorial s.card:ℝ) ≤ prob p (agree s g) ∧
      prob p (agree s g) ≤ (1+1/(n:ℝ)^A)/(n.descFactorial s.card:ℝ) := by
  let u : Fin s.card → Fin n := fun i => (s.equivFin.symm i).val
  have hu : Function.Injective u := Subtype.val_injective.comp s.equivFin.symm.injective
  let v := g.val ∘ u
  have hv : Function.Injective v := g.val.injective.comp hu
  have eq : prob p (agree s g) = Start.imageProb p u v := by
    unfold Start.imageProb
    congr 1
    ext h
    constructor
    · intro e i
      exact (e _ (s.equivFin.symm i).property).symm
    intro e z hz
    have a := e (s.equivFin ⟨z,hz⟩)
    simpa only [v,Function.comp_apply,u,Equiv.symm_apply_apply] using a.symm
  rw [eq,Start.asEntry p hu hv]
  exact fine.entry hn tn small ⟨u,hu⟩ ⟨v,hv⟩

theorem nextPrice (ht : T ≤ n) (hk : k < T)
    (hc : 0 ≤ c) (he : η ≤ 1) (fit : 1+η ≤ c*(1-η)*((n:ℝ)-T)) :
    (1+η)/(n.descFactorial (k+1):ℝ) ≤ c*((1-η)/(n.descFactorial k:ℝ)) := by
  have d : (0:ℝ) < n.descFactorial k := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hk.le.trans ht)
  have e : (0:ℝ) < (n:ℝ)-k := by exact sub_pos.mpr (by exact_mod_cast hk.trans_le ht)
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (hk.le.trans ht),
    ← mul_div_assoc,div_le_div_iff₀ (mul_pos e d) d,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (fit.trans ?_) d.le
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast hk.le) _)
    (mul_nonneg hc (sub_nonneg.mpr he))

end Ten.Inspection
end

/-!
## Near-uniformity controls the next observation even after a very unlikely record
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ} {L : Subgroup (Perm (Fin n))}
    {p q : Law L} {c η : ℝ} {s : Finset (Fin n)} {x y : Fin n}
def nextCap (p : Law L) (T : ℕ) (c : ℝ) : Prop :=
  ∀ s : Finset (Fin n), s.card < T → ∀ x ∉ s, ∀ g : L,
    prob p (agree (insert x s) g) ≤ c*prob p (agree s g)

theorem nearCap (fine : Precise p A T) (hn : 0 < n) (tn : T ≤ n)
    (hc : 0 ≤ c) (fit : 1+1/(n:ℝ)^A ≤ c*(1-1/(n:ℝ)^A)*((n:ℝ)-T)) :
    nextCap p T c := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have e : 1/(n:ℝ)^A ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ h) |>.trans (by norm_num)
  intro s hs x hx g
  have k : (insert x s).card = s.card+1 := card_insert_of_notMem hx
  refine (agreeBounds fine hn tn (show (insert x s).card ≤ T by omega) g).2.trans ?_
  rw [k]
  exact (nextPrice tn hs hc e fit).trans
    (mul_le_mul_of_nonneg_left (agreeBounds fine hn tn hs.le g).1 hc)

theorem sharpCap (fine : Precise p A T) (ht : T+1 < n) (hA : 2 ≤ A) :
    nextCap p T (1/((n:ℝ)-T-1)) := by
  have d : (1:ℝ) < (n:ℝ)-T := by
    have a : (T:ℝ)+1 < n := by exact_mod_cast ht
    linarith
  have pn : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have np : 0 < (n:ℝ) := by linarith
  have h : 2*(n:ℝ) ≤ (n:ℝ)^A :=
    (show 2*(n:ℝ) ≤ (n:ℝ)^2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) hA)
  have a : 0 < (n:ℝ)-T-1 := by linarith
  apply nearCap fine (by omega) (by omega) (by positivity)
  field_simp
  linarith only [h,Nat.cast_nonneg (α:=ℝ) T]

end Ten.Inspection
end

/-!
## A joint record in the independent pair of relabellings
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ} {L : Subgroup (Perm (Fin n))}
    {p q : Law L} {c η : ℝ} {s : Finset (Fin n)} {x y : Fin n}
def colours (w : L × L) (i : Bool) : Perm (Fin n) := if i then w.1.val else w.2.val

theorem pairCell (p q : Law L) (m : Mask (Fin n)) (w : L × L) :
    (∑ v ∈ cell colours m w, (pair p q).w v) =
      prob p (agree (m true) w.1)*prob q (agree (m false) w.2) := by
  have e (v : L × L) :
      Same colours m w v ↔ agree (m true) w.1 v.1 ∧ agree (m false) w.2 v.2 := by
    constructor
    · intro h
      exact ⟨h true,h false⟩
    rintro ⟨a,b⟩ i
    cases i
    · exact b
    exact a
  rw [← Retained.probPair,cell,sum_filter]
  simp only [prob,mean,chance,e,mul_ite,mul_one,mul_zero]

theorem probNN {I : Type*} [Fintype I] (p : Law I) (A : I → Prop) : 0 ≤ prob p A :=
  sum_nonneg fun _ _ => mul_nonneg (p.nn _) (chancePos _)

theorem pairExtension (a : nextCap p T c) (b : nextCap q T c)
    {m : Mask (Fin n)} (space : width m < T)
    (i : Bool) (fresh : x ∉ m i) (w : L × L) :
    (∑ v ∈ cell colours (add m i x) w, (pair p q).w v) ≤
      c*∑ v ∈ cell colours m w, (pair p q).w v := by
  rw [pairCell,pairCell]
  unfold width at space
  have atSame (j : Bool) : add m j x j = insert x (m j) := by
    ext z
    simp [add]
  cases i
  · rw [atSame false,show add m false x true = m true from addOther false m x]
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (b _ (by omega) _ fresh _) (probNN _ _)
  rw [atSame true,show add m true x false = m false from addOther true m x]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a _ (by omega) _ fresh _) (probNN _ _)

end Ten.Inspection
end

/-!
## Girth from tuple accuracy for two independent relabellings
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ} {L : Subgroup (Perm (Fin n))}
    {p q : Law L} {c η : ℝ} {s : Finset (Fin n)} {x y : Fin n}
theorem pairFresh (a : nextCap p T c) (b : nextCap q T c) (hc : 0 ≤ c) :
    Fresh (pair p q) colours T c := by
  intro m w i x y space fresh
  by_cases e : ∃ v ∈ cell colours m w, colours v i x = y
  · obtain ⟨v,hv,rfl⟩ := e
    rw [Bounds]
    have k := pairExtension a b space i fresh v
    rw [sameCell hv] at k
    refine le_trans (le_of_eq ?_) k
    rw [← forwardCell i x hv,slice,sum_filter]
    simp only [chance,mul_ite,mul_one,mul_zero]
    apply sum_congr rfl
    intro u _
    congr 1
  refine (Bounds.empty _ _ _ ?_).raise hc
  exact fun v hv mem => e ⟨v,hv,mem⟩

theorem finePair (a : Precise p A T) (b : Precise q A T) (ht : T+1 < n) (hA : 2 ≤ A) :
    Fresh (pair p q) colours T (1/((n:ℝ)-T-1)) := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  exact pairFresh (sharpCap a ht hA) (sharpCap b ht hA)
    (one_div_nonneg.mpr (by linarith))

theorem testedIdentity (a : Precise p A T) (b : Precise q A T) (ht : T+1 < n)
    (hA : 2 ≤ A) {i : Bool} {J : ℕ} {l : Script (Fin n)} (good : valid J i l)
    (ne : l ≠ []) (space : 2*l.length*k ≤ T) :
    prob (pair p q) (fun w => travel colours w l = 1) ≤
      ((l.length:ℝ)*((J:ℝ)+T)/((n:ℝ)-T-1))^k := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  have h := (finePair a b ht hA).identityRate (one_div_nonneg.mpr (by linarith))
    (by rw [Fintype.card_fin];omega) l good ne k space
  simpa only [toll,div_eq_mul_inv,one_mul,← mul_assoc] using h

end Ten.Inspection
end

#print axioms Ten.Inspection.agreeBounds
#print axioms Ten.Inspection.nextPrice
#print axioms Ten.Inspection.nearCap
#print axioms Ten.Inspection.sharpCap
#print axioms Ten.Inspection.pairCell
#print axioms Ten.Inspection.probNN
#print axioms Ten.Inspection.pairExtension
#print axioms Ten.Inspection.pairFresh
#print axioms Ten.Inspection.finePair
#print axioms Ten.Inspection.testedIdentity
end

section
/-!
# Pairs of scripts with the same colours and prescribed changes at differing positions
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype X] {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
def Single (J : ℕ) (g : Perm X) := (stalls g).card ≤ J

structure Match (J : ℕ) (g h : Perm X) : Prop where
  left : Single J g
  right : Single J h
  diff : g ≠ h → Single J (h⁻¹*g)

inductive Aligned {X : Type*} [Fintype X] (J : ℕ) :
    Bool → Bool → Script X → Script X → Prop
  | done (i : Bool) : Aligned J i i [] []
  | more {i j : Bool} {g h : Perm X} {u v : Script X}
      (pair : Match J g h) (tail : Aligned J (!i) j u v) :
      Aligned J i j ((i,g)::u) ((i,h)::v)

theorem Single.back (a : Single J g) : Single J g⁻¹ := by
  have e : stalls g⁻¹ = stalls g := by
    ext x
    simp only [stalls,mem_filter,mem_univ,true_and,Perm.inv_def]
    rw [symm_apply_eq,eq_comm]
  rwa [Single,e]

theorem Single.both (a : Single J g) : Match J g g :=
  ⟨a,a,fun ne => (ne rfl).elim⟩

theorem Aligned.ok (a : Aligned J i j u v) : valid J i u := by
  induction a with
  | done => exact trivial
  | more pair _ ih => exact ⟨rfl,pair.left,ih⟩

theorem Aligned.length (a : Aligned J i j u v) : u.length = v.length := by
  induction a with
  | done => rfl
  | more _ _ ih => simp [ih]

theorem Aligned.link (a : Aligned J i j u v) (b : Aligned J j k l z) :
    Aligned J i k (u++l) (v++z) := by
  induction a with
  | done => exact b
  | more pair _ ih => exact .more pair (ih b)

theorem matchStep (a : Match J g h) (i : Bool) :
    Aligned J i (!i) [(i,g)] [(i,h)] := .more a (.done _)

end Ten.Inspection
end

/-!
## Canceling the common suffix of two words leaves a nonempty alternating word
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype X] {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
omit [Fintype X] in
theorem jumpBack (F : Ω → Bool → Perm X) (i : Bool) (w : Ω) (h : Perm X) :
    jump F i h⁻¹ w = (jump F i h w)⁻¹ := by
  simp [jump,mul_assoc]

omit [Fintype X] in
theorem jumpMul (F : Ω → Bool → Perm X) (i : Bool) (w : Ω) (g h : Perm X) :
    jump F i (h*g) w = jump F i h w * jump F i g w := by
  simp [jump,mul_assoc]

theorem Aligned.difference (a : Aligned J i j u v) (ne : u ≠ v)
    (F : Ω → Bool → Perm X) :
    ∃ l : Script X, Aligned J i (!i) l l ∧ l ≠ [] ∧ l.length ≤ 2*u.length ∧
      ∀ w, travel F w l = (travel F w v)⁻¹ * travel F w u := by
  induction a with
  | done => exact (ne rfl).elim
  | @more i j g h u v pair tail ih =>
    by_cases same : u = v
    · subst v
      have diff : g ≠ h := fun e => ne (by rw [e])
      refine ⟨[(i,h⁻¹*g)],matchStep (pair.diff diff).both i,by simp,by simp only [List.length_cons,List.length_nil];omega,?_⟩
      intro w
      simp only [travel,one_mul,jumpMul,jumpBack,mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    obtain ⟨l,fit,_,le,law⟩ := ih same
    have a : Aligned J (!i) i l l := by simpa using fit
    refine ⟨(i,g)::(l++[(i,h⁻¹)]),.more pair.left.both
      (a.link (matchStep pair.right.back.both _)),by simp,?_,?_⟩
    · simp only [List.length_cons,List.length_append,List.length_nil]
      omega
    intro w
    rw [travel,travelAppend,travel,travel,travel,travel,one_mul,jumpBack,law,mul_inv_rev]
    simp only [mul_assoc]

end Ten.Inspection
end

/-!
## An explicit collision bound for a pair of prescribed magnitude patterns
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ} {L : Subgroup (Perm (Fin n))}
    {p q : Law L} {c η : ℝ} {s : Finset (Fin n)} {x y : Fin n}
variable {i j : Bool} {J m Q : ℕ} {u v : Script (Fin n)}
def risk (n J T Q : ℕ) := ((2*Q:ℕ):ℝ)*((J:ℝ)+T)/((n:ℝ)-T-1)

theorem riskNN (ht : T+1 < n) (J Q : ℕ) : 0 ≤ risk n J T Q := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  have pos : 0 < (n:ℝ)-T-1 := by linarith
  unfold risk
  positivity

theorem collisionBound (a : Precise p A T) (b : Precise q A T) (ht : T+1 < n)
    (hA : 2 ≤ A) (space : 4*Q*k ≤ T)
    (fit : Aligned J i j u v) (ne : u ≠ v) (short : u.length ≤ Q) :
    prob (pair p q) (fun w => travel colours w u = travel colours w v) ≤
      risk n J T Q ^ k := by
  obtain ⟨l,proper,nz,len,eq⟩ :=
    fit.difference ne (colours (L:=L))
  have len' : l.length ≤ 2*Q := by omega
  have n' : 2*l.length*k ≤ T :=
    (Nat.mul_le_mul_right k (show 2*l.length ≤ 4*Q by omega)).trans space
  refine (probMono (pair p q) ?_).trans ((testedIdentity a b ht hA proper.ok nz n').trans ?_)
  · intro w h
    rw [eq,h,inv_mul_cancel]
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  have pos : 0 < (n:ℝ)-T-1 := by linarith
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ pos.le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len') (by positivity)

end Ten.Inspection
end

/-!
## Signed jumps of magnitude one or two
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype X] {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
def size (h : Perm X) (d : Bool) := if d then h*h else h

def oriented (h : Perm X) (s d : Bool) := if s then (size h d)⁻¹ else size h d

theorem Single.root (a : Single J (h*h)) : Single J h := by
  apply le_trans (card_le_card ?_) a
  intro x hx
  rw [stalls,mem_filter] at hx ⊢
  exact ⟨hx.1,by rw [Perm.mul_apply,hx.2,hx.2]⟩

theorem Single.size (a : Single J (h*h)) (d : Bool) : Single J (Inspection.size h d) := by
  cases d
  · exact a.root
  exact a

theorem Single.oriented (a : Single J (h*h)) (s d : Bool) :
    Single J (Inspection.oriented h s d) := by
  cases s
  · exact a.size d
  exact (a.size d).back

theorem variations (a : Single J (h*h)) (s d d' : Bool) :
    Match J (oriented h s d) (oriented h s d') := by
  refine ⟨a.oriented _ _,a.oriented _ _,?_⟩
  intro ne
  have low := a.root
  have high := low.back
  cases s <;> cases d <;> cases d' <;> simp [oriented,size,mul_assoc] at ne ⊢ <;> assumption

omit [Fintype X] in
theorem distinguish (ne : h ≠ 1) (s : Bool) :
    Function.Injective (oriented h s) := by
  have e : h*h ≠ h := fun r => ne (mul_left_cancel (r.trans (mul_one h).symm))
  have t : h ≠ h*h := Ne.symm e
  have a : Function.Injective (size h) := by
    intro x y
    cases x <;> cases y <;> simp [size,e,t]
  cases s
  · exact a
  exact fun _ _ z => a (inv_injective z)

end Ten.Inspection
end

#print axioms Ten.Inspection.Single.back
#print axioms Ten.Inspection.Single.both
#print axioms Ten.Inspection.Aligned.ok
#print axioms Ten.Inspection.Aligned.length
#print axioms Ten.Inspection.Aligned.link
#print axioms Ten.Inspection.matchStep
#print axioms Ten.Inspection.jumpBack
#print axioms Ten.Inspection.jumpMul
#print axioms Ten.Inspection.Aligned.difference
#print axioms Ten.Inspection.riskNN
#print axioms Ten.Inspection.collisionBound
#print axioms Ten.Inspection.Single.root
#print axioms Ten.Inspection.Single.size
#print axioms Ten.Inspection.Single.oriented
#print axioms Ten.Inspection.variations
#print axioms Ten.Inspection.distinguish
end

section
/-!
# Expanding one block in the nested conjugates
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype X] {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
def expand (h : Perm X) (d : ℕ → Bool) : ℕ → Perm X → Script X
  | 0,g => [(false,g)]
  | r+1,g =>
    expand h d r (size h (d r)) ++
      ([(true,g)] ++ expand h d r (size h (d r))⁻¹)

theorem expandMatch (a : Single J (h*h)) (d : ℕ → Bool) (r : ℕ) {f g : Perm X}
    (b : Match J f g) :
    Aligned J false true (expand h d r f) (expand h d r g) := by
  induction r generalizing f g with
  | zero => exact matchStep b false
  | succ r ih =>
    rw [expand,expand]
    exact (ih (a.size (d r)).both).link
      ((matchStep b true).link (ih (a.size (d r)).back.both))

omit [Fintype X] in
theorem expandSize (h : Perm X) (d : ℕ → Bool) (r : ℕ) (g : Perm X) :
    (expand h d r g).length + 1 = 2*2^r := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    rw [expand,List.length_append,List.length_append,List.length_singleton,pow_succ]
    have x := ih (size h (d r))
    have y := ih (size h (d r))⁻¹
    omega

omit [Fintype X] in
theorem expandUnique (h : Perm X) (d : ℕ → Bool) (r : ℕ) :
    Function.Injective (expand h d r) := by
  intro f g e
  cases r with
  | zero => simpa [expand] using e
  | succ r =>
    rw [expand,expand] at e
    simpa using e

end Ten.Inspection
end

/-!
## Sign and magnitude records for runs of pairs of blocks
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype X] {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
abbrev Code (k : ℕ) := Fin k → Bool × Bool

def double (h : Perm X) (d : ℕ → Bool) (r : ℕ) (s a : Bool × Bool) : Script X :=
  expand h d r (oriented h s.1 a.1) ++ [(true,oriented h s.2 a.2)]

def script (h : Perm X) (d : ℕ → Bool) (r : ℕ) :
    {k : ℕ} → Code k → Code k → Script X
  | 0,_,_ => []
  | _+1,s,a => double h d r (s 0) (a 0) ++ script h d r (Fin.tail s) (Fin.tail a)

omit [Fintype X] in
theorem doubleLength (h : Perm X) (d : ℕ → Bool) (r : ℕ) (s a : Bool × Bool) :
    (double h d r s a).length = 2*2^r := by
  rw [double,List.length_append,List.length_singleton,expandSize]

omit [Fintype X] in
theorem scriptLength (h : Perm X) (d : ℕ → Bool) (r : ℕ) {k : ℕ} (s a : Code k) :
    (script h d r s a).length = k*(2*2^r) := by
  induction k with
  | zero => simp [script]
  | succ k ih =>
    rw [script,List.length_append,doubleLength,ih,Nat.succ_mul k,add_comm]

theorem doubleMatch (h2 : Single J (h*h)) (d : ℕ → Bool) (r : ℕ) (s a b : Bool × Bool) :
    Aligned J false false (double h d r s a) (double h d r s b) :=
  (expandMatch h2 d r (variations h2 _ _ _)).link (matchStep (variations h2 _ _ _) true)

theorem scriptMatch (h2 : Single J (h*h)) (d : ℕ → Bool) (r : ℕ) {k : ℕ} (s a b : Code k) :
    Aligned J false false (script h d r s a) (script h d r s b) := by
  induction k with
  | zero => exact .done _
  | succ k ih =>
    rw [script,script]
    exact (doubleMatch h2 d r _ _ _).link (ih _ _ _)

end Ten.Inspection
end

/-!
## Distinct magnitude records have distinct expanded scripts
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype X] {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
omit [Fintype X] in
theorem doubleUnique (ne : h ≠ 1) (d : ℕ → Bool) (r : ℕ) (s : Bool × Bool) :
    Function.Injective (double h d r s) := by
  intro a b e
  unfold double at e
  have eq : (expand h d r (oriented h s.1 a.1)).length =
      (expand h d r (oriented h s.1 b.1)).length :=
    Nat.add_right_cancel ((expandSize _ _ _ _).trans (expandSize _ _ _ _).symm)
  obtain ⟨u,v⟩ := List.append_inj e eq
  exact Prod.ext (distinguish ne _ (expandUnique _ _ _ u))
    (distinguish ne _ (by simpa using v))

omit [Fintype X] in
theorem scriptUnique (ne : h ≠ 1) (d : ℕ → Bool) (r : ℕ) {k : ℕ} (s : Code k) :
    Function.Injective (script h d r s) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro a b e
    rw [script,script] at e
    obtain ⟨x,y⟩ := List.append_inj e ((doubleLength _ _ _ _ _).trans
      (doubleLength _ _ _ _ _).symm)
    have first := doubleUnique ne _ _ _ x
    have rest := ih _ y
    calc
      a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail _).symm
      _ = Fin.cons (b 0) (Fin.tail b) := by rw [first,rest]
      _ = b := Fin.cons_self_tail _

end Ten.Inspection
end

/-!
## The conjugator represented by one expanded block
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
variable {Y : Type*} [Group Y]
def choose (g : Y) (d : Bool) : Y := if d then g*g else g
def choice (g : Y) (s d : Bool) : Y := if s then (choose g d)⁻¹ else choose g d

theorem chooseConj (x g : Y) (d : Bool) :
    choose (x⁻¹*g*x) d = x⁻¹*choose g d*x := by
  cases d <;> simp [choose,mul_assoc]

theorem choiceConj (x g : Y) (s d : Bool) :
    choice (x⁻¹*g*x) s d = x⁻¹*choice g s d*x := by
  cases s <;> cases d <;> simp [choice,choose,mul_assoc]

def frame (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool) (w : Ω) :
    ℕ → Perm X
  | 0 => F w false
  | r+1 => F w true * ((frame F h d w r)⁻¹ * size h (d r) * frame F h d w r)

def nested (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool) (w : Ω) (r : ℕ) :=
  (frame F h d w r)⁻¹ * h * frame F h d w r

theorem oneExpansion (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool) (w : Ω)
    (r : ℕ) (g : Perm X) :
    travel F w (expand h d r g) = (frame F h d w r)⁻¹ * g * frame F h d w r := by
  induction r generalizing g with
  | zero => simp [expand,travel,jump,frame]
  | succ r ih =>
    rw [expand,travelAppend,travelAppend,ih,ih]
    simp [travel,jump,frame,mul_assoc]

theorem nestedStep (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool) (w : Ω)
    (r : ℕ) :
    nested F h d w (r+1) =
      (choose (nested F h d w r) (d r))⁻¹ * jump F true h w *
       choose (nested F h d w r) (d r) := by
  rw [nested,frame,nested,chooseConj]
  simp only [jump,show size h (d r) = choose h (d r) from rfl,mul_inv_rev,mul_assoc]

end Ten.Inspection
end

/-!
## Evaluation in the two unexpanded generators and preservation by homomorphisms
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
variable {Y : Type*} [Group Y]
def move (a b : Y) (s z : Bool × Bool) := choice a s.2 z.2 * choice b s.1 z.1

def run (a b : Y) : {k : ℕ} → Code k → Code k → Y
  | 0,_,_ => 1
  | _+1,s,z => run a b (Fin.tail s) (Fin.tail z) * move a b (s 0) (z 0)

theorem doubleTravel (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool)
    (w : Ω) (r : ℕ) (s z : Bool × Bool) :
    travel F w (double h d r s z) = move (jump F true h w) (nested F h d w r) s z := by
  rw [double,travelAppend,travel,travel,one_mul,oneExpansion,move,jump,jump,nested,choiceConj,choiceConj]
  rfl

theorem allTravel (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool)
    (w : Ω) (r : ℕ) {k : ℕ} (s z : Code k) :
    travel F w (script h d r s z) = run (jump F true h w) (nested F h d w r) s z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [script,travelAppend,doubleTravel,ih,run]

theorem mapChoice {H : Type*} [Group H] (f : Y →* H) (a : Y) (s z : Bool) :
    f (choice a s z) = choice (f a) s z := by
  cases s <;> cases z <;> simp [choice,choose]

theorem mapRun {H : Type*} [Group H] (f : Y →* H) (a b : Y) {k : ℕ} (s z : Code k) :
    f (run a b s z) = run (f a) (f b) s z := by
  induction k with
  | zero => exact map_one _
  | succ k ih =>
    rw [run,run,map_mul,ih,move,move,map_mul,mapChoice,mapChoice]

end Ten.Inspection
end

#print axioms Ten.Inspection.expandMatch
#print axioms Ten.Inspection.expandSize
#print axioms Ten.Inspection.expandUnique
#print axioms Ten.Inspection.doubleLength
#print axioms Ten.Inspection.scriptLength
#print axioms Ten.Inspection.doubleMatch
#print axioms Ten.Inspection.scriptMatch
#print axioms Ten.Inspection.doubleUnique
#print axioms Ten.Inspection.scriptUnique
#print axioms Ten.Inspection.chooseConj
#print axioms Ten.Inspection.choiceConj
#print axioms Ten.Inspection.oneExpansion
#print axioms Ten.Inspection.nestedStep
#print axioms Ten.Inspection.doubleTravel
#print axioms Ten.Inspection.allTravel
#print axioms Ten.Inspection.mapChoice
#print axioms Ten.Inspection.mapRun
end

section
/-!
# Counting collisions over all signs and all pairs of magnitudes
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {J r : ℕ} {i j k : Bool} {g h : Perm X}
    {u v l z : Script X}
variable {Y : Type*} [Group Y]
def distinct (a b : Y) (k : ℕ) : Prop := ∀ s : Code k, Function.Injective (run a b s)

theorem liftDistinct {H : Type*} [Group H] (f : Y →* H) (a b : Y) {k : ℕ}
    (ok : distinct (f a) (f b) k) : distinct a b k := by
  intro s u v e
  have k := congrArg f e
  rw [mapRun,mapRun] at k
  exact ok _ k

theorem cardCode (k : ℕ) : Fintype.card (Code k) = 4^k := by
  simp [Code]

theorem codeCount (k : ℕ) : Fintype.card (Code k × Code k × Code k) = 64^k := by
  rw [Fintype.card_prod,Fintype.card_prod,cardCode,← mul_pow,← mul_pow]
  rfl

end Ten.Inspection
end

/-!
## The entire set of magnitude records is injective at every orientation
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ} {L : Subgroup (Perm (Fin n))}
    {p q : Law L} {c η : ℝ} {s : Finset (Fin n)} {x y : Fin n}
variable {i j : Bool} {J m Q : ℕ} {u v : Script (Fin n)}
theorem girth (f : Precise p A T) (g : Precise q A T) (ht : T+1 < n)
    (hA : 2 ≤ A) (h : Perm (Fin n)) (h2 : Single J (h*h)) (ne : h ≠ 1)
    (d : ℕ → Bool) (r : ℕ) (len : k*(2*2^r) ≤ Q) (space : 4*Q*k ≤ T) :
    prob (pair p q) (fun w =>
      ¬ distinct (jump colours true h w) (nested colours h d w r) k) ≤
      (64*risk n J T Q)^k := by
  let bad (z : Code k × Code k × Code k) (w : L × L) :=
    z.2.1 ≠ z.2.2 ∧ travel colours w (script h d r z.1 z.2.1) =
      travel colours w (script h d r z.1 z.2.2)
  have cap (z : Code k × Code k × Code k) : prob (pair p q) (bad z) ≤ risk n J T Q^k := by
    obtain ⟨s,a,b⟩ := z
    by_cases eq : a = b
    · exact ((Bounds.empty (pair p q) univ (bad (s,a,b)) (fun _ _ e => e.1 eq)).raise
        (pow_nonneg (riskNN ht J Q) k)).cost
    refine (probMono _ (A:=bad (s,a,b)) (B:=fun w => travel colours w (script h d r s a) = travel colours w (script h d r s b)) (fun _ e => e.2)).trans ?_
    exact collisionBound f g ht hA space (scriptMatch h2 d r s a b)
      (fun e => eq (scriptUnique ne d r s e)) ((scriptLength _ _ _ _ _).trans_le len)
  refine (probBound (pair p q) (B:=bad) univ ?_).trans
    ((sum_le_sum fun z _ => cap z).trans_eq ?_)
  · intro w fail
    unfold distinct Function.Injective at fail
    push Not at fail
    obtain ⟨s,a,b,eq,diff⟩ := fail
    exact ⟨(s,a,b),mem_univ _,diff,by simpa only [allTravel] using eq⟩
  rw [sum_const,nsmul_eq_mul,card_univ,codeCount,Nat.cast_pow,Nat.cast_ofNat,mul_pow]

end Ten.Inspection
end

#print axioms Ten.Inspection.liftDistinct
#print axioms Ten.Inspection.cardCode
#print axioms Ten.Inspection.codeCount
#print axioms Ten.Inspection.girth
end

section
/-!
# The four signed jumps have a uniform lower spectral bound

The elementary identity on three orbit points also gives the factor of
three for the squared cost of the successive conjugations.
-/

open Equiv Finset Ten.Harmonic Ten.Reload Ten.Charge Ten.SquaresOfRows
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Inspection

variable {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Acting G E) (x : E) (a b : G) {R : ℝ} {P : E →ₗ[ℝ] E}
def block (a : G) := sample fun z : Bool × Bool => choice a z.1 z.2

theorem blockMean (f : G → ℝ) :
    ∑ g, (block a).w g * f g = (f a + f (a*a) + f a⁻¹ + f (a*a)⁻¹)/4 := by
  rw [block,sampled]
  simp [U,Fintype.sum_prod_type,choice,choose]
  ring

theorem blockRev : (block a).rev = block a := by
  apply Coupon.meanExt
  intro f
  rw [Law.mean_rev,blockMean,blockMean]
  simp only [inv_inv]
  ring

theorem blockEnergy :
    4*D (ρ.walk (block a)) x =
      ‖ρ.act a x-x‖^2 + ‖ρ.act (a*a) x-x‖^2 := by
  have h := ρ.energy (block a) x
  rw [blockMean,ρ.reverse a,ρ.reverse (a*a)] at h
  linarith only [h]

omit [Fintype G] in
theorem twoPower :
    2*‖ρ.act a x-x‖^2 + ‖ρ.act (a*a) x-x‖^2 ≤ 9*‖x‖^2 := by
  have e : ⟪ρ.act (a*a) x,ρ.act a x⟫ = ⟪ρ.act a x,x⟫ := by
    rw [ρ.prod]
    exact ρ.preserves a (ρ.act a x) x
  have h := sq_nonneg ‖ρ.act (a*a) x + ρ.act a x + x‖
  simp only [norm_add_sq_real,inner_add_left,ρ.norm,e] at h
  simp only [norm_sub_sq_real,ρ.norm]
  linarith only [h]

theorem blockBound : D (ρ.walk (block a)) x ≤ (7/4)*‖x‖^2 := by
  have h := sq_nonneg ‖ρ.act (a*a) x + x‖
  have k : ‖ρ.act (a*a) x-x‖^2 ≤ 4*‖x‖^2 := by
    rw [norm_add_sq_real,ρ.norm] at h
    rw [norm_sub_sq_real,ρ.norm]
    linarith only [h]
  linarith only [k,blockEnergy ρ x a,twoPower ρ x a,sq_nonneg ‖x‖]

end Ten.Inspection
end

/-!
## A linear cost in mean square for the entire word
-/

open Equiv Finset Ten.Harmonic Ten.Reload Ten.Charge Ten.SquaresOfRows
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Inspection

variable {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Acting G E) (x : E) (a b : G) {R : ℝ} {P : E →ₗ[ℝ] E}
theorem recoverPrice (sym : Sym P) (low : ∀ y, D P y ≤ (7/4)*‖y‖^2) :
    Cost P x (5*D P x) := by
  apply sym.recover
  intro u
  have e : 9*D P (u-x) + 72*D P x - 8*D P u = D P (u-(9:ℝ) • x) := by
    unfold D
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right]
    ring
  unfold F
  linarith only [e,sym.pos (u-(9:ℝ) • x),sym.pos x,low (u-x),sq_nonneg ‖u-x‖]

theorem blockCost (ha : (ρ.gauge x).dist a ≤ R) :
    Cost (ρ.walk (block a)) x (10*R^2) := by
  refine (recoverPrice x (ρ.sym _ (blockRev a)) (fun y => blockBound ρ y a)).weaken ?_
  change ‖ρ.act a x-x‖ ≤ R at ha
  have h := ρ.triangle a a x
  linarith only [blockEnergy ρ x a,pow_le_pow_left₀ (norm_nonneg _) ha 2,
    pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add ha ha)) 2,sq_nonneg R]

def alternation (a b : G) (k : ℕ) := ((block a).prod (block b)).power k

theorem runBudget (k : ℕ) (ha : (ρ.gauge x).dist a ≤ R) (hb : (ρ.gauge x).dist b ≤ R) :
    ρ.rmsSq x (alternation a b k) ≤ 80*k*R^2 := by
  have h := ((blockCost ρ x a ha).prod (blockCost ρ x b hb)).power k
  rw [Acting.rmsIdentity,alternation,Acting.walkPow,Acting.walkProd]
  linarith only [h.energy]

end Ten.Inspection
end

/-!
## Drawing signs and sizes separately in each successive pair
-/

open Equiv Finset Ten.Harmonic Ten.Reload Ten.Charge Ten.SquaresOfRows
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Inspection

variable {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Acting G E) (x : E) (a b : G) {R : ℝ} {P : E →ₗ[ℝ] E}
abbrev Bits := Bool × Bool

def peel (k : ℕ) : Code (k+1) × Code (k+1) ≃ (Code k × Code k) × (Bits × Bits) where
  toFun z := ((Fin.tail z.1,Fin.tail z.2),
    (((z.1 0).2,(z.2 0).2),((z.1 0).1,(z.2 0).1)))
  invFun t := (Fin.cons (α:=fun _ => Bits) (t.2.2.1,t.2.1.1) t.1.1,
    Fin.cons (α:=fun _ => Bits) (t.2.2.2,t.2.1.2) t.1.2)
  left_inv := by intro z; simp only [Prod.mk.eta,Fin.cons_self_tail]
  right_inv := by intro z; simp only [Fin.tail_cons,Fin.cons_zero,Prod.mk.eta]

theorem blockPair (f : G → ℝ) :
    ∑ g, ((block a).prod (block b)).w g * f g =
    U fun y : Bits × Bits => f (choice a y.1.1 y.1.2 * choice b y.2.1 y.2.2) := by
  rw [U_prod,Law.mean_prod,block,block,sampled]
  exact congrArg U (funext fun z => sampled _ _)

theorem recordPair (k : ℕ) (f : G → ℝ) :
    ∑ g, (alternation a b k).w g * f g =
    U fun y : Code k × Code k => f (run a b y.1 y.2) := by
  induction k generalizing f with
  | zero =>
    simp only [alternation,Law.power,run,U_const]
    simp [Law.unitLaw]
  | succ k ih =>
    have h : alternation a b (k+1) = (alternation a b k).prod ((block a).prod (block b)) := by
      rw [alternation,Law.powerPair,alternation,Law.power,Law.power,Coupon.unitRight]
    rw [h,Law.mean_prod,ih]
    let w (z : (Code k × Code k) × (Bits × Bits)) :=
      f (run a b z.1.1 z.1.2 * (choice a z.2.1.1 z.2.1.2 * choice b z.2.2.1 z.2.2.2))
    rw [U_equiv (peel k) (fun y => f (run a b y.1 y.2)) w (fun _ => rfl),U_prod w]
    exact congrArg U (funext fun z => blockPair a b (fun g => f (run a b z.1 z.2 * g)))

theorem recordMean (k : ℕ) (f : G → ℝ) :
    ∑ g, (alternation a b k).w g * f g =
    U fun s : Code k => U fun z : Code k => f (run a b s z) :=
  (recordPair a b k f).trans (U_prod _)

end Ten.Inspection
end

#print axioms Ten.Inspection.blockMean
#print axioms Ten.Inspection.blockRev
#print axioms Ten.Inspection.blockEnergy
#print axioms Ten.Inspection.twoPower
#print axioms Ten.Inspection.blockBound
#print axioms Ten.Inspection.recoverPrice
#print axioms Ten.Inspection.blockCost
#print axioms Ten.Inspection.runBudget
#print axioms Ten.Inspection.blockPair
#print axioms Ten.Inspection.recordPair
#print axioms Ten.Inspection.recordMean
end

section
/-!
# An averaging choice and an inclusive half bound, even for zero budget
-/

open Finset Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X : Type*} [Fintype X] [Nonempty X]
theorem smallAt {f : X → ℝ} {B : ℝ} (h : U f ≤ B) : ∃ i, f i ≤ B := by
  have p : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have u : ∑ i, f i ≤ ∑ _ : X, B := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact (div_le_iff₀ p).mp h
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty u
  exact ⟨i,hi⟩

theorem halfCount {f : X → ℝ} {B : ℝ} (nn : ∀ i, 0 ≤ f i) (h : U f ≤ B) :
    Fintype.card X ≤ 2*(univ.filter fun i => f i ≤ 2*B).card := by
  let good (i : X) := f i ≤ 2*B
  let bad := univ.filter fun i => ¬ good i
  have split : (univ.filter good).card + bad.card = Fintype.card X :=
    (card_filter_add_card_filter_not good).trans card_univ
  have p : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have nb := (U_nn nn).trans h
  change Fintype.card X ≤ 2*(univ.filter good).card
  by_contra! sm
  have big : Fintype.card X < 2*bad.card := by omega
  have ne : bad.Nonempty := card_pos.mp (by omega)
  have fail : ∑ _ ∈ bad, 2*B < ∑ i ∈ bad, f i :=
    sum_lt_sum_of_nonempty ne fun i hi => lt_of_not_ge (mem_filter.mp hi).2
  rw [sum_const,nsmul_eq_mul] at fail
  have cost := sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun i _ _ => nn i)
  have b' : (Fintype.card X:ℝ) < 2*bad.card := by exact_mod_cast big
  linarith only [(div_le_iff₀ p).mp h,fail,cost,mul_le_mul_of_nonneg_right b'.le nb]

end Ten.Inspection
end

/-!
## The longest successful test suffices for all smaller levels
-/

open Finset Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Y : Type*} [Group Y] {a b : Y} {j k : ℕ}

def pad (s : Code k) : Code (k+1) := Fin.cons (α:=fun _ => Bits) (false,false) s

theorem distinct.prev (h : distinct a b (k+1)) : distinct a b k := by
  intro s u v e
  have p : run a b (pad s) (pad u) = run a b (pad s) (pad v) := by
    simp only [run,pad,Fin.tail_cons,Fin.cons_zero,e]
  have q := congrArg (Fin.tail (α:=fun _ : Fin (k+1) => Bits)) (h (pad s) p)
  simpa only [pad,Fin.tail_cons] using q

theorem distinct.shorter (h : distinct a b k) (le : j ≤ k) : distinct a b j := by
  induction k, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih h.prev

end Ten.Inspection
end

/-!
## Turning the expected energy into a set of distinct short elements
-/

open Equiv Finset Ten.Harmonic Ten.Reload Ten.Charge Ten.SquaresOfRows
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Inspection

variable {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Acting G E) (x : E) (a b : G) {R : ℝ} {P : E →ₗ[ℝ] E}
theorem largeBall {k : ℕ} (inj : distinct a b k)
    (ha : (ρ.gauge x).dist a ≤ R) (hb : (ρ.gauge x).dist b ≤ R) :
    ∃ V : Finset G, 4^k ≤ 2*V.card ∧
      ∀ g ∈ V, (ρ.gauge x).dist g ^ 2 ≤ 160*k*R^2 := by
  let F (g : G) := (ρ.gauge x).dist g ^ 2
  have avg : (U fun s : Code k => U fun z : Code k => F (run a b s z)) ≤ 80*k*R^2 :=
    (recordMean a b k F).symm.trans_le (runBudget ρ x a b k ha hb)
  obtain ⟨s,hs⟩ := smallAt avg
  let B := univ.filter fun z : Code k => F (run a b s z) ≤ 2*(80*k*R^2)
  refine ⟨B.image (run a b s),?_,?_⟩
  · rw [card_image_of_injective _ (inj s),←cardCode]
    exact halfCount (fun _ => sq_nonneg _) hs
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact (mem_filter.mp hz).2.trans_eq (by ring)

end Ten.Inspection
end

/-!
## One collision test pays for the entire range of tuple lengths
-/

open Equiv Finset Ten.Harmonic Ten.Reload Ten.SquaresOfRows
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Inspection

variable {n D d : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {x : E} {a b : H} {R Z : ℝ}
def depth (n D : ℕ) := 3*D*digits n

theorem bookSize (n : ℕ) (hd : 1 ≤ d) : 2*n^(3*d) ≤ 4^depth n d := by
  have p : 1 ≤ depth n d :=
    Nat.one_le_iff_ne_zero.mpr (by unfold depth digits; positivity)
  have e : n^(3*d) ≤ 2^depth n d := by
    unfold depth
    rw [mul_comm (3*d),pow_mul 2]
    exact Nat.pow_le_pow_left (covers n) _
  have h : 2 ≤ 2^depth n d := (show 2 ≤ (2:ℕ)^1 by norm_num).trans
    (Nat.pow_le_pow_right (by decide) p)
  exact (Nat.mul_le_mul h e).trans_eq (by rw [←mul_pow,show (2:ℕ)*2=4 from rfl])

theorem distinct.plentiful (inj : distinct a b (depth n D))
    (ha : (ρ.gauge x).dist a ≤ R) (hb : (ρ.gauge x).dist b ≤ R)
    (hz : 480*digits n*R^2 ≤ Z) (hd : 1 ≤ d) (dd : d ≤ D) :
    Plentiful ρ x d Z := by
  have sm : depth n d ≤ depth n D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dd)
  obtain ⟨V,v,short⟩ := largeBall ρ x a b (inj.shorter sm) ha hb
  refine ⟨V,fun g hg => (short g hg).trans ?_,?_⟩
  · unfold depth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg d)]
  have count : n^(3*d) ≤ V.card := by have := (bookSize n hd).trans v; omega
  exact_mod_cast count

end Ten.Inspection
end

/-!
## Extending a low-level trace with just two elements and one word test
-/

open Equiv Finset Ten.Harmonic Ten.Reload Ten.SquaresOfRows Filter Real
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Inspection

universe u

theorem amplify (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {n : ℕ} {H : Subgroup (Perm (Fin n))}
      {L : Subgroup (Perm (Fin m))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : H →* L) (ρ : Acting H E) (ξ : E) {s D b : ℕ} {Z R : ℝ}
      {e : Fin m ↪ Fin n} {u v : H}, Restricts φ e → 99*n ≤ 100*m →
      (1000*log m)^2 ≤ s → 1 ≤ s → s ≤ D → 1000*D ≤ m → 2*D^2 ≤ m →
      Holds φ ρ ξ s (s*Z) → distinct u v (depth n D) →
      (ρ.gauge ξ).dist u ≤ R → (ρ.gauge ξ).dist v ≤ R →
      480*digits n*R^2 ≤ Z → 100*b ≤ D →
      ShortWide (ρ.gauge ξ) (2*√(D*Z)) ∨
        ∃ p : Law H, p.rev = p ∧ Precise (p.map φ) A b ∧
          ρ.rmsSq ξ p ≤ D*Z*(n:ℝ)^ε := by
  filter_upwards [largeSetLaw.{u} A he] with m h
  intro n H L E _ _ φ ρ ξ s D b Z R e u v res big base hs sd small few start inj ha hb hz top
  exact h φ ρ ξ res big base hs sd small few (le_trans (by positivity) hz)
    start (fun _ hd dd => inj.plentiful ha hb hz (hs.trans hd) dd) top

end Ten.Inspection
end

#print axioms Ten.Inspection.smallAt
#print axioms Ten.Inspection.halfCount
#print axioms Ten.Inspection.distinct.prev
#print axioms Ten.Inspection.distinct.shorter
#print axioms Ten.Inspection.largeBall
#print axioms Ten.Inspection.bookSize
#print axioms Ten.Inspection.distinct.plentiful
#print axioms Ten.Inspection.amplify
end
