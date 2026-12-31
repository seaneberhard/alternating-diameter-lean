import Ten.WordVolume
import Ten.RetainedCollisions

section
/-!
# Multiplying the prices of several prescribed answers
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype Ω] {p : Law Ω} {A B : Ω → Prop} {c d : ℝ}
    {F : Ω → Bool → Perm X} {m : Mask X} {w v : Ω} {i : Bool} {x y : X} {T : ℕ}
theorem Bounds.subset {S V : Finset Ω} (cover : ∀ u ∈ S, A u → u ∈ V)
    (sub : V ⊆ S) (a : Bounds p V c A) (hc : 0 ≤ c) (b : Bounds p S d (· ∈ V)) :
    Bounds p S (c*d) A := by
  unfold Bounds
  have e : ∑ u ∈ S, p.w u * chance (A u) = ∑ u ∈ V, p.w u * chance (A u) := by
    symm
    refine sum_subset sub ?_
    intro u us uv
    have hn : ¬ A u := fun h => uv (cover u us h)
    simp [chance,hn]
  have v : ∑ u ∈ V, p.w u ≤ d * ∑ u ∈ S, p.w u := by
    have h : S.filter (· ∈ V) = V :=
      Finset.ext fun u => mem_filter.trans (and_iff_right_of_imp (fun t => sub t))
    rw [← h,sum_filter]
    simpa only [Bounds,chance,mul_ite,mul_one,mul_zero] using b
  rw [e,mul_assoc]
  exact le_trans a (mul_le_mul_of_nonneg_left v hc)

theorem ownCell (F : Ω → Bool → Perm X) (m : Mask X) (w : Ω) : w ∈ cell F m w :=
  memCell.mpr fun _ _ _ => rfl

theorem Fresh.bundle [Fintype X] (h : Fresh p F T c) (hc : 0 ≤ c)
    (s : Finset X) (ht : width m + s.card ≤ T) (new : ∀ x ∈ s, x ∉ m i)
    (force : ∀ u ∈ cell F m w, A u → ∀ x ∈ s, F w i x = F u i x) :
    Bounds p (cell F m w) (c^s.card) A := by
  induction s using Finset.induction_on generalizing m with
  | empty => simp only [card_empty,pow_zero];exact Bounds.top _ _ _
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx,pow_succ]
    rw [card_insert_of_notMem hx] at ht
    have seen (u : Ω) : u ∈ cell F (add m i x) w ↔ u ∈ cell F m w ∧ F w i x = F u i x := by
      rw [memCell,memCell,observe]
    refine Bounds.subset (V:=cell F (add m i x) w)
      (fun u e a => (seen _).mpr ⟨e,force u e a x (mem_insert_self _ _)⟩)
      (fun u e => ((seen u).mp e).1) ?_ (pow_nonneg hc _) ?_
    · apply ih
      · have := oneWidth m i x; omega
      · intro y ey
        have ne : y ≠ x := fun eq => hx (eq ▸ ey)
        rw [add,ite_eq_left rfl,mem_insert,or_iff_right ne]
        exact new y (mem_insert_of_mem ey)
      intro u e a y ey
      exact force u ((seen u).mp e).1 a y (mem_insert_of_mem ey)
    refine (h m w i x (F w i x) (by omega) (new x (mem_insert_self _ _))).restrict ?_
    exact fun u _ e => ((seen u).mp e).2.symm

end Ten.Inspection
end

/-!
## Conditioning on any observations determined by their recorded answers
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype Ω] {p : Law Ω} {A B : Ω → Prop} {c d : ℝ}
    {F : Ω → Bool → Perm X} {m : Mask X} {w v : Ω} {i : Bool} {x y : X} {T : ℕ}
def Stopped (F : Ω → Bool → Perm X) (M : Ω → Mask X) : Prop :=
  ∀ w v, Same F (M w) w v → M v = M w

theorem stoppedCell {M : Ω → Mask X} (h : Stopped F M) (w : Ω) :
    slice univ (fun v => cell F (M v) v) (cell F (M w) w) = cell F (M w) w := by
  ext v
  simp only [slice,mem_filter,mem_univ,true_and]
  constructor
  · intro e
    rw [← e]
    exact ownCell _ _ _
  intro e
  rw [h w v (memCell.mp e)]
  exact sameCell e

theorem Bounds.condition {M : Ω → Mask X} (h : Stopped F M)
    (hc : 0 ≤ c) (check : ∀ w, A w → Bounds p (cell F (M w) w) c A) :
    prob p A ≤ c := by
  apply Bounds.cost
  apply Bounds.combine (fun v => cell F (M v) v)
  intro w _
  rw [stoppedCell h]
  by_cases some : ∃ v ∈ cell F (M w) w, A v
  · obtain ⟨v,mem,hv⟩ := some
    have a := check v hv
    rwa [h w v (memCell.mp mem),sameCell mem] at a
  exact (Bounds.empty _ _ _ (fun v e u => some ⟨v,e,u⟩)).raise hc

end Ten.Inspection
end

/-!
## Union of histories and observation of all positions in one colour
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
def bothMasks (m m' : Mask X) : Mask X := fun j => m j ∪ m' j

def onlyAt (i : Bool) (z : Finset X) : Mask X := fun j => if j = i then z else ∅

theorem joined : Same F (bothMasks m m') w v ↔ Same F m w v ∧ Same F m' w v := by
  unfold Same bothMasks
  constructor
  · intro a
    exact ⟨fun i x e => a i x (mem_union_left _ e),fun i x e => a i x (mem_union_right _ e)⟩
  rintro ⟨a,b⟩ i x hx
  exact (mem_union.mp hx).elim (a i x) (b i x)

theorem tinted : Same F (onlyAt i z) w v ↔ ∀ x ∈ z, F w i x = F v i x := by
  constructor
  · exact fun a x e => a i x (by simpa [onlyAt] using e)
  intro a j x e
  by_cases same : j = i
  · subst j
    exact a x (by simpa [onlyAt] using e)
  simp [onlyAt,same] at e

theorem widthMerge (m m' : Mask X) : width (bothMasks m m') ≤ width m + width m' := by
  simp only [width,bothMasks]
  have a := card_union_le (m false) (m' false)
  have b := card_union_le (m true) (m' true)
  omega

theorem widthOnly (i : Bool) (z : Finset X) : width (onlyAt i z) = z.card := by
  cases i <;> simp [onlyAt,width]

theorem atOwn (i : Bool) (z : Finset X) : onlyAt i z i = z := by simp [onlyAt]

theorem Stopped.merge {M N : Ω → Mask X} (a : Stopped F M) (b : Stopped F N) :
    Stopped F (fun w => bothMasks (M w) (N w)) := by
  intro w v e
  exact congrArg₂ bothMasks (a w v (joined.mp e).1) (b w v (joined.mp e).2)

end Ten.Inspection
end

/-!
## A word on several starting points reveals at most two answers per jump and per point
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
def arrive (F : Ω → Bool → Perm X) (w : Ω) (z : Finset X) (l : Script X) :=
  z.image (travel F w l)

theorem sameSize (F : Ω → Bool → Perm X) (w : Ω) (z : Finset X) (l : Script X) :
    (arrive F w z l).card = z.card := card_image_of_injective _ (travel _ _ _).injective

def footprint (F : Ω → Bool → Perm X) (w : Ω) : Finset X → Script X → Mask X
  | _, [] => blank X
  | z,(i,g)::l =>
      let t := z.image (jump F i g w)
      bothMasks (onlyAt i (z ∪ t)) (footprint F w t l)

theorem footprintBound (F : Ω → Bool → Perm X) (w : Ω) (z : Finset X) (l : Script X) :
    width (footprint F w z l) ≤ 2*l.length*z.card := by
  induction l generalizing z with
  | nil => simp [footprint,startWidth]
  | cons e l ih =>
    obtain ⟨i,g⟩ := e
    let t := z.image (jump F i g w)
    have ht : t.card = z.card := card_image_of_injective _ (jump _ _ _ _).injective
    rw [footprint,List.length_cons]
    refine (widthMerge _ _).trans ?_
    rw [widthOnly]
    refine (Nat.add_le_add (card_union_le z t) (ih t)).trans ?_
    rw [ht]
    exact le_of_eq (by ring)

end Ten.Inspection
end

#print axioms Ten.Inspection.Bounds.subset
#print axioms Ten.Inspection.ownCell
#print axioms Ten.Inspection.Fresh.bundle
#print axioms Ten.Inspection.stoppedCell
#print axioms Ten.Inspection.Bounds.condition
#print axioms Ten.Inspection.joined
#print axioms Ten.Inspection.tinted
#print axioms Ten.Inspection.widthMerge
#print axioms Ten.Inspection.widthOnly
#print axioms Ten.Inspection.atOwn
#print axioms Ten.Inspection.Stopped.merge
#print axioms Ten.Inspection.sameSize
#print axioms Ten.Inspection.footprintBound
end

section
/-!
# Agreement on the two colours of the record determines the evaluated word
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
theorem fixedJump (a : Same F (onlyAt i (z ∪ z.image (jump F i g w))) w v) :
    ∀ x ∈ z, jump F i g v x = jump F i g w x := by
  intro x hx
  have q := tinted.mp a
  apply (jumpEq _ _ _ _ _ _).mpr
  rw [← q x (mem_union_left _ hx),
    ← q _ (mem_union_right _ (mem_image_of_mem _ hx)),jumpImage]

theorem prefixAgrees (a : Same F (footprint F w z l) w v) :
    footprint F v z l = footprint F w z l ∧ ∀ x ∈ z, travel F v l x = travel F w l x := by
  induction l generalizing z with
  | nil => simp [footprint,travel]
  | cons e l ih =>
    obtain ⟨i,g⟩ := e
    rw [footprint] at a
    obtain ⟨e,b⟩ := joined.mp a
    have fixed := fixedJump e
    have imageEq := Finset.image_congr fixed
    obtain ⟨recEq,k⟩ := ih b
    constructor
    · rw [footprint,footprint,imageEq,recEq]
    intro x hx
    rw [travel,travel,Perm.mul_apply,Perm.mul_apply,fixed x hx]
    exact k _ (mem_image_of_mem _ hx)

theorem arriveAgrees (a : Same F (footprint F w z l) w v) :
    arrive F v z l = arrive F w z l := Finset.image_congr (prefixAgrees a).2

theorem stoppedPrefix (F : Ω → Bool → Perm X) (z : Finset X) (l : Script X) :
    Stopped F (fun w => footprint F w z l) :=
  fun _ _ a => (prefixAgrees a).1

end Ten.Inspection
end

/-!
## Reveal both prefixes and the first list of source coordinates, stopping before the last different jump
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
def stopping (F : Ω → Bool → Perm X) (z : Finset X) (l u : Script X) (i : Bool) (w : Ω) :=
  bothMasks (bothMasks (footprint F w z l) (footprint F w z u)) (onlyAt i (arrive F w z l))

theorem stableStop (F : Ω → Bool → Perm X) (z : Finset X) (l u : Script X) (i : Bool) :
    Stopped F (stopping F z l u i) := by
  intro w v a
  obtain ⟨b,_⟩ := joined.mp a
  obtain ⟨c,d⟩ := joined.mp b
  rw [stopping,stopping,(prefixAgrees c).1,(prefixAgrees d).1,arriveAgrees c]

theorem pricedStop (F : Ω → Bool → Perm X) (z : Finset X) (l u : Script X)
    (i : Bool) (w : Ω) :
    width (stopping F z l u i w) + (arrive F w z u).card ≤
      (2*l.length + 2*u.length + 2)*z.card := by
  unfold stopping
  refine (Nat.add_le_add_right ((widthMerge _ _).trans (Nat.add_le_add_right
    ((widthMerge _ _).trans (Nat.add_le_add (footprintBound F w z l) (footprintBound F w z u)))
    _)) _).trans ?_
  rw [widthOnly,sameSize,sameSize]
  exact le_of_eq (by ring)

theorem stopMem : x ∈ stopping F z l u i w i ↔
    (x ∈ footprint F w z l i ∨ x ∈ footprint F w z u i) ∨ x ∈ arrive F w z l := by
  simp only [stopping,bothMasks,mem_union,atOwn]

end Ten.Inspection
end

/-!
## On a collision, the final source coordinates in the second word are prescribed and fresh
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
def linesUp (F : Ω → Bool → Perm X) (z : Finset X) (l u : Script X)
    (i : Bool) (g : Perm X) (w : Ω) :=
  ∀ x ∈ z, F w i (travel F w u x) = g (F w i (travel F w l x))

def unused (F : Ω → Bool → Perm X) (z : Finset X) (l : Script X) (i : Bool) (w : Ω) :=
  ∀ y ∈ arrive F w z l, y ∉ footprint F w z l i

def reserved (F : Ω → Bool → Perm X) (z : Finset X) (l : Script X)
    (i : Bool) (g : Perm X) (w : Ω) :=
  ∀ y ∈ arrive F w z l, ∀ x ∈ footprint F w z l i ∪ arrive F w z l, F w i x ≠ g (F w i y)

theorem linesUp.fresh (e : linesUp F z l u i g w) (a : reserved F z l i g w)
    (b : unused F z u i w) : ∀ x ∈ arrive F w z u, x ∉ stopping F z l u i w i := by
  intro x hx mem
  have seen : x ∈ footprint F w z l i ∪ arrive F w z l := by
    rcases stopMem.mp mem with (h|h)|h
    · exact mem_union_left _ h
    · exact (b x hx h).elim
    exact mem_union_right _ h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact a _ (mem_image_of_mem _ hy) _ seen (e y hy)

theorem linesUp.forced (e : linesUp F z l u i g w) (a : Same F (stopping F z l u i w) w v)
    (b : linesUp F z l u i g v) :
    ∀ x ∈ arrive F w z u, F w i x = F v i x := by
  obtain ⟨r,t⟩ := joined.mp a
  obtain ⟨r1,r2⟩ := joined.mp r
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have p := b y hy
  rw [(prefixAgrees r2).2 y hy,(prefixAgrees r1).2 y hy,
    ← (tinted.mp t) _ (mem_image_of_mem _ hy)] at p
  exact (e y hy).trans p.symm

end Ten.Inspection
end

/-!
## An exact conditional price for matching the final jump simultaneously at all starting points
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable [Fintype X] [Fintype Ω] {p : Law Ω} {T : ℕ} {c : ℝ} {A : Ω → Prop}

theorem Fresh.prefixPrice (a : Fresh p F T c) (hc : 0 ≤ c)
    (space : (2*l.length + 2*u.length + 2)*z.card ≤ T)
    (test : ∀ w, A w → linesUp F z l u i g w ∧ reserved F z l i g w ∧ unused F z u i w) :
    prob p A ≤ c^z.card := by
  apply Bounds.condition (stableStop F z l u i) (pow_nonneg hc _)
  intro w e
  obtain ⟨eq,r,t⟩ := test w e
  have b := a.bundle hc (arrive F w z u) ((pricedStop F z l u i w).trans space)
    (eq.fresh r t) (A:=A) (fun v hv ev => eq.forced (memCell.mp hv) (test v ev).1)
  rwa [sameSize] at b

end Ten.Inspection
end

#print axioms Ten.Inspection.fixedJump
#print axioms Ten.Inspection.prefixAgrees
#print axioms Ten.Inspection.arriveAgrees
#print axioms Ten.Inspection.stoppedPrefix
#print axioms Ten.Inspection.stableStop
#print axioms Ten.Inspection.pricedStop
#print axioms Ten.Inspection.stopMem
#print axioms Ten.Inspection.linesUp.fresh
#print axioms Ten.Inspection.linesUp.forced
#print axioms Ten.Inspection.Fresh.prefixPrice
end

section
/-!
# The quotient of two different jumps of the same sign is a unit jump
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X : Type*} {h f g : Perm X} {i : Bool} {l u v b : Script X}
def unitJump (h f : Perm X) := f = h ∨ f = h⁻¹

inductive Parallel {X : Type*} (h : Perm X) : Script X → Script X → Prop
  | done : Parallel h [] []
  | more {i : Bool} {g f : Perm X} {l u : Script X}
      (ok : g ≠ f → unitJump h (f⁻¹*g)) (tail : Parallel h l u) :
      Parallel h ((i,g)::l) ((i,f)::u)

theorem parallelSelf (h : Perm X) (l : Script X) : Parallel h l l := by
  induction l with
  | nil => exact .done
  | cons x l ih =>
    obtain ⟨i,g⟩ := x
    exact .more (fun ne => (ne rfl).elim) ih

theorem Parallel.append (a : Parallel h l u) (c : Parallel h v b) :
    Parallel h (l++v) (u++b) := by
  induction a with
  | done => exact c
  | more e _ ih => exact .more e ih

theorem unitDifference (h : Perm X) (s d e : Bool) (a : oriented h s d ≠ oriented h s e) :
    unitJump h ((oriented h s e)⁻¹ * oriented h s d) := by
  cases s <;> cases d <;> cases e <;> simp [oriented,size,unitJump,mul_assoc] at a ⊢

theorem parallelExpansion (h : Perm X) (d : ℕ → Bool) (r : ℕ)
    (s a e : Bool) : Parallel h (expand h d r (oriented h s a)) (expand h d r (oriented h s e)) := by
  cases r with
  | zero => exact .more (unitDifference h _ _ _) .done
  | succ r =>
    rw [expand,expand]
    exact (parallelSelf _ _).append (.more (unitDifference h _ _ _) (parallelSelf _ _))

theorem parallelScript (h : Perm X) (d : ℕ → Bool) (r : ℕ) {k : ℕ} (s a b : Code k) :
    Parallel h (script h d r s a) (script h d r s b) := by
  induction k with
  | zero => exact .done
  | succ k ih =>
    rw [script,script,double,double]
    exact ((parallelExpansion h d r _ _ _).append (.more (unitDifference h _ _ _) .done)).append
      (ih _ _ _)

end Ten.Inspection
end

/-!
## The last differing jump has identical suffixes in both records
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {h f g : Perm X} {i : Bool} {l u v b : Script X}
theorem Parallel.lastMismatch (a : Parallel h l u) (ne : l ≠ u) :
    ∃ (i : Bool) (g f : Perm X) (r s t : Script X),
      l = r ++ ((i,g)::t) ∧ u = s ++ ((i,f)::t) ∧ unitJump h (f⁻¹*g) := by
  induction a with
  | done => exact (ne rfl).elim
  | @more i g f l u ok _ ih =>
    by_cases same : l = u
    · subst u
      exact ⟨i,g,f,[],[],l,rfl,rfl,ok (fun e => ne (by rw [e]))⟩
    obtain ⟨j,b,c,r,s,t,e1,e2,w⟩ := ih same
    exact ⟨j,b,c,(i,g)::r,(i,f)::s,t,by rw [e1,List.cons_append],
      by rw [e2,List.cons_append],w⟩

def Spaced (F : Ω → Bool → Perm X) (h : Perm X) (z : Finset X)
    (l : Script X) (w : Ω) : Prop :=
  ∀ (r s : Script X) (i : Bool) (g : Perm X), l = r ++ ((i,g)::s) →
    unused F z r i w ∧ ∀ f, unitJump h f → reserved F z r i f w

theorem cancelLast {F : Ω → Bool → Perm X} {w : Ω} {z : Finset X}
    (e : ∀ x ∈ z, travel F w (l ++ ((i,g)::v)) x = travel F w (u ++ ((i,f)::v)) x) :
    linesUp F z l u i (f⁻¹*g) w := by
  intro x hx
  have a := e x hx
  simp only [travelAppend,travel,Perm.mul_apply] at a
  have b := congrArg (F w i) ((travel F w v).injective a)
  rw [jumpImage,jumpImage] at b
  change _ = f.symm (g _)
  rw [b,Equiv.symm_apply_apply]

end Ten.Inspection
end

/-!
## Off-diagonal collision cost for a whole tuple, without counting earlier hits
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable [Fintype X] [Fintype Ω] {p : Law Ω} {T Q : ℕ} {c : ℝ} {A : Ω → Prop}

theorem Fresh.joint (a : Fresh p F T c) (hc : 0 ≤ c)
    (space : 4*Q*z.card ≤ T) (left : l.length ≤ Q) (right : u.length ≤ Q)
    (link : Parallel h l u) (ne : l ≠ u)
    (pass : ∀ w, A w → Spaced F h z l w ∧ Spaced F h z u w ∧
      ∀ x ∈ z, travel F w l x = travel F w u x) :
    prob p A ≤ c^z.card := by
  obtain ⟨j,t,f,r,s,b,rfl,rfl,m⟩ := link.lastMismatch ne
  simp only [List.length_append,List.length_cons] at left right
  have cap : (2*r.length + 2*s.length + 2)*z.card ≤ T :=
    (Nat.mul_le_mul_right _ (show 2*r.length + 2*s.length + 2 ≤ 4*Q by omega)).trans space
  apply a.prefixPrice (i:=j) (g:=f⁻¹*t) hc cap
  intro w hw
  obtain ⟨ok,ok',eq⟩ := pass w hw
  exact ⟨cancelLast eq,(ok r b j t rfl).2 _ m,(ok' s b j f rfl).1⟩

theorem Fresh.byCode (a : Fresh p F T c) (hc : 0 ≤ c) (d : ℕ → Bool) (r : ℕ)
    {k : ℕ} (s u v : Code k) (ne : u ≠ v) (h1 : h ≠ 1)
    (space : 4*(k*(2*2^r))*z.card ≤ T)
    (pass : ∀ w, A w → Spaced F h z (script h d r s u) w ∧ Spaced F h z (script h d r s v) w ∧
      ∀ x ∈ z, travel F w (script h d r s u) x = travel F w (script h d r s v) x) :
    prob p A ≤ c^z.card :=
  a.joint hc space (scriptLength _ _ _ _ _).le (scriptLength _ _ _ _ _).le
    (parallelScript h d r s u v) (fun e => ne (scriptUnique h1 d r s e)) pass

end Ten.Inspection
end

#print axioms Ten.Inspection.parallelSelf
#print axioms Ten.Inspection.Parallel.append
#print axioms Ten.Inspection.unitDifference
#print axioms Ten.Inspection.parallelExpansion
#print axioms Ten.Inspection.parallelScript
#print axioms Ten.Inspection.Parallel.lastMismatch
#print axioms Ten.Inspection.cancelLast
#print axioms Ten.Inspection.Fresh.joint
#print axioms Ten.Inspection.Fresh.byCode
end

section
/-!
# Pay once for choosing the same record twice
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload Ten.Markers
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y I : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype I] [Nonempty I]
    {p : Law Ω} {c : ℝ}
theorem meanDiagonal (f : I × I → ℝ) (hc : 0 ≤ c)
    (a : ∀ i, f (i,i) ≤ 1) (b : ∀ i j, i ≠ j → f (i,j) ≤ c) :
    mean (pair (uniform I) (uniform I)) f ≤ c + 1/Fintype.card I := by
  rw [meanPair]
  apply meanUpper
  intro i
  refine (meanLe (uniform I) (g:=fun j => c + if j = i then 1 else 0) ?_).trans_eq ?_
  · intro j
    by_cases e : j = i
    · subst j
      simpa using (a i).trans (le_add_of_nonneg_left hc)
    simpa [e] using b i j (Ne.symm e)
  rw [meanAdd,meanConst]
  simp [mean,uniform]

omit [Fintype X] [Fintype Y] in
theorem meanCollide (F : Ω → I → X → Y) (keep : Ω → I → X → Prop)
    (x : X) (hc : 0 ≤ c)
    (b : ∀ i j, i ≠ j → prob p (fun w => collide (F w) (keep w) x (i,j)) ≤ c) :
    mean p (fun w => prob (pair (uniform I) (uniform I)) (collide (F w) (keep w) x)) ≤
      c + 1/Fintype.card I := by
  unfold prob
  rw [meanSwap p _ (fun w t => chance (collide (F w) (keep w) x t))]
  apply meanDiagonal _ hc _ b
  intro i
  apply meanUpper
  intro w
  unfold chance
  split <;> norm_num

theorem expectedHS (F : Ω → I → X → Y) (keep : Ω → I → X → Prop)
    (hc : 0 ≤ c) (b : ∀ x i j, i ≠ j → prob p (fun w => collide (F w) (keep w) x (i,j)) ≤ c) :
    mean p (fun w => hs (keptKernel (uniform I) (F w) (keep w))) ≤
      Fintype.card X * (c + 1/(Fintype.card I:ℝ)) := by
  simp only [collisionSum]
  rw [meanSum p univ (fun x w => prob (pair (uniform I) (uniform I))
    (collide (F w) (keep w) x))]
  exact (sum_le_sum fun x _ => meanCollide F keep x hc (b x)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

end Ten.Inspection
end

/-!
## The retained law on ordered injections for a fixed sign record
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ} {F : Ω → Bool → Perm X}
    {k t T : ℕ} {h : Perm X}
def labels (x : Fin t ↪ X) := univ.image x

omit [Fintype X] in
theorem labelCount (x : Fin t ↪ X) : (labels x).card = t := by
  rw [labels,card_image_of_injective _ x.injective,card_univ,Fintype.card_fin]

def sampledPath (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (s : Code k) (w : Ω) (u : Code k) (x : Fin t ↪ X) :=
  x.trans (travel F w (script h d r s u)).toEmbedding

def passes (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (s : Code k) (w : Ω) (u : Code k) (x : Fin t ↪ X) :=
  Spaced F h (labels x) (script h d r s u) w

def retainedMatrix (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool) (r : ℕ)
    (s : Code k) (t : ℕ) (w : Ω) : Matrix (Fin t ↪ X) (Fin t ↪ X) ℝ :=
  keptKernel (uniform (Code k)) (sampledPath F h d r s w) (passes F h d r s w)

theorem Fresh.kernelBound (a : Fresh p F T c) (hc : 0 ≤ c) (ne : h ≠ 1)
    (d : ℕ → Bool) (r : ℕ) (s : Code k) (space : 4*(k*(2*2^r))*t ≤ T) :
    mean p (fun w => hs (retainedMatrix F h d r s t w)) ≤
      Fintype.card (Fin t ↪ X)*(c^t + 1/(4:ℝ)^k) := by
  have pay (x : Fin t ↪ X) (u v : Code k) (diff : u ≠ v) :
      prob p (fun w => collide (sampledPath F h d r s w)
        (passes F h d r s w) x (u,v)) ≤ c^t := by
    conv_rhs => rw [←labelCount x]
    refine a.byCode hc d r s u v diff ne (by rwa [labelCount]) ?_
    rintro w ⟨a,b,eq⟩
    refine ⟨a,b,?_⟩
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg (fun f : Fin t ↪ X => f j) eq
  refine (expectedHS (sampledPath F h d r s) (passes F h d r s)
    (pow_nonneg hc t) pay).trans_eq ?_
  rw [cardCode,Nat.cast_pow,Nat.cast_ofNat]

end Ten.Inspection
end

/-!
## The cumulative overhead for requesting t fresh answers
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ}
theorem ratioPow {a : ℝ} (ha : 0 ≤ a) (low : a < 1) (cap : 2*t*a ≤ 1) :
    (1/(1-a))^t ≤ 1+2*t*a := by
  have h : 1 - t*a ≤ (1-a)^t := by
    simpa only [sub_eq_add_neg,mul_neg] using
      (one_add_mul_le_pow (a:=-a) (by linarith) t)
  rw [div_pow,one_pow,div_le_iff₀ (pow_pos (by linarith) _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1+2*t*a))
  have pos : 0 ≤ (t:ℝ)*a := by positivity
  linarith only [mul_le_mul_of_nonneg_left cap pos]

theorem offDiagCost (ht : T+1 < n) (cap : 2*t*(T+1) ≤ n) :
    (n:ℝ)^t*(1/((n:ℝ)-T-1))^t ≤ 1+2*t*((T:ℝ)+1)/n := by
  have pos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have lt : (T:ℝ)+1 < n := by exact_mod_cast ht
  have le : 2*(t:ℝ)*((T:ℝ)+1) ≤ n := by exact_mod_cast cap
  have eq : (n:ℝ)*(1/(n-T-1:ℝ)) = 1/(1-((T:ℝ)+1)/n) := by
    have d : (0:ℝ) < n-T-1 := by linarith
    have e : (0:ℝ) < 1-((T:ℝ)+1)/n :=
      sub_pos.mpr ((div_lt_one pos).mpr lt)
    rw [←mul_div_assoc,mul_one,div_eq_div_iff d.ne' e.ne',mul_sub,mul_one,
      mul_div_cancel₀ _ pos.ne',one_mul]
    ring
  rw [←mul_pow,eq,mul_div_assoc]
  exact ratioPow (by positivity) ((div_lt_one pos).mpr lt)
    (by rw [←mul_div_assoc]; exact (div_le_one pos).mpr le)

end Ten.Inspection
end

/-!
## The expected sum of squared entries is at most one plus an explicit small error
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ}
theorem diagCost (hn : 1 ≤ n) (ht : 1 ≤ t) (len : t * digits n ≤ k) :
    (n:ℝ)^t * (1/(4:ℝ)^k) ≤ 1/n := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) p,one_mul,← pow_succ]
  have e : n^(t+1) ≤ 4^k := by
    calc
      n^(t+1) ≤ (2^digits n)^(t+1) := Nat.pow_le_pow_left (covers _) _
      _ ≤ 2^(2*k) := by
        rw [←pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        calc
          digits n * (t+1) ≤ digits n * (2*t) := Nat.mul_le_mul_left _ (by omega)
          _ = 2*(t*digits n) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ len
      _ = 4^k := by rw [pow_mul];rfl
  exact_mod_cast e

def excess (n t T : ℕ) := (2*(t:ℝ)*((T:ℝ)+1)+1)/n

theorem totalCost (ht : T+1 < n) (cap : 2*t*(T+1) ≤ n)
    (pos : 1 ≤ t) (len : t*digits n ≤ k) :
    (Fintype.card (Fin t ↪ Fin n):ℝ) * ((1/((n:ℝ)-T-1))^t + 1/(4:ℝ)^k) ≤
      1 + excess n t T := by
  have le : (Fintype.card (Fin t ↪ Fin n):ℝ) ≤ (n:ℝ)^t := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have d : (0:ℝ) < n-T-1 := by
    have : (T:ℝ)+1 < n := by exact_mod_cast ht
    linarith
  refine (mul_le_mul_of_nonneg_right le (by positivity)).trans ?_
  rw [mul_add,excess,add_div,←add_assoc]
  exact add_le_add (offDiagCost ht cap) (diagCost (by omega) pos len)

variable {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}

theorem twoRelabellings (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (ne : h ≠ 1)
    (d : ℕ → Bool) (r : ℕ) (s : Code k)
    (space : 4*(k*(2*2^r))*t ≤ T) (cap : 2*t*(T+1) ≤ n)
    (pos : 1 ≤ t) (len : t*digits n ≤ k) :
    mean (pair p q) (fun w => hs (retainedMatrix colours h d r s t w)) ≤
      1 + excess n t T := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  refine ((finePair a b ht hA).kernelBound (one_div_nonneg.mpr (by linarith)) ne d r s space).trans
    (totalCost ht cap pos len)

end Ten.Inspection
end

#print axioms Ten.Inspection.meanDiagonal
#print axioms Ten.Inspection.meanCollide
#print axioms Ten.Inspection.expectedHS
#print axioms Ten.Inspection.labelCount
#print axioms Ten.Inspection.Fresh.kernelBound
#print axioms Ten.Inspection.ratioPow
#print axioms Ten.Inspection.offDiagCost
#print axioms Ten.Inspection.diagCost
#print axioms Ten.Inspection.totalCost
#print axioms Ten.Inspection.twoRelabellings
end

section
/-!
# At a new source avoid one prescribed step back into any finite list
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ} {A : Ω → Prop}
theorem Fresh.avoid (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : width m + 2 ≤ T) (free : x ∉ m i) (hg : Single J g)
    (z : Finset X) (w : Ω) :
    Bounds p (cell F m w) (toll J z.card c)
      (fun v => jump F i g v x ∈ z) := by
  have other : Bounds p (cell F m w) ((z.erase x).card*c)
      (fun v => jump F i g v x ∈ z.erase x) := by
    refine Bounds.union (z.erase x) (fun y v => jump F i g v x = y)
      (fun _ hy => a.land ht free (mem_erase.mp hy).1 g w)
      (fun _ _ e => ⟨_,e,rfl⟩)
  have joint : Bounds p (cell F m w) ((stalls g).card*c + (z.erase x).card*c)
      (fun v => jump F i g v x ∈ z) := by
    apply (a.stay ht free g w).add other
    intro v _ e
    by_cases same : jump F i g v x = x
    · exact .inl same
    exact .inr (mem_erase.mpr ⟨same,e⟩)
  apply joint.raise
  rw [← add_mul,toll]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hg)
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))) hc

omit [Fintype X] in
theorem extraSize (m : Mask X) (z : Finset X) (ht : width m + 2*z.card ≤ T) :
    (used m ∪ z).card ≤ T :=
  (card_union_le _ _).trans ((Nat.add_le_add_right (cardUsed m) _).trans (by omega))

theorem Fresh.avoidNow (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : width m + 2*z.card ≤ T) (inZ : x ∈ z) (free : x ∉ m i) (hg : Single J g)
    (w : Ω) :
    Bounds p (cell F m w) (toll J T c) (fun v => jump F i g v x ∈ used m ∪ z) := by
  have pos := Finset.card_pos.mpr ⟨x,inZ⟩
  apply (a.avoid hc (by omega) free hg (used m ∪ z) w).raise
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (Nat.cast_le.mpr (extraSize m z ht))) hc

end Ten.Inspection
end

/-!
## A uniform estimate at a prescribed position in the word
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ} {A : Ω → Prop}
def accident (F : Ω → Bool → Perm X) (z : Finset X) (l : Script X)
    (i : Bool) (g : Perm X) (w : Ω) :=
  unused F z l i w ∧ ∃ x ∈ arrive F w z l,
    jump F i g w x ∈ used (footprint F w z l) ∪ arrive F w z l

theorem Fresh.accident (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : 2*(l.length+1)*z.card ≤ T) (hg : Single J g) (i : Bool) :
    prob p (Inspection.accident F z l i g) ≤ z.card * toll J T c := by
  apply Bounds.condition (stoppedPrefix F z l) (mul_nonneg (Nat.cast_nonneg _) (tollNN _ _ hc))
  intro w e
  have space : width (footprint F w z l) + 2*(arrive F w z l).card ≤ T := by
    rw [sameSize]
    refine (Nat.add_le_add_right (footprintBound _ _ _ _) _).trans ?_
    nlinarith
  let C (x : X) (v : Ω) :=
    jump F i g v x ∈ used (footprint F w z l) ∪ arrive F w z l
  have cover (v : Ω) (hv : v ∈ cell F (footprint F w z l) w)
      (av : Inspection.accident F z l i g v) : ∃ x ∈ arrive F w z l, C x v := by
    have b := memCell.mp hv
    have k := av.2
    rwa [(prefixAgrees b).1,arriveAgrees b] at k
  have b := Bounds.union (p:=p) (arrive F w z l) C
    (fun x hx => a.avoidNow hc space hx (e.1 x hx) hg w) cover
  rwa [sameSize] at b

end Ten.Inspection
end

/-!
## The opposite colour of the new source has not been read
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
theorem untouched (F : Ω → Bool → Perm X) (w : Ω) (z : Finset X) (l : Script X)
    (i : Bool) (g : Perm X) :
    footprint F w z (l++[(i,g)]) (!i) = footprint F w z l (!i) := by
  induction l generalizing z with
  | nil => cases i <;> simp [footprint,bothMasks,onlyAt,blank]
  | cons a l ih =>
    obtain ⟨j,b⟩ := a
    rw [List.cons_append,footprint,footprint]
    simp only [bothMasks,ih]

theorem newSource (a : unused F z l i w) (b : ¬accident F z l i g w) :
    unused F z (l++[(i,g)]) (!i) w := by
  intro y hy e
  rw [untouched] at e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [travelAppend,travel,travel,one_mul,Perm.mul_apply] at e
  exact b ⟨a,_,mem_image_of_mem _ hx,mem_union_left _ (known _ e)⟩

theorem spaceNow (a : unused F z l i w) (b : ¬accident F z l i g w) :
    reserved F z l i g w := by
  intro y hy x hx eq
  apply b
  refine ⟨a,y,hy,?_⟩
  rw [(jumpEq _ _ _ _ _ _).mpr eq.symm]
  exact (mem_union.mp hx).elim (fun e => mem_union_left _ (known _ e)) (mem_union_right _)

end Ten.Inspection
end

#print axioms Ten.Inspection.Fresh.avoid
#print axioms Ten.Inspection.extraSize
#print axioms Ten.Inspection.Fresh.avoidNow
#print axioms Ten.Inspection.Fresh.accident
#print axioms Ten.Inspection.untouched
#print axioms Ten.Inspection.newSource
#print axioms Ten.Inspection.spaceNow
end

section
/-!
# Three checks for each position imply the spacing conditions for the entire word
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
def clearFrom (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (z : Finset X) :
    Script X → Script X → Prop
  | _,[] => True
  | r,(i,g)::l => (¬accident F z r i g w) ∧ (¬accident F z r i h w) ∧
      (¬accident F z r i h⁻¹ w) ∧ clearFrom F w h z (r++[(i,g)]) l

variable {D : Script X} {j : Bool} {J : ℕ}

theorem clearFrom.spacing [Fintype X] (a : clearFrom F w h z b D)
    (start : unused F z b i w) (ok : valid J i D) (eq : D = l ++ ((j,g)::u)) :
    unused F z (b++l) j w ∧ ∀ f, unitJump h f → reserved F z (b++l) j f w := by
  induction l generalizing b D i with
  | nil =>
    subst D
    rw [List.nil_append,clearFrom] at a
    rw [List.nil_append,valid] at ok
    rw [List.append_nil]
    have s : unused F z b j w := ok.1.symm ▸ start
    refine ⟨s,?_⟩
    intro f ef
    rcases ef with e|e
    · rw [e];exact spaceNow s a.2.1
    rw [e];exact spaceNow s a.2.2.1
  | cons y l ih =>
    obtain ⟨r,f⟩ := y
    subst D
    rw [List.cons_append,clearFrom] at a
    rw [List.cons_append,valid] at ok
    have s : unused F z b r w := ok.1.symm ▸ start
    have p := ih a.2.2.2 (newSource s a.1) ok.2.2 rfl
    simpa only [List.append_assoc,List.singleton_append] using p

theorem clearFrom.spaced [Fintype X] (a : clearFrom F w h z [] D) (ok : valid J i D) :
    Spaced F h z D w := by
  have start : unused F z [] i w := by simp [unused,footprint,blank]
  intro l u j g e
  exact a.spacing start ok e

end Ten.Inspection
end

/-!
## A union bound for all tests from a starting tuple
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ} {A : Ω → Prop}
theorem probFour (p : Law Ω) (A B C D E : Ω → Prop)
    (cover : ∀ w, A w → B w ∨ C w ∨ D w ∨ E w) :
    prob p A ≤ prob p B + (prob p C + (prob p D + prob p E)) :=
  (probUnion p (B:=B) (C:=fun w => C w ∨ D w ∨ E w) cover).trans
    (add_le_add le_rfl ((probUnion p (B:=C) (C:=fun w => D w ∨ E w) (fun _ x => x)).trans
      (add_le_add le_rfl (probUnion p (fun _ x => x)))))

theorem Fresh.clearLoss (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : 2*(b.length+l.length)*z.card ≤ T) (hg : Single J h) (ok : valid J i l) :
    prob p (fun w => ¬clearFrom F w h z b l) ≤ 3*l.length*z.card*toll J T c := by
  induction l generalizing i b with
  | nil => simp [clearFrom,prob,mean,chance]
  | cons y l ih =>
    obtain ⟨j,g⟩ := y
    rw [List.length_cons] at ht
    rw [valid] at ok
    have here : 2*(b.length+1)*z.card ≤ T :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega : b.length+1 ≤ b.length+(l.length+1)))).trans ht
    have next : 2*((b++[(j,g)]).length+l.length)*z.card ≤ T := by
      rwa [List.length_append,List.length_singleton,
        show b.length+1+l.length = b.length+(l.length+1) by omega]
    have a1 := a.accident hc here (show Single J g from ok.2.1) j
    have a2 := a.accident hc here hg j
    have a3 := a.accident hc here hg.back j
    have tail := ih next ok.2.2
    refine (probFour p _ _ _ _ _ ?_).trans
      ((add_le_add a1 (add_le_add a2 (add_le_add a3 tail))).trans_eq ?_)
    · intro w bad
      by_contra! good
      exact bad (by rw [clearFrom]; exact ⟨good.1,good.2.1,good.2.2.1,good.2.2.2⟩)
    rw [List.length_cons,Nat.cast_succ]
    ring

end Ten.Inspection
end

/-!
## A lower bound on the probability of retaining a prescribed tuple and word
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ} {A : Ω → Prop}
theorem Fresh.failure (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : 2*l.length*z.card ≤ T) (hg : Single J h) (ok : valid J i l) :
    prob p (fun w => ¬Spaced F h z l w) ≤ 3*l.length*z.card*toll J T c :=
  (probMono p (fun _ e b => e (clearFrom.spaced b ok))).trans
    (a.clearLoss hc (b:=[]) (by simpa using ht) hg ok)

theorem Fresh.tupleFailure (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (d : ℕ → Bool) (r : ℕ) {k t : ℕ} (s u : Code k)
    (x : Fin t ↪ X) (ht : 2*(k*(2*2^r))*t ≤ T) :
    prob p (fun w => ¬passes F h d r s w u x) ≤ 3*(k*(2*2^r):ℕ)*t*toll J T c := by
  have space : 2*(script h d r s u).length*(labels x).card ≤ T := by
    rwa [scriptLength,labelCount]
  have q := a.failure hc space h2.root (scriptMatch h2 d r s u u).ok
  rwa [scriptLength,labelCount] at q

end Ten.Inspection
end

#print axioms Ten.Inspection.clearFrom.spacing
#print axioms Ten.Inspection.clearFrom.spaced
#print axioms Ten.Inspection.probFour
#print axioms Ten.Inspection.Fresh.clearLoss
#print axioms Ten.Inspection.Fresh.failure
#print axioms Ten.Inspection.Fresh.tupleFailure
end

section
/-!
# Average discarded mass on the starting tuple
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload Ten.Markers
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y I : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype I]
    {p : Law Ω} {c : ℝ}
variable [Nonempty X]

theorem keptDeficit (q : Law I) (F : I → X → X) (keep : I → X → Prop) :
    deficit (keptKernel q F keep) =
      mean (uniform X) (fun x => prob q (fun i => ¬ keep i x)) := by
  have pos : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have one (x : X) : prob q (fun i => ¬keep i x) = 1 - prob q (fun i => keep i x) := by
    rw [probComplement q (fun i => keep i x)]
    ring
  change _ = ∑ x, (uniform X).w x * prob q (fun i => ¬keep i x)
  rw [uniformMean]
  simp only [deficit,keptSum,one,U,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,sub_div,div_self pos.ne']

theorem deficitBound (p : Law Ω) (q : Law I) (F : Ω → I → X → X)
    (keep : Ω → I → X → Prop)
    (b : ∀ i x, prob p (fun w => ¬keep w i x) ≤ c) :
    mean p (fun w => deficit (keptKernel q (F w) (keep w))) ≤ c := by
  simp only [keptDeficit]
  rw [meanSwap p _ (fun w x => prob q (fun i => ¬keep w i x))]
  apply meanUpper
  intro x
  unfold prob
  rw [meanSwap p q (fun w i => chance (¬keep w i x))]
  exact meanUpper q (fun i => b i x)

end Ten.Inspection
end

/-!
## High probability control of the retained matrix from the tuple estimates alone
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ}
variable {J : ℕ} {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
theorem retainedCol {Ω X : Type*} [Fintype X] (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (s : Code k) (w : Ω) (x : Fin t ↪ X) :
    ∑ y, retainedMatrix F h d r s t w y x ≤ 1 := by
  rw [retainedMatrix,keptSum,probComplement]
  exact sub_le_self _ (probNN _ _)

def lost (n t J T k r : ℕ) :=
  3*(k*(2*2^r):ℕ)*t*toll J T (1/((n:ℝ)-T-1))

theorem typical (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (ne : h ≠ 1) (h2 : Single J (h*h))
    (d : ℕ → Bool) (r : ℕ) (s : Code k)
    (space : 4*(k*(2*2^r))*t ≤ T) (cap : 2*t*(T+1) ≤ n)
    (pos : 1 ≤ t) (len : t*digits n ≤ k) {δ : ℝ} (hd : 0 < δ) :
    prob (pair p q) (fun w => 1+δ < hs (retainedMatrix colours h d r s t w)) ≤
      (excess n t T + 2*lost n t J T k r)/δ := by
  have tn : t ≤ n := by nlinarith
  let _ : Nonempty (Fin t ↪ Fin n) := ⟨Fin.castLEEmb tn⟩
  have exp := twoRelabellings a b ht hA ne d r s space cap pos len
  apply rareLarge hd (fun w x => retainedCol _ _ _ _ _ w x) exp
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  have small : 2*(k*(2*2^r))*t ≤ T :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))).trans space
  exact deficitBound _ (uniform (Code k))
    (sampledPath colours h d r s) (passes colours h d r s)
    (fun u x => (finePair a b ht hA).tupleFailure (one_div_nonneg.mpr (by linarith))
      h2 d r s u x small)

end Ten.Inspection
end

#print axioms Ten.Inspection.keptDeficit
#print axioms Ten.Inspection.deficitBound
#print axioms Ten.Inspection.retainedCol
#print axioms Ten.Inspection.typical
end
