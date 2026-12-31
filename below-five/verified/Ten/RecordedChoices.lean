import Ten.PrefixLaw

section
/-!
# Twelve transformations for testing whether two possible jumps touch
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
def risks (h g : Perm X) :=
  (({1,g} : Finset (Perm X)) ×ˢ (({1,h,h⁻¹} : Finset (Perm X)) ×ˢ {1,g})).image
    (fun a => a.1⁻¹ * a.2.1 * a.2.2)

theorem riskSize (h g : Perm X) : (risks h g).card ≤ 12 := by
  have le : ({1,g} : Finset (Perm X)).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have le2 : ({1,h,h⁻¹} : Finset (Perm X)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  unfold risks
  refine card_image_le.trans ?_
  rw [card_product,card_product]
  exact Nat.mul_le_mul le (Nat.mul_le_mul le2 le)

theorem dangerMember {a b : Perm X} (ha : a ∈ ({1,g} : Finset _))
    (hb : b ∈ ({1,g} : Finset _)) (ht : t ∈ ({1,h,h⁻¹} : Finset _)) :
    a⁻¹*t*b ∈ risks h g :=
  mem_image.mpr ⟨(a,t,b),mem_product.mpr ⟨ha,mem_product.mpr ⟨ht,hb⟩⟩,rfl⟩

theorem movesIn (h g : Perm X) : g ∈ risks h g := by
  have a := dangerMember (a:=1) (b:=g) (g:=g) (h:=h) (t:=1)
    (by simp) (by simp) (by simp)
  simpa using a

theorem unitIn (g : Perm X) (e : unitJump h f) : f ∈ risks h g := by
  have k : f ∈ ({1,h,h⁻¹} : Finset _) := by rcases e with rfl|rfl <;> simp
  have a := dangerMember (a:=1) (b:=1) (g:=g) (by simp) (by simp) k
  simpa using a

end Ten.Inspection
end

/-!
## Two conditions on one simultaneous step of at most two trajectories
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
def clearStart (F : Ω → Bool → Perm X) (w : Ω) (h g : Perm X) (m : Mask X) (V : Finset X)
    (i : Bool) (x : X) :=
  jump F i (h*h) w x ≠ x ∧
  ∀ f ∈ risks h g, ∀ y ∈ m i ∪ V, y ≠ x → jump F i f w x ≠ y

structure Safe (F : Ω → Bool → Perm X) (w : Ω) (h g : Perm X) (m : Mask X) (V : Finset X)
    (i : Bool) : Prop where
  fresh : ∀ x ∈ V, x ∉ m i → clearStart F w h g m V i x
  landing : ∀ x ∈ V, jump F i g w x ∉ m i → jump F i g w x ∉ used m ∪ V

def renew (m : Mask X) (V : Finset X) (i : Bool) (P : Perm X) :=
  bothMasks m (onlyAt i (V ∪ V.image P))

theorem renewActive (m : Mask X) (V : Finset X) (i : Bool) (P : Perm X) :
    renew m V i P i = m i ∪ (V ∪ V.image P) := by rw [renew,bothMasks,atOwn]

theorem renewOther (m : Mask X) (V : Finset X) (i : Bool) (P : Perm X) :
    renew m V i P (!i) = m (!i) := by cases i <;> simp [renew,bothMasks,onlyAt]

theorem Safe.wins (a : Safe F w h g m V i) (hx : x ∈ V) (free : x ∉ m i) :
    jump F i g w x ∉ m i := by
  intro e
  exact (a.fresh x hx free).2 g (movesIn _ _) _ (mem_union_left _ e)
    (fun eq => free (eq ▸ e)) rfl

theorem Safe.moves (a : Safe F w h g m V i) (hx : x ∈ V) (free : x ∉ m i) :
    jump F i g w x ∉ renew m V i (jump F i g w) (!i) := by
  rw [renewOther]
  exact fun e => a.landing x hx (a.wins hx free) (mem_union_left _ (known _ e))

theorem Safe.unit (a : Safe F w h g m V i) (hx : x ∈ V) (free : x ∉ m i)
    (hf : unitJump h f) :
    jump F i f w x ∉ m i ∪ V := by
  intro e
  have q := a.fresh x hx free
  by_cases same : jump F i f w x = x
  · have k : h (F w i x) = F w i x := by
      rcases hf with eq|eq
      · rw [eq] at same
        exact (jumpEq _ _ _ _ _ _).mp same
      rw [eq] at same
      have a := (jumpEq _ _ _ _ _ _).mp same
      exact (h.symm_apply_eq.mp a).symm
    apply q.1
    rw [jumpEq,Perm.mul_apply,k,k]
  exact q.2 f (unitIn g hf) _ e same rfl

end Ten.Inspection
end

/-!
## Cost of a fault at a new source in a fixed record
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ}
theorem Fresh.offList (a : Fresh p F T c) (ht : width m + 2 ≤ T)
    (free : x ∉ m i) (g : Perm X) (V : Finset X) (w : Ω) :
    Bounds p (cell F m w) ((V.erase x).card*c)
      (fun v => ∃ y ∈ V, y ≠ x ∧ jump F i g v x = y) := by
  refine Bounds.union (V.erase x) (fun y v => jump F i g v x = y)
    (fun y hy => a.land ht free (mem_erase.mp hy).1 g w) ?_
  rintro v _ ⟨y,hy,ne,e⟩
  exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,e⟩

theorem Fresh.sourceCost (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : width m + 2*V.card ≤ T) (xv : x ∈ V)
    (free : x ∉ m i) (h2 : Single J (h*h)) (g : Perm X) (w : Ω) :
    Bounds p (cell F m w) ((J+12*(T:ℝ))*c)
      (fun v => ¬clearStart F v h g m V i x) := by
  have pos := card_pos.mpr ⟨x,xv⟩
  have fit : width m + 2 ≤ T := by omega
  let W := m i ∪ V
  have le : (W.erase x).card ≤ T :=
    (card_le_card (erase_subset _ _)).trans ((card_le_card
      (union_subset_union (show m i ⊆ used m from fun _ e => known i e) (Subset.refl _))).trans
        (extraSize m V ht))
  let danger (f : Perm X) (v : Ω) := ∃ y ∈ W, y ≠ x ∧ jump F i f v x = y
  have bad := Bounds.union (p:=p) (risks h g) danger
    (fun f _ => a.offList fit free f W w) (A:=fun v => ∃ f ∈ risks h g, danger f v)
    (fun _ _ e => e)
  have cost := (a.stay fit free (h*h) w).add bad
    (D:=fun v => ¬clearStart F v h g m V i x) (by
      intro v _ fail
      by_contra! no
      exact fail ⟨no.1,fun f hf y hy ne eq => no.2 f hf ⟨y,hy,ne,eq⟩⟩)
  apply cost.raise
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr h2)
    (mul_le_mul (by exact_mod_cast riskSize h g) (Nat.cast_le.mpr le) (by positivity) (by norm_num))) hc

end Ten.Inspection
end

/-!
## A newly assigned target was already seen in the other colour
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ}
theorem Fresh.landingCost (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : width m + 2*V.card ≤ T) (xv : x ∈ V)
    (hg : Single J g) (i : Bool) (w : Ω) :
    Bounds p (cell F m w) (toll J T c)
      (fun v => jump F i g v x ∉ m i ∧ jump F i g v x ∈ used m ∪ V) := by
  by_cases knownX : x ∈ m i
  · have pos := card_pos.mpr ⟨x,xv⟩
    have fit : width m + 2 ≤ T := by omega
    let U := (used m ∪ V) \ m i
    have le : U.card ≤ T := (card_le_card sdiff_subset).trans (extraSize m V ht)
    have bound (y : X) (hy : y ∈ U) :
        Bounds p (cell F m w) c (fun v => jump F i g v x = y) := by
      have free := (mem_sdiff.mp hy).2
      have ne : x ≠ y := fun e => free (e ▸ knownX)
      refine (a.land fit free ne g⁻¹ w).restrict ?_
      intro v _ e
      rw [jumpBack,←e,Perm.inv_def,Equiv.symm_apply_apply]
    have b := Bounds.union U (fun y v => jump F i g v x = y) bound
      (A:=fun v => jump F i g v x ∉ m i ∧ jump F i g v x ∈ used m ∪ V)
      (fun _ _ h => ⟨_,mem_sdiff.mpr ⟨h.2,h.1⟩,rfl⟩)
    exact b.raise (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr le).trans (le_add_of_nonneg_left (Nat.cast_nonneg J))) hc)
  exact (a.avoidNow hc ht xv knownX hg w).restrict (fun _ _ h => h.2)

end Ten.Inspection
end

/-!
## A uniform upper bound for a simultaneous step after any previous history
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ}
def fee (J T : ℕ) (c : ℝ) := 2*(2*(J:ℝ)+13*T)*c

theorem feeNN (J T : ℕ) (hc : 0 ≤ c) : 0 ≤ fee J T c := by unfold fee; positivity

theorem Fresh.stepCost (a : Fresh p F T c) (hc : 0 ≤ c)
    (ht : width m + 2*V.card ≤ T) (two : V.card ≤ 2)
    (h2 : Single J (h*h)) (hg : Single J g) (i : Bool) (w : Ω) :
    Bounds p (cell F m w) (fee J T c) (fun v => ¬ Safe F v h g m V i) := by
  let issue (x : X) (v : Ω) := (x ∉ m i ∧ ¬clearStart F v h g m V i x) ∨
    (jump F i g v x ∉ m i ∧ jump F i g v x ∈ used m ∪ V)
  have test (x : X) (xv : x ∈ V) :
      Bounds p (cell F m w) ((J+12*(T:ℝ))*c + toll J T c) (issue x) := by
    have b : Bounds p (cell F m w) ((J+12*(T:ℝ))*c)
        (fun v => x ∉ m i ∧ ¬clearStart F v h g m V i x) := by
      by_cases e : x ∈ m i
      · exact (Bounds.empty _ _ _ (fun _ _ z => z.1 e)).raise (by positivity)
      exact (a.sourceCost hc ht xv e h2 g w).restrict fun _ _ t => t.2
    exact b.add (a.landingCost hc ht xv hg i w) (fun _ _ r => r)
  have cover (v : Ω) (_ : v ∈ cell F m w) (bad : ¬Safe F v h g m V i) :
      ∃ x ∈ V, issue x v := by
    by_contra! no
    exact bad ⟨fun x xv e => Classical.byContradiction fun b => no x xv (.inl ⟨e,b⟩),
      fun x xv e b => no x xv (.inr ⟨e,b⟩)⟩
  apply (Bounds.union V issue test cover).raise
  refine (mul_le_mul_of_nonneg_right (show (V.card:ℝ) ≤ 2 by exact_mod_cast two)
    (by unfold toll;positivity)).trans_eq ?_
  unfold toll fee
  ring

end Ten.Inspection
end

#print axioms Ten.Inspection.riskSize
#print axioms Ten.Inspection.dangerMember
#print axioms Ten.Inspection.movesIn
#print axioms Ten.Inspection.unitIn
#print axioms Ten.Inspection.renewActive
#print axioms Ten.Inspection.renewOther
#print axioms Ten.Inspection.Safe.wins
#print axioms Ten.Inspection.Safe.moves
#print axioms Ten.Inspection.Safe.unit
#print axioms Ten.Inspection.Fresh.offList
#print axioms Ten.Inspection.Fresh.sourceCost
#print axioms Ten.Inspection.Fresh.landingCost
#print axioms Ten.Inspection.feeNN
#print axioms Ten.Inspection.Fresh.stepCost
end

section
/-!
# All fault tests are determined by the answers at the end of this step
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
theorem seenNow (a : Same F (renew m V i (jump F i g w)) w v)
    (hx : x ∈ m i ∪ V) : F w i x = F v i x := by
  apply a i
  rw [renewActive]
  exact (mem_union.mp hx).elim (mem_union_left _) (fun e => mem_union_right _ (mem_union_left _ e))

theorem sameStep (a : Same F (renew m V i (jump F i g w)) w v) :
    ∀ x ∈ V, jump F i g v x = jump F i g w x :=
  fixedJump (joined.mp a).2

theorem Safe.keep (ok : Safe F w h g m V i)
    (a : Same F (renew m V i (jump F i g w)) w v) : Safe F v h g m V i := by
  constructor
  · intro x hx e
    have cw := ok.fresh x hx e
    have eq := seenNow a (mem_union_right _ hx)
    constructor
    · intro ev
      apply cw.1
      rw [jumpEq,eq]
      exact (jumpEq _ _ _ _ _ _).mp ev
    intro f hf y hy ne ev
    apply cw.2 f hf y hy ne
    rw [jumpEq,eq,seenNow a hy]
    exact (jumpEq _ _ _ _ _ _).mp ev
  intro x hx
  rw [sameStep a x hx]
  exact ok.landing x hx

theorem renewFixed (a : Same F (renew m V i (jump F i g w)) w v) :
    renew m V i (jump F i g v) = renew m V i (jump F i g w) := by
  rw [renew,renew,Finset.image_congr (sameStep a)]

theorem commonSafe (a : Same F (renew m V i (jump F i g w)) w v) :
    Safe F w h g m V i ↔ Safe F v h g m V i := by
  exact ⟨fun k => k.keep a,fun k => k.keep (by rw [renewFixed a];exact a.flip)⟩

end Ten.Inspection
end

/-!
## Splitting a cell by the full record after one simultaneous step
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable [Fintype Ω]

def resultCell (F : Ω → Bool → Perm X) (h g : Perm X) (m : Mask X) (V : Finset X)
    (i : Bool) (w : Ω) :=
  (cell F (renew m V i (jump F i g w)) w,decide (Safe F w h g m V i))

omit [Fintype Ω] in
theorem memSlice {Y : Type*} {S : Finset Ω} {f : Ω → Y} {y : Y} :
    v ∈ slice S f y ↔ v ∈ S ∧ f v = y := by simp [slice]

theorem splitStep (h g : Perm X) (i : Bool) (V : Finset X) (a : v ∈ cell F m w) :
    slice (cell F m w) (resultCell F h g m V i) (resultCell F h g m V i v) =
      cell F (renew m V i (jump F i g v)) v := by
  ext u
  rw [memSlice]
  constructor
  · rintro ⟨_,eq⟩
    have e : cell F (renew m V i (jump F i g u)) u =
        cell F (renew m V i (jump F i g v)) v := congrArg Prod.fst eq
    rw [← e]
    exact ownCell _ _ _
  intro b
  have c := memCell.mp b
  refine ⟨memCell.mpr ((memCell.mp a).thenSame (joined.mp c).1),?_⟩
  rw [resultCell,resultCell,renewFixed c,sameCell b,propext (commonSafe (h:=h) c)]

end Ten.Inspection
end

/-!
## Counting all faults in sequence and pricing the possible positions
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
def faultCount (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) :
    Mask X → Finset X → Script X → ℕ
  | _,_,[] => 0
  | m,V,(i,g)::l => (if Safe F w h g m V i then 0 else 1) +
      faultCount F w h (renew m V i (jump F i g w)) (V.image (jump F i g w)) l

theorem updatePrice (m : Mask X) (V : Finset X) (i : Bool) (p : Perm X) :
    width (renew m V i p) ≤ width m + 2*V.card := by
  refine (widthMerge _ _).trans (Nat.add_le_add_left ?_ _)
  rw [widthOnly,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem tailSpace {T : ℕ} (ht : width m + 2*(l.length+1)*V.card ≤ T) (i : Bool) (P : Perm X) :
    width (renew m V i P) + 2*l.length*(V.image P).card ≤ T := by
  rw [card_image_of_injective _ P.injective]
  exact (Nat.add_le_add_right (updatePrice m V i P) _).trans
    (le_trans (le_of_eq (by ring)) ht)

theorem faultPrice {c : ℝ} (nn : 0 ≤ c) (k j : ℕ) :
    (k*c)^(j+1) + (k*c)^j*c ≤ ((k+1:ℕ)*c)^(j+1) := by
  rw [Nat.cast_succ,pow_succ,pow_succ,←mul_add,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right nn) _) (by positivity)

end Ten.Inspection
end

/-!
## The probability of j faults pays the jth power even for adaptively discovered sources
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {T J : ℕ} {c : ℝ}
omit [Fintype Ω] [Fintype X] in
theorem afterRecord {j : ℕ} (rare : j+1 ≤ faultCount F v h m V ((i,g)::l))
    (a : Same F (renew m V i (jump F i g w)) w v) :
    j + (if Safe F w h g m V i then 1 else 0) ≤
      faultCount F v h (renew m V i (jump F i g w)) (V.image (jump F i g w)) l := by
  rw [faultCount,← commonSafe a,renewFixed a,Finset.image_congr (sameStep a)] at rare
  split <;> split at rare <;> omega

theorem Fresh.faults (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (two : V.card ≤ 2)
    (ht : width m + 2*l.length*V.card ≤ T) (ok : valid J i l) (w : Ω) (j : ℕ) :
    Bounds p (cell F m w) ((l.length*fee J T c)^j) (fun v => j ≤ faultCount F v h m V l) := by
  have fn := feeNN J T hc
  induction l generalizing m V i w j with
  | nil =>
    cases j
    · rw [pow_zero];exact Bounds.top _ _ _
    exact (Bounds.empty _ _ _ (by simp [faultCount])).raise (by positivity)
  | cons y l ih =>
    obtain ⟨k,g⟩ := y
    rw [List.length_cons] at ht ⊢
    rw [valid] at ok
    cases j with
    | zero => rw [pow_zero];exact Bounds.top _ _ _
    | succ j =>
      have here : width m + 2*V.card ≤ T := by nlinarith
      let f := resultCell F h g m V k
      let bad (z : Finset Ω × Bool) := z.2 = false
      have one : Bounds p (cell F m w) (fee J T c) (fun u => bad (f u)) := by
        refine (a.stepCost hc here two h2 ok.2.1 k w).restrict ?_
        intro u _ b
        simpa [f,bad,resultCell] using b
      apply Bounds.raise _ (faultPrice fn l.length j)
      refine Bounds.split (f:=f) bad (by positivity) (by positivity) one ?_ ?_
      · intro u hu _
        rw [show f = resultCell F h g m V k from rfl,splitStep h g k V hu]
        have few : (V.image (jump F k g u)).card ≤ 2 := card_image_le.trans two
        refine (ih few (tailSpace ht k _) ok.2.2 u j).restrict ?_
        intro v hv rare
        exact le_trans (Nat.le_add_right _ _) (afterRecord rare (memCell.mp hv))
      intro u hu good
      rw [show f = resultCell F h g m V k from rfl,splitStep h g k V hu]
      have few : (V.image (jump F k g u)).card ≤ 2 := card_image_le.trans two
      refine (ih few (tailSpace ht k _) ok.2.2 u (j+1)).restrict ?_
      intro v hv rare
      have safe : Safe F u h g m V k := by simpa [bad,f,resultCell] using good
      have e := afterRecord rare (memCell.mp hv)
      rwa [ite_eq_left safe] at e

end Ten.Inspection
end

/-!
## The fault estimate for any fixed word and pair of starting points
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n k t T A : ℕ}
variable {J : ℕ} {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
theorem allowLess {S : ℕ} (a : Precise p A T) (le : S ≤ T) : Precise p A S :=
  fun r hr => a r (hr.trans le)

theorem fixedFaults (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (h2 : Single J (h*h))
    {l : Script (Fin n)} {i : Bool} (ok : valid J i l) (le : 4*l.length ≤ T)
    (V : Finset (Fin n)) (two : V.card ≤ 2) (j : ℕ) :
    prob (pair p q) (fun w => j ≤ faultCount colours w h (blank (Fin n)) V l) ≤
      (l.length*fee J T (1/((n:ℝ)-T-1)))^j := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  have fit : width (blank (Fin n)) + 2*l.length*V.card ≤ T := by
    rw [startWidth,zero_add]
    nlinarith
  let w : H × H := (1,1)
  have z := (finePair a b ht hA).faults (one_div_nonneg.mpr (by linarith)) h2 two fit ok w j
  rw [blankCell] at z
  exact z.cost

end Ten.Inspection
end

#print axioms Ten.Inspection.seenNow
#print axioms Ten.Inspection.sameStep
#print axioms Ten.Inspection.Safe.keep
#print axioms Ten.Inspection.renewFixed
#print axioms Ten.Inspection.commonSafe
#print axioms Ten.Inspection.splitStep
#print axioms Ten.Inspection.updatePrice
#print axioms Ten.Inspection.tailSpace
#print axioms Ten.Inspection.faultPrice
#print axioms Ten.Inspection.afterRecord
#print axioms Ten.Inspection.Fresh.faults
#print axioms Ten.Inspection.allowLess
#print axioms Ten.Inspection.fixedFaults
end

section
/-!
# A branch is a recorded point at which both positive choices remain in the record
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
def branches (P : Perm X) (V : Finset X) :=
  V.filter fun x => P x ∈ V ∧ P (P x) ∈ V

theorem branchMem :
    x ∈ branches P V ↔ x ∈ V ∧ P x ∈ V ∧ P (P x) ∈ V := mem_filter

theorem branchInclusion (P : Perm X) (V D : Finset X) :
    branches P (V ∪ D) ⊆
      branches P V ∪ (D ∪ D.image P.symm ∪ D.image (P*P).symm) := by
  intro x e
  obtain ⟨a,b,c⟩ := branchMem.mp e
  rcases mem_union.mp a with a|a
  · rcases mem_union.mp b with b|b
    · rcases mem_union.mp c with c|c
      · exact mem_union_left _ (branchMem.mpr ⟨a,b,c⟩)
      exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨_,c,(P*P).symm_apply_apply x⟩))
    exact mem_union_right _ (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨_,b,P.symm_apply_apply x⟩)))
  exact mem_union_right _ (mem_union_left _ (mem_union_left _ a))

theorem branchGrowth (P : Perm X) (V D : Finset X) :
    (branches P (V ∪ D)).card ≤ (branches P V).card + 3*D.card := by
  refine (card_le_card (branchInclusion P V D)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le _ _).trans
    ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      card_image_le).trans_eq ?_)
  ring

theorem branchStep (P R : Perm X) (two : V.card ≤ 2) (m : Mask X) (i : Bool) :
    (branches P (renew m V i R i)).card ≤ (branches P (m i)).card + 12 := by
  rw [renewActive]
  refine (branchGrowth _ _ _).trans (Nat.add_le_add_left ?_ _)
  have h := card_union_le V (V.image R)
  rw [card_image_of_injective _ R.injective] at h
  omega

end Ten.Inspection
end

/-!
## An isolated nonshort pair cannot belong to a new branch
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
def closedPair (P : Perm X) (W : Finset X) (x y : X) :=
  (∀ u ∈ ({x,y} : Finset X), P (P u) ≠ u) ∧
  ∀ u ∈ ({x,y} : Finset X), ∀ v ∈ W, P u = v ∨ P v = u → v ∈ ({x,y} : Finset X)

theorem noTriple (P : Perm X) {x y a : X}
    (short : ∀ u ∈ ({x,y} : Finset X), P (P u) ≠ u)
    (one : a ∈ ({x,y} : Finset X)) (two : P a ∈ ({x,y} : Finset X))
    (three : P (P a) ∈ ({x,y} : Finset X)) : False := by
  have ne := short a one
  have e1 : P a ≠ a := fun e => ne (by rw [e,e])
  have e2 : P (P a) ≠ P a := fun e => e1 (P.injective e)
  simp only [mem_insert,mem_singleton] at one two three
  rcases one with e|e <;> rcases two with f|f <;> rcases three with g|g <;> grind

theorem closedPair.avoids (a : closedPair P W x y) (b : d ∈ branches P W) :
    d ∉ ({x,y} : Finset X) ∧ P d ∉ ({x,y} : Finset X) ∧ P (P d) ∉ ({x,y} : Finset X) := by
  obtain ⟨e,f,g⟩ := branchMem.mp b
  have mid (k : P d ∈ ({x,y} : Finset X)) : False :=
    noTriple P a.1 (a.2 _ k d e (.inr rfl)) k (a.2 _ k _ g (.inl rfl))
  exact ⟨fun k => mid (a.2 _ k _ f (.inl rfl)),mid,
    fun k => mid (a.2 _ k _ f (.inr rfl))⟩

end Ten.Inspection
end

/-!
## Changing from incident labels to the twelve forbidden transformations
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
theorem endpoint (F : Ω → Bool → Perm X) (i : Bool) (w : Ω) (g : Perm X) (x : X) :
    y ∈ ({x,jump F i g w x} : Finset X) ↔
      ∃ t ∈ ({1,g} : Finset _), jump F i t w x = y := by
  simp [jump,eq_comm]

theorem touch (ha : a ∈ ({x,jump F i g w x} : Finset X))
    (hb : b ∈ ({y,jump F i g w y} : Finset X))
    (edge : jump F i h w a = b ∨ jump F i h w b = a) :
    ∃ f ∈ risks h g, jump F i f w x = y := by
  obtain ⟨r,hr,rfl⟩ := (endpoint F i w g x).mp ha
  obtain ⟨s,hs,rfl⟩ := (endpoint F i w g y).mp hb
  have ex : ∃ t ∈ ({1,h,h⁻¹} : Finset _), jump F i t w (jump F i r w x) = jump F i s w y := by
    rcases edge with e|e
    · exact ⟨h,by simp,e⟩
    exact ⟨h⁻¹,by simp,by rw [jumpBack,Perm.inv_def,Equiv.symm_apply_eq,e]⟩
  obtain ⟨t,ht,eq⟩ := ex
  refine ⟨_,dangerMember hs hr ht,?_⟩
  rw [jumpMul,jumpMul,jumpBack,Perm.mul_apply,Perm.mul_apply,eq,Perm.inv_def,Equiv.symm_apply_apply]

theorem renewedPair (e : a ∈ renew m V i (jump F i g w) i) :
    ∃ y ∈ m i ∪ V, a ∈ ({y,jump F i g w y} : Finset X) := by
  rw [renewActive] at e
  rcases mem_union.mp e with old|step
  · exact ⟨a,mem_union_left _ old,mem_insert_self _ _⟩
  rcases mem_union.mp step with inp|out
  · exact ⟨a,mem_union_right _ inp,mem_insert_self _ _⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp out
  exact ⟨y,mem_union_right _ hy,by simp⟩

end Ten.Inspection
end

/-!
## A newly drawn source creates an isolated pair without a branch
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
theorem clearStart.closed (a : clearStart F w h g m V i x) (co : Commute (h*h) g) :
    closedPair (jump F i h w) (renew m V i (jump F i g w) i) x (jump F i g w x) := by
  constructor
  · intro u hu
    have ez := a.1
    rw [jumpMul,Perm.mul_apply] at ez
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ez
    intro e
    apply ez
    apply (jump F i g w).injective
    have eq : jump F i (h*h) w * jump F i g w = jump F i g w * jump F i (h*h) w := by
      rw [←jumpMul,←jumpMul,co.eq]
    rw [jumpMul] at eq
    exact ((congrArg (fun P : Perm _ => P x) eq).symm.trans e)
  intro u hu v hv edge
  obtain ⟨y,hy,yv⟩ := renewedPair hv
  obtain ⟨f,hf,eq⟩ := touch hu yv edge
  have e : y = x := by
    by_contra ne
    exact a.2 f hf y hy ne eq
  exact e ▸ yv

def Quiet (F : Ω → Bool → Perm X) (w : Ω) (h g : Perm X) (m : Mask X) (V : Finset X)
    (i : Bool) :=
  Safe F w h g m V i ∧ ∀ x ∈ V, x ∈ m i → jump F i g w x ∈ m i

theorem Quiet.noNew (a : Quiet F w h g m V i) (co : Commute (h*h) g)
    (e : d ∈ branches (jump F i h w) (renew m V i (jump F i g w) i)) :
    d ∈ branches (jump F i h w) (m i) := by
  let P := jump F i h w
  have old (y : X) (hy : y ∈ renew m V i (jump F i g w) i)
      (which : y = d ∨ y = P d ∨ y = P (P d)) : y ∈ m i := by
    have no (x : X) (hx : x ∈ V) (e0 : x ∉ m i) :
        y ∉ ({x,jump F i g w x} : Finset X) := by
      have h := ((a.1.fresh x hx e0).closed co).avoids e
      rcases which with eq|eq|eq
      · exact eq.symm ▸ h.1
      · exact eq.symm ▸ h.2.1
      exact eq.symm ▸ h.2.2
    rw [renewActive] at hy
    rcases mem_union.mp hy with seen|new
    · exact seen
    rcases mem_union.mp new with here|out
    · exact Classical.byContradiction fun ne => no y here ne (mem_insert_self _ _)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp out
    by_cases known : x ∈ m i
    · exact a.2 x hx known
    exact (no x hx known (by simp)).elim
  obtain ⟨u,v,r⟩ := branchMem.mp e
  exact branchMem.mpr ⟨old _ u (.inl rfl),old _ v (.inr (.inl rfl)),old _ r (.inr (.inr rfl))⟩

end Ten.Inspection
end

#print axioms Ten.Inspection.branchMem
#print axioms Ten.Inspection.branchInclusion
#print axioms Ten.Inspection.branchGrowth
#print axioms Ten.Inspection.branchStep
#print axioms Ten.Inspection.noTriple
#print axioms Ten.Inspection.closedPair.avoids
#print axioms Ten.Inspection.endpoint
#print axioms Ten.Inspection.touch
#print axioms Ten.Inspection.renewedPair
#print axioms Ten.Inspection.clearStart.closed
#print axioms Ten.Inspection.Quiet.noNew
end

section
/-!
# A new target from an old source increases the number of fresh sources
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
def vacancies (m : Mask X) (V : Finset X) (i : Bool) := (V \ m i).card

theorem vacanciesBound (m : Mask X) (V : Finset X) (i : Bool) :
    vacancies m V i ≤ V.card := card_le_card sdiff_subset

theorem Safe.advance (a : Safe F w h g m V i) :
    (V \ m i).image (jump F i g w) ⊆
      (V.image (jump F i g w) \ renew m V i (jump F i g w) (!i)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨mem,ne⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ mem,a.moves mem ne⟩

theorem Safe.persists (a : Safe F w h g m V i) :
    vacancies m V i ≤ vacancies (renew m V i (jump F i g w)) (V.image (jump F i g w)) (!i) := by
  have e := card_le_card a.advance
  rwa [card_image_of_injective _ (jump F i g w).injective] at e

theorem Safe.increases (a : Safe F w h g m V i) (b : ¬Quiet F w h g m V i) :
    vacancies m V i < vacancies (renew m V i (jump F i g w)) (V.image (jump F i g w)) (!i) := by
  have no : ¬ ∀ x ∈ V, x ∈ m i → jump F i g w x ∈ m i := fun c => b ⟨a,c⟩
  push Not at no
  obtain ⟨x,hx,old,new⟩ := no
  have e : (V \ m i).image (jump F i g w) ⊂
      (V.image (jump F i g w) \ renew m V i (jump F i g w) (!i)) := by
    refine ⟨a.advance,fun sub => ?_⟩
    have fresh : jump F i g w x ∉ renew m V i (jump F i g w) (!i) := by
      rw [renewOther]
      exact fun r => a.landing x hx new (mem_union_left _ (known _ r))
    obtain ⟨y,hy,eq⟩ := mem_image.mp (sub (mem_sdiff.mpr ⟨mem_image_of_mem _ hx,fresh⟩))
    exact (mem_sdiff.mp hy).2 ((jump F i g w).injective eq ▸ old)
  have b := card_lt_card e
  rwa [card_image_of_injective _ (jump F i g w).injective] at b

end Ten.Inspection
end

/-!
## At most three times the fault count plus two steps fail the stronger test
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
def disruptions (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) :
    Mask X → Finset X → Script X → ℕ
  | _,_,[] => 0
  | m,V,(i,g)::l => (if Quiet F w h g m V i then 0 else 1) +
      disruptions F w h (renew m V i (jump F i g w)) (V.image (jump F i g w)) l

theorem disruptionBound [Fintype X] {J : ℕ}
    (ok : valid J i l) (two : V.card ≤ 2) (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X)
    (m : Mask X) :
    disruptions F w h m V l + vacancies m V i ≤ 3*faultCount F w h m V l + 2 := by
  induction l generalizing m V i with
  | nil =>
    simpa only [disruptions,faultCount,zero_add,mul_zero] using
      (vacanciesBound m V i).trans two
  | cons a l ih =>
    obtain ⟨j,g⟩ := a
    rw [valid] at ok
    obtain ⟨rfl,_,tail⟩ := ok
    have next := ih tail (card_image_le.trans two :
      (V.image (jump F j g w)).card ≤ 2) (renew m V j (jump F j g w))
    rw [disruptions,faultCount]
    by_cases fit : Safe F w h g m V j
    · rw [ite_eq_left fit]
      by_cases q : Quiet F w h g m V j
      · rw [ite_eq_left q]
        have e := fit.persists
        omega
      rw [ite_eq_right q]
      have e := fit.increases q
      omega
    rw [ite_eq_right fit,ite_eq_right (show ¬Quiet F w h g m V j from fun e => fit e.1)]
    have e := (vacanciesBound m V j).trans two
    omega

end Ten.Inspection
end

/-!
## Histories extend by union, independently of how steps are grouped
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
def history (F : Ω → Bool → Perm X) (w : Ω) (m : Mask X) (V : Finset X) (l : Script X) :=
  bothMasks m (footprint F w V l)

theorem historyNil : history F w m V [] = m := by
  funext j
  simp [history,bothMasks,footprint,blank]

theorem fromBlank : history F w (blank X) V l = footprint F w V l := by
  funext j
  simp [history,bothMasks,blank]

theorem recordCons : history F w m V ((i,g)::l) =
    history F w (renew m V i (jump F i g w)) (V.image (jump F i g w)) l := by
  funext j
  simp only [history,bothMasks,footprint,renew,union_assoc]

theorem historyExtends (F : Ω → Bool → Perm X) (w : Ω) (m : Mask X) (V : Finset X)
    (l : Script X) (i : Bool) : m i ⊆ history F w m V l i := subset_union_left

theorem arriveNil : arrive F w V [] = V := by simp [arrive,travel]

theorem arriveCons : arrive F w V ((i,g)::l) = arrive F w (V.image (jump F i g w)) l := by
  simp [arrive,travel,image_image,Function.comp_def]

theorem arriveAppend : arrive F w V (l++u) = arrive F w (arrive F w V l) u := by
  simp [arrive,travelAppend,image_image,Function.comp_def]

theorem historyAppend :
    history F w m V (l++u) = history F w (history F w m V l) (arrive F w V l) u := by
  induction l generalizing m V with
  | nil => rw [List.nil_append,historyNil,arriveNil]
  | cons e l ih =>
    obtain ⟨i,g⟩ := e
    rw [List.cons_append,recordCons,recordCons,arriveCons,ih]

end Ten.Inspection
end

/-!
## There are few recorded branch points, even in a long joint trajectory
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
def compatible (h : Perm X) (l : Script X) :=
  ∀ a ∈ l, Commute (h*h) a.2

theorem branchMono (P : Perm X) (sub : V ⊆ W) :
    branches P V ⊆ branches P W := by
  intro x e
  obtain ⟨a,b,c⟩ := branchMem.mp e
  exact branchMem.mpr ⟨sub a,sub b,sub c⟩

theorem anyBranchStep (F : Ω → Bool → Perm X) (w : Ω) (V : Finset X) (m : Mask X)
    (two : V.card ≤ 2) (i j : Bool) (co : Commute (h*h) g) :
    (branches (jump F i h w) (renew m V j (jump F j g w) i)).card ≤
      (branches (jump F i h w) (m i)).card + 12*(if Quiet F w h g m V j then 0 else 1) := by
  by_cases e : i = j
  · subst i
    by_cases q : Quiet F w h g m V j
    · rw [ite_eq_left q,mul_zero,add_zero]
      exact card_le_card fun _ e => q.noNew co e
    rw [ite_eq_right q,mul_one]
    exact branchStep _ _ two _ _
  have h : i = (!j) := by cases i <;> cases j <;> simp_all
  rw [h,renewOther]
  exact Nat.le_add_right _ _

theorem branchTotal (F : Ω → Bool → Perm X) (w : Ω) (m : Mask X)
    (two : V.card ≤ 2) (i : Bool) (co : compatible h l) :
    (branches (jump F i h w) (history F w m V l i)).card ≤
      (branches (jump F i h w) (m i)).card + 12*disruptions F w h m V l := by
  induction l generalizing m V with
  | nil => simp [disruptions,historyNil]
  | cons a l ih =>
    obtain ⟨j,g⟩ := a
    have c : compatible h l := fun a ha => co a (List.mem_cons_of_mem _ ha)
    have step := anyBranchStep F w V m two i j (show Commute (h*h) g from co (j,g) (by simp))
    rw [recordCons,disruptions,mul_add,←add_assoc]
    exact (ih _ (card_image_le.trans two) c).trans (Nat.add_le_add_right step _)

theorem branchFinal [Fintype X] {J : ℕ} {j : Bool}
    (two : V.card ≤ 2) (ok : valid J j l) (co : compatible h l)
    (F : Ω → Bool → Perm X) (w : Ω) (i : Bool) :
    (branches (jump F i h w) (footprint F w V l i)).card ≤
      12*(3*faultCount F w h (blank X) V l + 2) := by
  have e := branchTotal F w (blank X) two i co
  rw [fromBlank] at e
  have z : branches (jump F i h w) (blank X i) = ∅ := by simp [branches,blank]
  rw [z,card_empty,zero_add] at e
  have b := disruptionBound ok two F w h (blank X)
  exact e.trans (Nat.mul_le_mul_left _ (by omega))

end Ten.Inspection
end

#print axioms Ten.Inspection.vacanciesBound
#print axioms Ten.Inspection.Safe.advance
#print axioms Ten.Inspection.Safe.persists
#print axioms Ten.Inspection.Safe.increases
#print axioms Ten.Inspection.disruptionBound
#print axioms Ten.Inspection.historyNil
#print axioms Ten.Inspection.fromBlank
#print axioms Ten.Inspection.recordCons
#print axioms Ten.Inspection.historyExtends
#print axioms Ten.Inspection.arriveNil
#print axioms Ten.Inspection.arriveCons
#print axioms Ten.Inspection.arriveAppend
#print axioms Ten.Inspection.historyAppend
#print axioms Ten.Inspection.branchMono
#print axioms Ten.Inspection.anyBranchStep
#print axioms Ten.Inspection.branchTotal
#print axioms Ten.Inspection.branchFinal
end

section
/-!
# An uninterrupted part of a path cannot create a branch or lose freshness
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
theorem disruptionsAppend :
    disruptions F w h m V (l++u) =
      disruptions F w h m V l + disruptions F w h (history F w m V l) (arrive F w V l) u := by
  induction l generalizing m V with
  | nil => rw [List.nil_append,disruptions,historyNil,arriveNil,zero_add]
  | cons x l ih =>
    obtain ⟨i,g⟩ := x
    rw [List.cons_append,disruptions,disruptions,recordCons,arriveCons,ih,add_assoc]

theorem quietPart (e : disruptions F w h m V (l++u) = 0) :
    disruptions F w h m V l = 0 ∧
    disruptions F w h (history F w m V l) (arrive F w V l) u = 0 :=
  Nat.add_eq_zero_iff.mp (disruptionsAppend.symm.trans e)

theorem quietHead (e : disruptions F w h m V ((i,g)::l) = 0) :
    Quiet F w h g m V i ∧
      disruptions F w h (renew m V i (jump F i g w)) (V.image (jump F i g w)) l = 0 := by
  rw [disruptions] at e
  split at e
  · exact ⟨by assumption,by omega⟩
  omega

theorem fewerBranches (e : disruptions F w h m V l = 0) (co : compatible h l) (k : Bool) :
    branches (jump F k h w) (history F w m V l k) ⊆ branches (jump F k h w) (m k) := by
  induction l generalizing m V with
  | nil => rw [historyNil]
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    rw [recordCons]
    refine Subset.trans ((ih (quietHead e).2) (fun x hx => co x (List.mem_cons_of_mem _ hx))) ?_
    by_cases eq : k = i
    · subst k
      exact fun _ t => (quietHead e).1.noNew (co (i,g) (by simp)) t
    have q : k = (!i) := by cases k <;> cases i <;> simp_all
    rw [q,renewOther]

theorem staysFree [Fintype X] {J : ℕ} {j : Bool}
    (fit : Aligned J i j l u) (quiet : disruptions F w h m V l = 0)
    (hx : x ∈ V) (fresh : x ∉ m i) :
    travel F w l x ∉ history F w m V l j := by
  induction fit generalizing V m x with
  | done => rw [historyNil,travel,Perm.one_apply];exact fresh
  | more _ _ ih =>
    obtain ⟨ok,tail⟩ := quietHead quiet
    rw [travel,recordCons,Perm.mul_apply]
    exact ih tail (mem_image_of_mem _ hx) (ok.1.moves hx fresh)

end Ten.Inspection
end

/-!
## A group beginning with all sources free passes the spacing test if there are no disruptions
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
theorem cutBefore [Fintype X] {J : ℕ} {j : Bool} (fit : valid J i (l++(j,g)::u)) :
    Aligned J i j l l := by
  induction l generalizing i with
  | nil =>
    rw [List.nil_append,valid] at fit
    rw [fit.1]
    exact .done _
  | cons a l ih =>
    obtain ⟨k,f⟩ := a
    rw [List.cons_append,valid] at fit
    obtain ⟨rfl,b,c⟩ := fit
    exact .more (Single.both b) (ih c)

theorem quietClean [Fintype X] {J : ℕ} (fit : valid J i l)
    (quiet : disruptions F w h m V l = 0)
    (all : ∀ x ∈ V, x ∉ m i) : Spaced F h V l w := by
  intro b u j g split
  subst l
  have before := cutBefore fit
  obtain ⟨start,rest⟩ := quietPart quiet
  have current := (quietHead rest).1.1
  have free (x : X) (hx : x ∈ arrive F w V b) : x ∉ history F w m V b j := by
    obtain ⟨x,mem,rfl⟩ := mem_image.mp hx
    exact staysFree before start mem (all x mem)
  have sub : footprint F w V b j ⊆ history F w m V b j := subset_union_right
  refine ⟨fun x hx seen => free x hx (sub seen),?_⟩
  intro f hf y hy x hx eq
  have e := current.unit hy (free _ hy) hf
  rw [(jumpEq _ _ _ _ _ _).mpr eq.symm] at e
  exact e (union_subset_union sub (Subset.refl _) hx)

end Ten.Inspection
end

/-!
## Every expanded block uses commuting powers of the template permutation
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
theorem compatible.append (a : compatible h l) (b : compatible h u) : compatible h (l++u) :=
  fun x hx => (List.mem_append.mp hx).elim (a x) (b x)

theorem compatible.one (h : Perm X) (i : Bool) (co : Commute (h*h) g) :
    compatible h [(i,g)] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact co

theorem sizeComm (h : Perm X) (d : Bool) : Commute (h*h) (size h d) := by
  cases d
  · change h*h*h = h*(h*h)
    exact mul_assoc _ _ _
  exact Commute.refl _

theorem orientedComm (h : Perm X) (s d : Bool) : Commute (h*h) (oriented h s d) := by
  cases s
  · exact sizeComm _ _
  exact (sizeComm _ _).inv_right

theorem expandComm (h : Perm X) (d : ℕ → Bool) (r : ℕ) (co : Commute (h*h) g) :
    compatible h (expand h d r g) := by
  induction r generalizing g with
  | zero => exact compatible.one h _ co
  | succ r ih =>
    rw [expand]
    exact (ih (sizeComm h (d r))).append
      ((compatible.one h _ co).append (ih (sizeComm h (d r)).inv_right))

theorem doubleComm (h : Perm X) (d : ℕ → Bool) (r : ℕ) (s u : Bits) :
    compatible h (double h d r s u) :=
  (expandComm h d r (orientedComm h s.1 u.1)).append
    (compatible.one h true (orientedComm h s.2 u.2))

theorem scriptComm (h : Perm X) (d : ℕ → Bool) (r : ℕ) {k : ℕ} (s u : Code k) :
    compatible h (script h d r s u) := by
  induction k with
  | zero => simp [script,compatible]
  | succ k ih =>
    rw [script]
    exact (doubleComm _ _ _ _ _).append (ih _ _)

end Ten.Inspection
end

#print axioms Ten.Inspection.disruptionsAppend
#print axioms Ten.Inspection.quietPart
#print axioms Ten.Inspection.quietHead
#print axioms Ten.Inspection.fewerBranches
#print axioms Ten.Inspection.staysFree
#print axioms Ten.Inspection.cutBefore
#print axioms Ten.Inspection.quietClean
#print axioms Ten.Inspection.compatible.append
#print axioms Ten.Inspection.compatible.one
#print axioms Ten.Inspection.sizeComm
#print axioms Ten.Inspection.orientedComm
#print axioms Ten.Inspection.expandComm
#print axioms Ten.Inspection.doubleComm
#print axioms Ten.Inspection.scriptComm
end

section
/-!
# A large forward orbit forces growth within K moves
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X S : Type*} {P : Bits → Perm X} {K k l : ℕ} {x : X} 
def Wide (P : Bits → Perm X) (x : X) (K : ℕ) :=
  ∀ V : Finset X, x ∈ V → (∀ y ∈ V, ∀ u, P u y ∈ V) → K < V.card

theorem closedUnder {V : Finset X} (P : Perm X) (a : ∀ y ∈ V, P y ∈ V) :
    V.image P = V := by
  have sub : V.image P ⊆ V := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact a x hx
  exact eq_of_subset_of_card_le sub (card_image_of_injective _ P.injective).ge

theorem Wide.next (a : Wide P x K) (u : Bits) : Wide P (P u x) K := by
  intro V hV cl
  apply a V _ cl
  have e := closedUnder (P u) (fun y hy => cl y hy u)
  have m : P u x ∈ V.image (P u) := by rwa [e]
  obtain ⟨y,hy,e⟩ := mem_image.mp m
  exact (P u).injective e ▸ hy

def reach (P : Bits → Perm X) (x : X) : ℕ → Finset X
  | 0 => {x}
  | k+1 => insert x (univ.biUnion fun u => reach P (P u x) k)

theorem reachSelf (P : Bits → Perm X) (x : X) (k : ℕ) : x ∈ reach P x k := by
  cases k <;> simp [reach]

theorem reachNext (P : Bits → Perm X) (u : Bits) (x : X) (k : ℕ) :
    reach P (P u x) k ⊆ reach P x (k+1) := by
  intro y hy
  rw [reach]
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,mem_univ _,hy⟩)

theorem reachMono (P : Bits → Perm X) (x : X) (k : ℕ) : reach P x k ⊆ reach P x (k+1) := by
  induction k generalizing x with
  | zero => exact singleton_subset_iff.mpr (reachSelf P x 1)
  | succ k ih =>
    intro y hy
    rw [reach] at hy
    rcases mem_insert.mp hy with rfl|un
    · exact reachSelf _ _ _
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp un
    exact reachNext _ _ _ _ (ih _ hu)

theorem reachMove {y : X} (mem : y ∈ reach P x k) (u : Bits) :
    P u y ∈ reach P x (k+1) := by
  induction k generalizing x with
  | zero =>
    have e : y = x := mem_singleton.mp mem
    rw [e]
    exact reachNext _ u _ _ (reachSelf _ _ _)
  | succ k ih =>
    rw [reach] at mem
    rcases mem_insert.mp mem with rfl|un
    · exact reachNext _ u _ _ (reachSelf _ _ _)
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp un
    exact reachNext _ _ _ _ (ih hv)

theorem Wide.grow (a : Wide P x K) (le : k ≤ K) : k < (reach P x k).card := by
  induction k with
  | zero => exact card_pos.mpr ⟨_,reachSelf _ _ _⟩
  | succ k ih =>
    have sub := reachMono P x k
    by_cases e : reach P x k = reach P x (k+1)
    · have cl (y : X) (hy : y ∈ reach P x k) (u : Bits) : P u y ∈ reach P x k :=
        e.symm ▸ reachMove hy u
      rw [←e]
      exact le.trans_lt (a _ (reachSelf _ _ _) cl)
    have q := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)
    have z := ih (by omega)
    omega

end Ten.Inspection
end

/-!
## A four-way walk with a diminishing set of possible branches
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X S : Type*} {P : Bits → Perm X} {K k l : ℕ} {x : X} 
structure Reader (P : Bits → Perm X) (S : Type*) where
  atPoint : S → X
  advance : S → Bits → S
  permit : S → Bits → Prop
  possible : S → Finset X
  motion : ∀ s u, atPoint (advance s u) = P u (atPoint s)
  fewer : ∀ s u, permit s u → possible (advance s u) ⊆ possible s
  fork : ∀ s, (∀ u, permit s u) → atPoint s ∈ possible s

namespace Reader

variable (R : Reader P S)

def accepts : {k : ℕ} → S → Code k → Prop
  | 0,_,_ => True
  | _+1,s,u => R.permit s (u 0) ∧ accepts (R.advance s (u 0)) (Fin.tail u)

def price (s : S) (k : ℕ) := U fun u : Code k => chance (R.accepts s u)

theorem head (s : S) (z : Bits) (v : Code k) :
    R.accepts s (Fin.cons (α:=fun _ => Bits) z v) ↔
      R.permit s z ∧ R.accepts (R.advance s z) v := by
  rw [accepts,Fin.cons_zero,Fin.tail_cons]

theorem full {s : S} (h : ∀ u : Code (k+1), R.accepts s u) :
    reach P (R.atPoint s) k ⊆ R.possible s := by
  have first {j : ℕ} {t : S} (good : ∀ u : Code (j+1), R.accepts t u) (z : Bits) : R.permit t z :=
    ((R.head t z (fun _ => z)).mp (good _)).1
  induction k generalizing s with
  | zero => exact singleton_subset_iff.mpr (R.fork s (first h))
  | succ k ih =>
    intro x hx
    rw [reach] at hx
    rcases mem_insert.mp hx with rfl|un
    · exact R.fork s (first h)
    obtain ⟨z,_,mem⟩ := mem_biUnion.mp un
    rw [← R.motion] at mem
    exact R.fewer s z (first h z) (ih (fun u => ((R.head s z u).mp (h _)).2) mem)

theorem forbidden (s : S) (large : Wide P (R.atPoint s) K) (few : (R.possible s).card ≤ K) :
    ∃ u : Code (K+1), ¬R.accepts s u := by
  by_contra! h
  exact (not_le.mpr (large.grow le_rfl)) ((card_le_card (R.full h)).trans few)

end Reader

end Ten.Inspection
end

/-!
## An exact recurrence for the probability of following the prescribed branches
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X S : Type*} {P : Bits → Perm X} {K k l : ℕ} {x : X} 
namespace Reader
variable (R : Reader P S)
def consEquiv (k : ℕ) : (Bits × Code k) ≃ Code (k+1) where
  toFun p := Fin.cons (α:=fun _ => Bits) p.1 p.2
  invFun f := (f 0,Fin.tail f)
  left_inv := by intro p; simp
  right_inv := by intro p; exact Fin.cons_self_tail _

theorem recurrence (s : S) (k : ℕ) :
    R.price s (k+1) =
      U fun z : Bits => chance (R.permit s z) * R.price (R.advance s z) k := by
  let f (p : Bits × Code k) := chance (R.permit s p.1) * chance (R.accepts (R.advance s p.1) p.2)
  have a : U f = R.price s (k+1) := by
    refine U_equiv (consEquiv k) f (fun u => chance (R.accepts s u)) ?_
    rintro ⟨z,v⟩
    rw [show consEquiv k (z,v) = Fin.cons (α:=fun _ => Bits) z v from rfl,R.head]
    by_cases h : R.permit s z <;> simp [f,chance,h]
  rw [←a,U_prod]
  exact congrArg U (funext fun z =>
    U_mul (chance (R.permit s z)) (fun u => chance (R.accepts (R.advance s z) u)))

def rate (K : ℕ) := 1-1/(4:ℝ)^(K+1)

theorem rateNN (K : ℕ) : 0 ≤ rate K :=
  sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))

theorem rateLT (K : ℕ) : rate K < 1 :=
  sub_lt_self _ (by positivity)

theorem upper (s : S) (k : ℕ) : R.price s k ≤ 1 := by
  apply U_le
  intro u
  unfold chance
  split <;> norm_num

theorem gap (s : S) (large : Wide P (R.atPoint s) K) (few : (R.possible s).card ≤ K) :
    R.price s (K+1) ≤ rate K := by
  obtain ⟨u,h⟩ := R.forbidden s large few
  have pay (v : Code (K+1)) : chance (R.accepts s v) ≤ 1-(if v = u then 1 else 0) := by
    by_cases e : v = u
    · subst v; simp [chance,h]
    rw [ite_eq_right e,sub_zero]
    unfold chance
    split <;> norm_num
  refine (U_mono pay).trans_eq ?_
  rw [U_sub,U_const]
  simp [U,rate]

end Reader

end Ten.Inspection
end

/-!
## The chance of staying inside the record for a full window is exponentially small
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X S : Type*} {P : Bits → Perm X} {K k l : ℕ} {x : X} 
namespace Reader
variable (R : Reader P S)
theorem through (s : S) (large : Wide P (R.atPoint s) K) (few : (R.possible s).card ≤ K)
    (k : ℕ) {b : ℝ}
    (tail : ∀ t : S, Wide P (R.atPoint t) K → (R.possible t).card ≤ K → R.price t l ≤ b) :
    R.price s (l+k) ≤ R.price s k*b := by
  induction k generalizing s with
  | zero =>
    have one : R.price s 0 = 1 := by simp [price,accepts,chance,U_const]
    rw [Nat.add_zero,one,one_mul]
    exact tail _ large few
  | succ k ih =>
    rw [←Nat.add_assoc,R.recurrence,R.recurrence,← U_mulR]
    apply U_mono
    intro z
    by_cases permit : R.permit s z
    · have orbits := large.next z
      rw [← R.motion] at orbits
      have dec := (card_le_card (R.fewer s z permit)).trans few
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _ orbits dec) (chancePos _)
    simp [chance,permit]

theorem decay (s : S) (large : Wide P (R.atPoint s) K)
    (few : (R.possible s).card ≤ K) {j : ℕ} (blocks : j*(K+1) ≤ k) :
    R.price s k ≤ rate K ^ j := by
  induction j generalizing s k with
  | zero => rw [pow_zero];exact R.upper _ _
  | succ j ih =>
    rw [Nat.succ_mul] at blocks
    let q := k - (K+1)
    have fit : j*(K+1) ≤ q := by unfold q;omega
    have back : k = q+(K+1) := by unfold q;omega
    rw [back,pow_succ']
    exact (R.through s large few (K+1) (l:=q) (fun t h f => ih t h f fit)).trans
      (mul_le_mul_of_nonneg_right (R.gap _ large few) (pow_nonneg (rateNN _) _))

end Reader

end Ten.Inspection
end

#print axioms Ten.Inspection.closedUnder
#print axioms Ten.Inspection.Wide.next
#print axioms Ten.Inspection.reachSelf
#print axioms Ten.Inspection.reachNext
#print axioms Ten.Inspection.reachMono
#print axioms Ten.Inspection.reachMove
#print axioms Ten.Inspection.Wide.grow
#print axioms Ten.Inspection.Reader.head
#print axioms Ten.Inspection.Reader.full
#print axioms Ten.Inspection.Reader.forbidden
#print axioms Ten.Inspection.Reader.recurrence
#print axioms Ten.Inspection.Reader.rateNN
#print axioms Ten.Inspection.Reader.rateLT
#print axioms Ten.Inspection.Reader.upper
#print axioms Ten.Inspection.Reader.gap
#print axioms Ten.Inspection.Reader.through
#print axioms Ten.Inspection.Reader.decay
end

section
/-!
# Exposing the first magnitude choice of a pair of positive blocks
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
variable {r J : ℕ} {step : ℕ → Bool} {j : Bool}
def plus : Bits := (false,false)

def leading (h : Perm X) (d : ℕ → Bool) : ℕ → Script X
  | 0 => []
  | r+1 => expand h d r (size h (d r))

def active : ℕ → Bool
  | 0 => false
  | _+1 => true

theorem leadingComm (h : Perm X) (d : ℕ → Bool) (r : ℕ) :
    compatible h (leading h d r) := by
  cases r
  · simp [leading,compatible]
  exact expandComm _ _ _ (sizeComm _ _)

theorem centreSplit [Fintype X] (h2 : Single J (h*h)) (d : ℕ → Bool) (r : ℕ) (z : Bits) :
    ∃ u : Script X, double h d r plus z = leading h d r ++ (active r,size h z.1)::u ∧
      Aligned J (!(active r)) false u u := by
  have last := matchStep (h2.size z.2).both true
  cases r with
  | zero => exact ⟨_,rfl,last⟩
  | succ r =>
    have b := (expandMatch h2 d r (h2.size (d r)).back.both).link last
    refine ⟨_,?_,b⟩
    rw [double,expand,List.append_assoc,leading,active]
    rfl

end Ten.Inspection
end

/-!
## Tracing a recorded endpoint back to the first independent choice
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
variable {r J : ℕ} {step : ℕ → Bool} {j : Bool}
theorem hadBoth [Fintype X] (fit : Aligned J (!i) j u u) (hx : x ∈ V)
    (q : disruptions F w h m V ((i,g)::u) = 0)
    (seen : travel F w ((i,g)::u) x ∈ history F w m V ((i,g)::u) j) :
    x ∈ m i ∧ jump F i g w x ∈ m i := by
  rw [travel,Perm.mul_apply,recordCons] at seen
  have y : jump F i g w x ∈ m i := by
    by_contra new
    have free : jump F i g w x ∉ renew m V i (jump F i g w) (!i) := by
      rw [renewOther]
      exact fun e => (quietHead q).1.1.landing x hx new (mem_union_left _ (known _ e))
    exact staysFree fit (quietHead q).2 (mem_image_of_mem _ hx) free seen
  exact ⟨Classical.byContradiction (fun ne => (quietHead q).1.1.wins hx ne y),y⟩

def remains (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (m : Mask X)
    (V : Finset X) (x : X) (l : Script X) :=
  x ∈ V ∧ disruptions F w h m V l = 0 ∧ travel F w l x ∈ history F w m V l false

theorem centreKnown [Fintype X] (h2 : Single J (h*h)) {z : Bits}
    (a : remains F w h m V x (double h step r plus z)) :
    let y := travel F w (leading h step r) x
    let M := history F w m V (leading h step r) (active r)
    y ∈ M ∧ jump F (active r) (size h z.1) w y ∈ M := by
  obtain ⟨u,eq,fit⟩ := centreSplit h2 step r z
  obtain ⟨hx,q,seen⟩ := a
  rw [eq,travelAppend,Perm.mul_apply,historyAppend] at seen
  rw [eq] at q
  exact hadBoth fit (mem_image_of_mem _ hx) (quietPart q).2 seen

end Ten.Inspection
end

/-!
## All four continuations are possible only at a previously recorded branch
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
variable {r J : ℕ} {step : ℕ → Bool} {j : Bool}
def options (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (m : Mask X) :=
  (branches (jump F (active r) h w) (m (active r))).image (travel F w (leading h d r)).symm

theorem optionsBound (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X)
    (d : ℕ → Bool) (r : ℕ) (m : Mask X) :
    (options F w h d r m).card = (branches (jump F (active r) h w) (m (active r))).card :=
  card_image_of_injective _ (travel _ _ _).symm.injective

theorem fewerOptions (e : disruptions F w h m V l = 0) (co : compatible h l)
    (d : ℕ → Bool) (r : ℕ) :
    options F w h d r (history F w m V l) ⊆ options F w h d r m :=
  image_mono _ (fewerBranches e co _)

theorem knownFork [Fintype X] (h2 : Single J (h*h))
    (live : ∀ z, remains F w h m V x (double h step r plus z)) :
    x ∈ options F w h step r m := by
  have a := centreKnown h2 (live (false,false))
  have b := centreKnown h2 (live (true,false))
  have both : travel F w (leading h step r) x ∈
      branches (jump F (active r) h w) (history F w m V (leading h step r) (active r)) := by
    apply branchMem.mpr
    refine ⟨a.1,a.2,?_⟩
    have high := b.2
    change jump F (active r) (h*h) w _ ∈ _ at high
    rwa [jumpMul,Perm.mul_apply] at high
  have e := (live (false,false)).2.1
  obtain ⟨u,shape,_⟩ := centreSplit h2 step r (false,false)
  rw [shape] at e
  apply fewerOptions (quietPart e).1 (leadingComm _ _ _) step r
  exact mem_image.mpr ⟨_,both,Equiv.symm_apply_apply _ _⟩

end Ten.Inspection
end

/-!
## The finite-state test for staying in the old record
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
variable {r J : ℕ} {step : ℕ → Bool} {j : Bool}
abbrev Batch (X : Type*) := Mask X × Finset X × X

def four (a b : Perm X) (z : Bits) := move a b plus z

def inspector [Fintype X] (F : Ω → Bool → Perm X) (w : Ω)
    (h2 : Single J (h*h)) (d : ℕ → Bool) (r : ℕ) :
    Reader (four (jump F true h w) (nested F h d w r)) (Batch X) where
  atPoint s := s.2.2
  advance s z :=
    let l := double h d r plus z
    (history F w s.1 s.2.1 l,arrive F w s.2.1 l,travel F w l s.2.2)
  permit s z := remains F w h s.1 s.2.1 s.2.2 (double h d r plus z)
  possible s := options F w h d r s.1
  motion s z := congrArg (fun P : Perm X => P s.2.2) (doubleTravel F h d w r plus z)
  fewer _ z e := fewerOptions e.2.1 (doubleComm h d r plus z) d r
  fork _ e := knownFork h2 e

theorem remains.both [Fintype X] (ok : Aligned J false false u u)
    (e : remains F w h m V x (l++u)) :
    remains F w h m V x l ∧
      remains F w h (history F w m V l) (arrive F w V l) (travel F w l x) u := by
  obtain ⟨hx,q,seen⟩ := e
  obtain ⟨a,b⟩ := quietPart q
  rw [travelAppend,Perm.mul_apply,historyAppend] at seen
  have mem : travel F w l x ∈ arrive F w V l := mem_image_of_mem _ hx
  refine ⟨⟨hx,a,?_⟩,mem,b,seen⟩
  exact Classical.byContradiction (fun ne => staysFree ok b mem ne seen)

end Ten.Inspection
end

/-!
## Probability of remaining in the record for k pairs on a specified trajectory
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
variable {f t : Perm X} {V W : Finset X}
variable {P R : Perm X} {S D W' : Finset X} {a b d : X}
variable {r J : ℕ} {step : ℕ → Bool} {j : Bool}
def positive (k : ℕ) : Code k := fun _ => plus

theorem remains.accepted [Fintype X] {k : ℕ} {v : Code k} (h2 : Single J (h*h))
    (e : remains F w h m V x (script h step r (positive k) v)) :
    (inspector F w h2 step r).accepts (m,V,x) v := by
  induction k generalizing m V x with
  | zero => trivial
  | succ k ih =>
    rw [script] at e
    obtain ⟨a,b⟩ := e.both (scriptMatch h2 step r _ _ _)
    rw [Reader.accepts]
    exact ⟨a,ih b⟩

theorem escape [Fintype X] {K k j : ℕ} (h2 : Single J (h*h))
    (large : Wide (four (jump F true h w) (nested F h step w r)) x K)
    (few : (options F w h step r m).card ≤ K) (blocks : j*(K+1) ≤ k) (V : Finset X) :
    prob (uniform (Code k)) (fun u =>
      remains F w h m V x (script h step r (positive k) u)) ≤ Reader.rate K ^ j := by
  let M := inspector F w h2 step r
  have a := M.decay (m,V,x) large few blocks
  rw [Reader.price,← uniformMean] at a
  exact (probMono _ (B:=fun u => M.accepts (m,V,x) u)
    (fun _ e => remains.accepted h2 e)).trans a

end Ten.Inspection
end

#print axioms Ten.Inspection.leadingComm
#print axioms Ten.Inspection.centreSplit
#print axioms Ten.Inspection.hadBoth
#print axioms Ten.Inspection.centreKnown
#print axioms Ten.Inspection.optionsBound
#print axioms Ten.Inspection.fewerOptions
#print axioms Ten.Inspection.knownFork
#print axioms Ten.Inspection.remains.both
#print axioms Ten.Inspection.remains.accepted
#print axioms Ten.Inspection.escape
end
