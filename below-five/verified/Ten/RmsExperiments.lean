import Ten.SmallOrbits
import Ten.LargeOrbitLaw
import Ten.PrefixLaw
import Ten.TraceOrCycles
import Ten.KernelRoute

section
/-!
# Lower as well as upper estimates on a partially exposed bijection
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω] [Fintype Y] {p : Law Ω}
    {A B C : Ω → Prop} {S U : Finset Ω} {a b c : ℝ} {f : Ω → Y}
def Ensures (p : Law Ω) (S : Finset Ω) (a : ℝ) (A : Ω → Prop) : Prop :=
  a*(∑ w ∈ S, p.w w) ≤ ∑ w ∈ S, p.w w * chance (A w)

theorem Ensures.cost (h : Ensures p univ a A) : a ≤ prob p A := by
  rwa [Ensures,p.total,mul_one] at h

theorem Ensures.weaken (h : Ensures p S a A) (le : b ≤ a) : Ensures p S b A :=
  (mul_le_mul_of_nonneg_right le (sum_nonneg fun i _ => p.nn i)).trans h

theorem Ensures.extend (h : Ensures p S a A)
    (sub : ∀ w ∈ S, A w → B w) : Ensures p S a B :=
  le_trans h (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (chanceMono (sub i hi)) (p.nn i))

theorem Ensures.omitBad (h : Ensures p S a A) (bad : Bounds p S b B)
    (sub : ∀ w ∈ S, A w → B w ∨ C w) : Ensures p S (a-b) C := by
  unfold Ensures at h ⊢
  unfold Bounds at bad
  rw [sub_mul,sub_le_iff_le_add]
  refine h.trans (le_trans ?_ (add_le_add le_rfl bad))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (p.nn i)
  by_cases e : A i
  · rcases sub i hi e with f|f
    · exact (chanceMono (fun _ => f)).trans (le_add_of_nonneg_left (chancePos _))
    exact (chanceMono (fun _ => f)).trans (le_add_of_nonneg_right (chancePos _))
  rw [chance,ite_eq_right e]
  exact add_nonneg (chancePos _) (chancePos _)

theorem Bounds.compl (h : Bounds p S a A) : Ensures p S (1-a) (fun i => ¬A i) := by
  have full : Ensures p S 1 (fun _ => True) := by simp [Ensures,chance]
  exact full.omitBad h (fun i _ _ => Classical.em (A i))

omit [Fintype Ω] in
theorem revSlices (S : Finset Ω) (f : Ω → Y) (g h : Ω → ℝ)
    (checks : ∀ w ∈ S,
      ∑ v ∈ slice S f (f w), g v ≤ ∑ v ∈ slice S f (f w), h v) :
    ∑ v ∈ S, g v ≤ ∑ v ∈ S, h v := by
  rw [←overSlices S f g,←overSlices S f h]
  apply sum_le_sum
  intro y _
  by_cases e : (slice S f y).Nonempty
  · obtain ⟨v,hv⟩ := e
    obtain ⟨m,rfl⟩ := mem_filter.mp hv
    exact checks v m
  rw [not_nonempty_iff_eq_empty.mp e]
  simp

end Ten.Inspection
end

/-!
## Multiplying conditional estimates without conditioning on events of zero probability
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω] [Fintype Y] {p : Law Ω}
    {A B C : Ω → Prop} {S U : Finset Ω} {a b c : ℝ} {f : Ω → Y}
theorem Ensures.follow (h : Ensures p S a A) (f : Ω → Y) (nn : 0 ≤ b)
    (next : ∀ w ∈ S, A w → Ensures p (slice S f (f w)) b B) : Ensures p S (b*a) B := by
  unfold Ensures
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left h nn).trans
  rw [mul_sum]
  apply revSlices S f
  intro w hw
  rw [←mul_sum]
  by_cases occ : ∃ u ∈ slice S f (f w), A u
  · obtain ⟨u,hu,e⟩ := occ
    obtain ⟨s,eq⟩ := memSlice.mp hu
    rw [←eq]
    apply le_trans _ (next u s e)
    apply mul_le_mul_of_nonneg_left _ nn
    simpa only [Bounds,one_mul] using Bounds.top p (slice S f (f u)) A
  have z : ∀ u ∈ slice S f (f w), ¬A u := fun u hu k => occ ⟨u,hu,k⟩
  have q := Bounds.empty p _ _ z
  rw [Bounds,zero_mul] at q
  exact (mul_nonpos_of_nonneg_of_nonpos nn q).trans
    (sum_nonneg fun i _ => mul_nonneg (p.nn i) (chancePos _))

theorem sectionBound (p : Law Ω) (S : Finset Ω) (f : Ω → Y)
    (visible : ∀ w ∈ S, A w → ∀ v ∈ slice S f (f w), A v)
    (cover : ∀ w ∈ S, B w → A w) (nn : 0 ≤ b)
    (next : ∀ w ∈ S, A w → Bounds p (slice S f (f w)) b B) :
    ∑ w ∈ S, p.w w * chance (B w) ≤ b*∑ w ∈ S, p.w w * chance (A w) := by
  rw [mul_sum]
  apply revSlices S f
  intro w hw
  rw [←mul_sum]
  by_cases occ : ∃ u ∈ slice S f (f w), A u
  · obtain ⟨u,hu,e⟩ := occ
    obtain ⟨s,eq⟩ := memSlice.mp hu
    rw [←eq]
    have all (v) (hv : v ∈ slice S f (f u)) :
        p.w v * chance (A v) = p.w v := by rw [chance,ite_eq_left (visible u s e v hv),mul_one]
    rw [sum_congr rfl all]
    exact next u s e
  have zero : ∀ v ∈ slice S f (f w), ¬B v :=
    fun v hv k => occ ⟨v,hv,cover v (memSlice.mp hv).1 k⟩
  have q := Bounds.empty p _ _ zero
  rw [Bounds,zero_mul] at q
  exact q.trans (mul_nonneg nn (sum_nonneg fun i _ => mul_nonneg (p.nn i) (chancePos _)))

theorem Bounds.follow (h : Bounds p S a A) (f : Ω → Y) (nn : 0 ≤ b)
    (visible : ∀ w ∈ S, A w → ∀ v ∈ slice S f (f w), A v)
    (cover : ∀ w ∈ S, B w → A w)
    (next : ∀ w ∈ S, A w → Bounds p (slice S f (f w)) b B) : Bounds p S (b*a) B := by
  rw [Bounds,mul_assoc]
  exact (sectionBound p S f visible cover nn next).trans (mul_le_mul_of_nonneg_left h nn)

end Ten.Inspection
end

#print axioms Ten.Inspection.Ensures.cost
#print axioms Ten.Inspection.Ensures.omitBad
#print axioms Ten.Inspection.Bounds.compl
#print axioms Ten.Inspection.revSlices
#print axioms Ten.Inspection.Ensures.follow
#print axioms Ten.Inspection.sectionBound
#print axioms Ten.Inspection.Bounds.follow
end

section
/-!
# The fixed-point probability of a fresh letter from an upper bound on individual coordinates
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
def lowerFixed (h : Perm X) (c : ℝ) :=
  1-((Fintype.card X-(stalls h).card:ℕ):ℝ)*c

def upperFixed (h : Perm X) (c : ℝ) := (stalls h).card * c

theorem Fresh.loopLower (a : Fresh p F T c) (space : width m < T)
    (free : x ∉ m i) (h : Perm X) (w : Ω) :
    Ensures p (cell F m w) (lowerFixed h c) (fun v => jump F i h v x = x) := by
  have e := Bounds.union (stalls h)ᶜ (fun y v => F v i x = y)
    (fun y _ => a m w i x y space free)
    (A:=fun v => jump F i h v x ≠ x) (by
      intro v _ ne
      refine ⟨F v i x,mem_compl.mpr ?_,rfl⟩
      exact fun hx => ne ((jumpEq _ _ _ _ _ _).mpr (mem_filter.mp hx).2))
  rw [card_compl] at e
  exact e.compl.extend (fun _ _ h => not_not.mp h)

omit [Fintype Ω] [Fintype X] in
theorem sameLoop (a : F w i x = F v i x) (h : Perm X) :
    jump F i h w x = x ↔ jump F i h v x = x := by
  rw [jumpEq,jumpEq,a]

theorem Fresh.afterLoop (a : Fresh p F T c) (space : width m < T)
    (free : x ∉ m i) (h : Perm X) (w : Ω) (nn : 0 ≤ a0)
    (go : ∀ v ∈ cell F m w, jump F i h v x = x →
      Ensures p (cell F (add m i x) v) a0 A) :
    Ensures p (cell F m w) (a0*lowerFixed h c) A := by
  apply (a.loopLower space free h w).follow (fun v => F v i x) nn
  intro v hv eq
  rw [forwardCell _ _ hv]
  exact go v hv eq

theorem Fresh.uponLoop (a : Fresh p F T c) (space : width m + 2 ≤ T)
    (free : x ∉ m i) (h : Perm X) (w : Ω) (nn : 0 ≤ a0)
    (must : ∀ v ∈ cell F m w, A v → jump F i h v x = x)
    (go : ∀ v ∈ cell F m w, jump F i h v x = x →
      Bounds p (cell F (add m i x) v) a0 A) :
    Bounds p (cell F m w) (a0*upperFixed h c) A := by
  refine (a.stay space free h w).follow (fun v => F v i x) nn ?_ must ?_
  · intro v _ eq u hu
    exact (sameLoop (memSlice.mp hu).2 h).mpr eq
  intro v hv eq
  rw [forwardCell _ _ hv]
  exact go _ hv eq

end Ten.Inspection
end

/-!
## Revealing a path up to its final letter within a prior history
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
omit [Fintype Ω] [Fintype X] in
theorem sameHistory (a : Same F (history F w m {x} l) w v) :
    history F v m {x} l = history F w m {x} l ∧ travel F v l x = travel F w l x := by
  have e := prefixAgrees (joined.mp a).2
  exact ⟨by rw [history,history,e.1],e.2 x (mem_singleton_self _)⟩

omit [Fintype X] in
theorem historyCut (a : v ∈ cell F m w) (l : Script X) (x : X) :
    slice (cell F m w) (fun u => cell F (history F u m {x} l) u)
        (cell F (history F v m {x} l) v) =
      cell F (history F v m {x} l) v := by
  ext u
  rw [memSlice]
  constructor
  · rintro ⟨_,eq⟩
    rw [←eq]
    exact ownCell _ _ _
  intro b
  have t := memCell.mp b
  refine ⟨memCell.mpr ((memCell.mp a).thenSame (joined.mp t).1),?_⟩
  rw [(sameHistory t).1,sameCell b]

omit [Fintype X] in
theorem Ensures.afterPath (first : Ensures p (cell F m w) a0 A)
    (l : Script X) (x : X) (nn : 0 ≤ b0)
    (go : ∀ v ∈ cell F m w, A v → Ensures p (cell F (history F v m {x} l) v) b0 B) :
    Ensures p (cell F m w) (b0*a0) B := by
  apply first.follow (fun u => cell F (history F u m {x} l) u) nn
  intro v hv ha
  rw [historyCut hv]
  exact go _ hv ha

omit [Fintype X] in
theorem Bounds.afterPath {d : ℝ} (nn : 0 ≤ d) (l : Script X) (x : X)
    (go : ∀ v ∈ cell F m w, A v → Bounds p (cell F (history F v m {x} l) v) d A) :
    Bounds p (cell F m w) d A := by
  apply Bounds.combine (fun u => cell F (history F u m {x} l) u)
  intro v hv
  rw [historyCut hv]
  by_cases e : ∃ u ∈ cell F (history F v m {x} l) v, A u
  · obtain ⟨u,hu,t⟩ := e
    have b := memCell.mp hu
    have z := go u (memCell.mpr ((memCell.mp hv).thenSame (joined.mp b).1)) t
    rwa [(sameHistory b).1,sameCell hu] at z
  exact (Bounds.empty _ _ _ (fun u hu t => e ⟨u,hu,t⟩)).raise nn

omit [Fintype Ω] [Fintype X] in
theorem historyLength (F : Ω → Bool → Perm X) (w : Ω) (m : Mask X) (x : X) (l : Script X) :
    width (history F w m {x} l) ≤ width m + 2*l.length :=
  (widthMerge _ _).trans (Nat.add_le_add_left (by
    simpa only [card_singleton,mul_one] using footprintBound F w {x} l) _)

end Ten.Inspection
end

#print axioms Ten.Inspection.Fresh.loopLower
#print axioms Ten.Inspection.sameLoop
#print axioms Ten.Inspection.Fresh.afterLoop
#print axioms Ten.Inspection.Fresh.uponLoop
#print axioms Ten.Inspection.sameHistory
#print axioms Ten.Inspection.historyCut
#print axioms Ten.Inspection.Ensures.afterPath
#print axioms Ten.Inspection.Bounds.afterPath
#print axioms Ten.Inspection.historyLength
end

section
/-!
# The active colour keeps a fresh source along a path without contacts or stationary jumps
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
variable {N k K : ℕ} {v0 : Book N k}
open Function
variable {α : Type*} {R₀ T₀ : α → α} {z₀ : α} {M : ℕ}
variable {p : Bool → Perm X}
variable {c : ℕ}
def KeepsMoving (F : Ω → Bool → Perm X) (w : Ω) : X → Script X → Prop
  | _,[] => True
  | x,(i,g)::l => jump F i g w x ≠ x ∧ KeepsMoving F w (jump F i g w x) l

theorem KeepsMoving.known (e : KeepsMoving F w x l)
    (s : Same F (footprint F w {x} l) w v) : KeepsMoving F v x l := by
  induction l generalizing x with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    rw [footprint] at s
    have h := (joined.mp s)
    have q := fixedJump h.1 x (mem_singleton_self _)
    have t := h.2
    rw [image_singleton] at t
    rw [KeepsMoving,q]
    exact ⟨e.1,ih e.2 t⟩

theorem GuardedPath.freeEnd [Fintype X] (guard : GuardedPath F w h m x l)
    (moves : KeepsMoving F w x l) (fit : Aligned J i j l u) (new : x ∉ m i) :
    travel F w l x ∉ history F w m {x} l j := by
  induction fit generalizing m x with
  | done => rw [historyNil];exact new
  | more pair fit ih =>
    rw [recordCons,travel,Perm.mul_apply,enterRenew,image_singleton]
    rw [GuardedPath] at guard
    rw [KeepsMoving] at moves
    exact ih guard.2 moves.2 (guard.1.next new moves.1)

theorem defectFree [Fintype X] (fit : Aligned J i j l u) (new : x ∉ m i)
    (zero : faultCount F w h m {x} l = 0) :
    KeepsMoving F w x l ∧ holes (history F w m {x} l) (travel F w l x) = holes m x := by
  induction fit generalizing m x with
  | done => rw [historyNil];exact ⟨trivial,rfl⟩
  | @more i j g h' l v pair fit ih =>
    rw [faultCount] at zero
    split at zero
    · rename_i safe
      have fresh := safe.moves (mem_singleton_self x) new
      have out := safe.landing x (mem_singleton_self x) (safe.wins (mem_singleton_self x) new)
      have ne : jump F i g w x ≠ x := fun eq =>
        out (mem_union_right _ (mem_singleton.mpr eq))
      have diff : jump F i g w x ∉ seenAll m x := by
        intro e
        rcases mem_insert.mp e with eq|p
        · exact ne eq
        exact out (mem_union_left _ p)
      obtain ⟨motion,count⟩ := ih fresh (by simpa only [zero_add,image_singleton] using zero)
      rw [KeepsMoving,recordCons,travel,Perm.mul_apply,image_singleton,count,enterRenew]
      exact ⟨⟨ne,motion⟩,edgeCost new diff⟩
    omega

end Ten.Inspection
end

/-!
## There are no fixed labels among the endpoints of a nonstationary jump of that colour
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
variable {N k K : ℕ} {v0 : Book N k}
open Function
variable {α : Type*} {R₀ T₀ : α → α} {z₀ : α} {M : ℕ}
variable {p : Bool → Perm X}
variable {c : ℕ}
theorem CloseBy.fixed (e : CloseBy P x y) (a : P x = x) : y = x := by
  obtain ⟨s,d,rfl⟩ := e
  have q : size P d x = x := by cases d <;> simp [size,a]
  cases s
  · exact q
  exact ((size P d).symm_apply_eq.mpr q.symm)

theorem KeepsMoving.noFixed (e : KeepsMoving F w x l) (pow : WithPowers h l)
    (hy : y ∈ footprint F w {x} l i) : jump F i h w y ≠ y := by
  induction l generalizing x with
  | nil => simp [footprint,blank] at hy
  | cons a l ih =>
    obtain ⟨j,g⟩ := a
    simp only [footprint,bothMasks,image_singleton] at hy
    rcases mem_union.mp hy with first|later
    · unfold onlyAt at first
      split at first
      · rename_i r
        subst i
        have close := pow.head.near F w j x
        rcases mem_union.mp first with s|t
        · obtain rfl := mem_singleton.mp s
          exact fun q => e.1 (close.fixed q)
        obtain rfl := mem_singleton.mp t
        exact fun q => e.1 (close.rev.fixed q).symm
      simp at first
    exact ih e.2 pow.tail later

theorem Paired.transfer (ok : Paired (relabelled F w h) m)
    (s : Same F m w v) : Paired (relabelled F v h) m := by
  intro i x hx y hy z hz a b
  have lift (u : X) (hu : u ∈ m i) (e : CloseBy (relabelled F v h i) x u) :
      CloseBy (relabelled F w h i) x u := by
    obtain ⟨t,d,eq⟩ := e
    refine ⟨t,d,?_⟩
    unfold relabelled at eq ⊢
    rw [←orientLift,jumpEq,s i x hx,s i u hu,←jumpEq,orientLift]
    exact eq
  exact ok i x hx y hy z hz (lift y hy a) (lift z hz b)

theorem Paired.addFixed (ok : Paired p m) (a : p i x = x) (new : x ∉ m i) :
    Paired p (add m i x) := by
  have guard : Guarded (p i) m i x x := by
    refine ⟨id,?_,fun _ ne => (ne rfl).elim⟩
    intro hx z hz y hy e
    have eq : z = x := by simpa using hz
    subst z
    exact hx ((e.fixed a) ▸ hy)
  have eq : enter m i x x = add m i x := by
    funext j;ext y
    cases i <;> cases j <;> simp [enter,bothMasks,add,onlyAt]
  rw [←eq]
  exact ok.more guard new (by simpa using matchLoop (p i) x)

end Ten.Inspection
end

#print axioms Ten.Inspection.KeepsMoving.known
#print axioms Ten.Inspection.GuardedPath.freeEnd
#print axioms Ten.Inspection.defectFree
#print axioms Ten.Inspection.CloseBy.fixed
#print axioms Ten.Inspection.KeepsMoving.noFixed
#print axioms Ten.Inspection.Paired.transfer
#print axioms Ten.Inspection.Paired.addFixed
end

section
/-!
# Two fixed endpoints and the open path joining them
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
variable {N k K : ℕ} {v0 : Book N k}
open Function
variable {α : Type*} {R₀ T₀ : α → α} {z₀ : α} {M : ℕ}
variable {p : Bool → Perm X}
variable {c : ℕ}
def markStart (x : X) := add (blank X) true x

def spanMask (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :=
  history F w (markStart x) {x} l

def pinMask (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :=
  add (spanMask F x l w) true (travel F w l x)

structure Candidate (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (x : X) (l : Script X) : Prop where
  start : jump F true h w x = x
  moving : KeepsMoving F w x l
  different : travel F w l x ≠ x
  finish : jump F true h w (travel F w l x) = travel F w l x
  pairs : Paired (relabelled F w h) (pinMask F x l w)

theorem markWidth (x : X) : width (markStart x) = 1 := by simp [markStart,width,add,blank]

theorem markFree (x : X) : x ∉ markStart x false := by simp [markStart,add,blank]

theorem spanLength (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :
    width (spanMask F x l w) ≤ 1+2*l.length := by
  have q := historyLength F w (markStart x) x l
  rwa [markWidth] at q

theorem pinLength (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :
    width (pinMask F x l w) ≤ 2+2*l.length :=
  (oneWidth _ _ _).trans (by have := spanLength F x l w;omega)

theorem readSpan (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :
    ReadAt F w (spanMask F x l w) x l := readHistory _ _ _ _ _

theorem readPin (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :
    ReadAt F w (pinMask F x l w) x l := by
  intro j y hy
  have e := readSpan F x l w j hy
  cases j
  · exact e
  exact mem_insert_of_mem e

theorem inSpan (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :
    x ∈ spanMask F x l w true := historyExtends _ _ _ _ _ _ (memAdd _ _ _)

theorem inPin (F : Ω → Bool → Perm X) (x : X) (l : Script X) (w : Ω) :
    x ∈ pinMask F x l w true := mem_insert_of_mem (inSpan F x l w)

theorem pinFull [Fintype X] (fit : Aligned J false true l u) (ne : l ≠ [])
    (F : Ω → Bool → Perm X) (x : X) (w : Ω) :
    ∀ k, used (pinMask F x l w) ⊆ pinMask F x l w k := by
  have last : travel F w l x ∈ footprint F w {x} l false :=
    (ReadAt.ends (m:=footprint F w {x} l) (x:=x) (F:=F) (w:=w)
      (fun _ => Subset.refl _) fit ne).2
  intro k
  refine Subset.trans ?_ ((readPin F x l w).cover fit (inPin F x l w) (memAdd _ _ _) k)
  intro y hy
  simp [pinMask,spanMask,history,bothMasks,used,markStart,add,blank] at hy
  simp only [used,mem_insert,mem_union]
  by_cases e : y = travel F w l x
  · exact .inr (.inl (e.symm ▸ last))
  tauto

end Ten.Inspection
end

/-!
## The information used to recognize a candidate is contained in its record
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
variable {N k K : ℕ} {v0 : Book N k}
open Function
variable {α : Type*} {R₀ T₀ : α → α} {z₀ : α} {M : ℕ}
variable {p : Bool → Perm X}
variable {c : ℕ}
theorem stoppedPin (F : Ω → Bool → Perm X) (x : X) (l : Script X) :
    Stopped F (pinMask F x l) := by
  intro w v a
  obtain ⟨e,t⟩ := sameHistory (observe.mp a).1
  rw [pinMask,pinMask,t,spanMask,spanMask,e]

theorem Candidate.stable (pin : Candidate F w h x l) (a : Same F (pinMask F x l w) w v) :
    Candidate F v h x l := by
  obtain ⟨s,e⟩ := observe.mp a
  have t := (sameHistory s).2
  refine ⟨(sameLoop (a true x (inPin F x l w)) h).mp pin.start,?_,?_,?_,?_⟩
  · exact pin.moving.known (joined.mp s).2
  · rw [t];exact pin.different
  · rw [t];exact (sameLoop e h).mp pin.finish
  rw [stoppedPin F x l w v a]
  exact pin.pairs.transfer a

theorem Candidate.only (pin : Candidate F w h x l) (pow : WithPowers h l)
    (hz : y ∈ pinMask F x l w true) (fixed : jump F true h w y = y) :
    y = x ∨ y = travel F w l x := by
  have ne : y ∉ footprint F w {x} l true := fun e => pin.moving.noFixed pow e fixed
  simp [pinMask,spanMask,history,bothMasks,markStart,add,blank] at hz
  tauto

end Ten.Inspection
end

/-!
## Closing a candidate path after revealing its last coordinate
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
variable {N k K : ℕ} {v0 : Book N k}
open Function
variable {α : Type*} {R₀ T₀ : α → α} {z₀ : α} {M : ℕ}
variable {p : Bool → Perm X}
variable {c : ℕ}
theorem closeOnCell [Fintype X] (start : jump F true h w x = x)
    (fit : Aligned J false true l u) (pow : WithPowers h l)
    (all : GuardedPath F w h (markStart x) x l)
    (no : faultCount F w h (markStart x) {x} l = 0)
    (same : Same F (spanMask F x l w) w v)
    (finish : jump F true h v (travel F w l x) = travel F w l x) : Candidate F v h x l := by
  obtain ⟨moves,holesEq⟩ := defectFree fit (markFree x) no
  have new := all.freeEnd moves fit (markFree x)
  have ready : Paired (relabelled F w h) (markStart x) :=
    (pairedEmpty (relabelled F w h)).addFixed (i:=true) start (by simp [blank])
  have p := (all.sum pow).2 (by rw [no,holesEq];simp) ready
  obtain ⟨e,t⟩ := sameHistory same
  refine ⟨(sameLoop (same _ _ (inSpan F x l w)) h).mp start,
    moves.known (joined.mp same).2,?_,?_,?_⟩
  · rw [t]
    exact fun e => new (e.symm ▸ inSpan F x l w)
  · rw [t];exact finish
  rw [pinMask,spanMask,t,e]
  exact (p.transfer same).addFixed finish new

end Ten.Inspection
end

#print axioms Ten.Inspection.spanLength
#print axioms Ten.Inspection.pinLength
#print axioms Ten.Inspection.readPin
#print axioms Ten.Inspection.inPin
#print axioms Ten.Inspection.pinFull
#print axioms Ten.Inspection.stoppedPin
#print axioms Ten.Inspection.Candidate.stable
#print axioms Ten.Inspection.Candidate.only
#print axioms Ten.Inspection.closeOnCell
end

section
/-!
# A lower bound for the probability that a given letter is a candidate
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
def missed (J T L : ℕ) (c : ℝ) := L*(10*(T:ℝ)*c)+L*fee J T c
def pinFloor (h : Perm X) (J T L : ℕ) (c : ℝ) :=
  lowerFixed h c * (1-missed J T L c) * lowerFixed h c

theorem Fresh.clean (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (fit : valid J i l)
    (room : width m + 2*l.length ≤ T) (x : X) (w : Ω) :
    Ensures p (cell F m w) (1-missed J T l.length c) (fun v =>
      GuardedPath F v h m x l ∧ faultCount F v h m {x} l = 0) := by
  have accidents := a.faults hc h2 (show ({x} : Finset X).card ≤ 2 by simp)
    (m:=m) (l:=l) (by simpa only [card_singleton,mul_one] using room) fit w 1
  rw [pow_one] at accidents
  have either := (a.guardCost hc room h x w).add accidents
    (D:=fun v => ¬GuardedPath F v h m x l ∨ 1 ≤ faultCount F v h m {x} l)
    (fun _ _ z => z)
  apply either.compl.extend
  intro v _ b
  push Not at b
  exact ⟨b.1,by omega⟩

theorem Fresh.candidateLower (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (fit : Aligned J false true l u) (pow : WithPowers h l)
    (room : 2+2*l.length ≤ T) (nn : 0 ≤ lowerFixed h c) (limit : missed J T l.length c ≤ 1)
    (x : X) (w : Ω) :
    pinFloor h J T l.length c ≤ prob p (fun v => Candidate F v h x l) := by
  apply Ensures.cost
  rw [←blankCell F w]
  have space : width (blank X) < T := by rw [startWidth];omega
  have go : width (markStart x) + 2*l.length ≤ T := by rw [markWidth];omega
  refine a.afterLoop space (i:=true) (x:=x) (by simp [blank]) h w
    (mul_nonneg nn (sub_nonneg.mpr limit)) ?_
  intro v _ fx
  refine (a.clean hc h2 fit.ok go x v).afterPath l x nn ?_
  rintro s hs ⟨guard,no⟩
  have init := (sameLoop ((memCell.mp hs) _ _ (memAdd _ _ _)) h).mp fx
  have free := guard.freeEnd (defectFree fit (markFree x) no).1 fit (markFree x)
  have cap : width (spanMask F x l s) < T := (spanLength F x l s).trans_lt (by omega)
  exact (a.loopLower cap free h s).extend fun _ ht finish =>
    closeOnCell init fit pow guard no (memCell.mp ht) finish

end Ten.Inspection
end

/-!
## An upper bound for a second candidate away from a previously inspected path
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
def pinCeiling (h : Perm X) (T L : ℕ) (c : ℝ) :=
  (L*(10*(T:ℝ)*c) + upperFixed h c)*upperFixed h c

theorem Fresh.pinAfterStart (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : Aligned J false true l u) (space : width m + 2*l.length + 2 ≤ T)
    (free : x ∉ m false) (h : Perm X) (w : Ω) :
    Bounds p (cell F m w) (l.length*(10*(T:ℝ)*c)+upperFixed h c)
      (fun v => Candidate F v h x l) := by
  have guard := a.guardCost hc (m:=m) (l:=l) (by omega) h x w
  let B (v : Ω) := GuardedPath F v h m x l ∧ Candidate F v h x l
  refine guard.add (B:=B) ?_ (fun v _ e => or_iff_not_imp_left.mpr fun pos => ⟨not_not.mp pos,e⟩)
  apply Bounds.afterPath (by unfold upperFixed;positivity) l x
  rintro v _ ⟨good,pin⟩
  have fresh := good.freeEnd pin.moving fit free
  have cap : width (history F v m {x} l) + 2 ≤ T :=
    (Nat.add_le_add_right (historyLength F v m x l) _).trans space
  refine (a.stay cap fresh h v).restrict ?_
  rintro z hz ⟨_,p'⟩
  rw [←(sameHistory (memCell.mp hz)).2]
  exact p'.finish

theorem Fresh.candidateUpper (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : Aligned J false true l u) (space : width m + 2*l.length + 3 ≤ T)
    (free : x ∉ used m) (h : Perm X) (w : Ω) :
    Bounds p (cell F m w) (pinCeiling h T l.length c)
      (fun v => Candidate F v h x l) := by
  refine a.uponLoop (m:=m) (by omega) (unasked true free) h w
    (a0:=l.length*(10*(T:ℝ)*c)+upperFixed h c) (by unfold upperFixed; positivity)
    (fun _ _ e => e.start) ?_
  intro v _ _
  have le := oneWidth m true x
  have few : x ∉ add m true x false := unasked (m:=m) false free
  exact a.pinAfterStart hc fit (by omega) few h v

theorem Fresh.firstUpper (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : Aligned J false true l u) (space : 2*l.length + 3 ≤ T)
    (h : Perm X) (x : X) (w : Ω) :
    prob p (fun v => Candidate F v h x l) ≤ pinCeiling h T l.length c := by
  have b := a.candidateUpper hc fit (m:=blank X) (x:=x)
    (by rw [startWidth,zero_add];exact space) (by simp [used,blank]) h w
  rw [blankCell] at b
  exact b.cost

end Ten.Inspection
end

#print axioms Ten.Inspection.Fresh.clean
#print axioms Ten.Inspection.Fresh.candidateLower
#print axioms Ten.Inspection.Fresh.pinAfterStart
#print axioms Ten.Inspection.Fresh.candidateUpper
#print axioms Ten.Inspection.Fresh.firstUpper
end

section
/-!
# Conditioning on a marked path and estimating joint probabilities away from its endpoints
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
omit [Fintype X] in
theorem givenPin (p : Law Ω) (F : Ω → Bool → Perm X) (h : Perm X) (x : X) (l : Script X)
    (nn : 0 ≤ a0) (cover : ∀ w, A w → Candidate F w h x l)
    (check : ∀ w, Candidate F w h x l → Bounds p (cell F (pinMask F x l w) w) a0 A) :
    prob p A ≤ a0 * prob p (fun v => Candidate F v h x l) := by
  let M := pinMask F x l
  let f (v : Ω) := cell F (M v) v
  have eq (w : Ω) : slice univ f (f w) = cell F (M w) w := stoppedCell (stoppedPin F x l) w
  refine sectionBound p univ f ?_ (fun w _ => cover w) nn ?_
  · intro w _ pin v hv
    rw [eq] at hv
    exact pin.stable (memCell.mp hv)
  intro w _ pin
  rw [eq]
  exact check w pin

def linked (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (x y : X) (l : Script X) :=
  Candidate F w h x l ∧ Candidate F w h y l ∧ y ≠ x ∧ y ≠ travel F w l x

theorem ceilingNN (h : Perm X) (T L : ℕ) (hc : 0 ≤ c) : 0 ≤ pinCeiling h T L c := by
  unfold pinCeiling upperFixed
  positivity

theorem Fresh.jointUpper (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : Aligned J false true l u) (pow : WithPowers h l) (ne : l ≠ [])
    (space : 5+4*l.length ≤ T) (x y : X) (w : Ω) :
    prob p (fun v => linked F v h x y l) ≤ pinCeiling h T l.length c ^ 2 := by
  have nn := ceilingNN h T l.length hc
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.firstUpper hc fit (by omega) h x w) nn)
  refine givenPin p F h x l nn (fun _ b => b.1) ?_
  intro v pin
  by_cases member : y ∈ used (pinMask F x l v)
  · apply Bounds.raise _ nn
    apply Bounds.empty
    rintro z hz ⟨cand,b,lt,rt⟩
    have eq := stoppedPin F x l v z (memCell.mp hz)
    rw [←eq] at member
    exact (cand.only pow (pinFull fit ne F x z true member) b.start).elim lt rt
  have len := pinLength F x l v
  exact (a.candidateUpper hc fit (by omega) member h v).restrict (fun _ _ e => e.2.1)

end Ten.Inspection
end

/-!
## A candidate is unlikely to lie in a small orbit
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
def LivePin (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (x : X) (l : Script X)
    (d : ℕ → Bool) (r K : ℕ) :=
  Candidate F w h x l ∧ ¬TinyOrbit F w h d r K x

def liveFloor (h : Perm X) (J T L r K : ℕ) (c : ℝ) :=
  pinFloor h J T L c - extensionRate J T r K c * pinCeiling h T L c

omit [Fintype Ω] [Fintype X] in
theorem Candidate.nestedMoves (pin : Candidate F w h x l) {b : Bool}
    (eq : travel F w l = choose (nested F h step w r) b) : nested F h step w r x ≠ x := by
  intro e
  apply pin.different
  rw [eq]
  cases b <;> simp [choose,e]

theorem Fresh.liveLower (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (fit : Aligned J false true l u)
    (pow : WithPowers h l) (ne : l ≠ []) {b : Bool}
    (eq : ∀ w, travel F w l = choose (nested F h step w r) b)
    (space : 3+2*l.length+2*tourSize r K ≤ T) (nn : 0 ≤ lowerFixed h c)
    (limit : missed J T l.length c ≤ 1) (x : X) (w : Ω) :
    liveFloor h J T l.length r K c ≤ prob p (fun v => LivePin F v h x l step r K) := by
  have low := a.candidateLower hc h2 fit pow (by omega) nn limit x w
  have up := a.firstUpper hc fit (by omega) h x w
  let event (v : Ω) := Candidate F v h x l ∧ TinyOrbit F v h step r K x
  have ok : 0 ≤ extensionRate J T r K c := by
    have := feeNN J T hc
    unfold extensionRate
    positivity
  have bad : prob p event ≤ extensionRate J T r K c * pinCeiling h T l.length c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left up ok)
    refine givenPin p F h x l ok (fun _ e => e.1) ?_
    intro v pin
    have e := pinLength F x l v
    have t := a.tinyGiven hc h2 step (m:=pinMask F x l v)
      (r:=r) (K:=K) (by omega) x v (pinFull fit ne F x v)
      (known true (inPin F x l v)) (fun z hz => pin.pairs.transfer (memCell.mp hz))
    exact t.restrict fun z _ b => ⟨b.2,b.1.nestedMoves (eq z)⟩
  have split : prob p (fun v => Candidate F v h x l) ≤
      prob p (fun v => LivePin F v h x l step r K) + prob p event :=
    probUnion _ fun v t => (Classical.em (TinyOrbit F v h step r K x)).elim
      (fun u => .inr ⟨t,u⟩) (fun u => .inl ⟨t,u⟩)
  exact sub_le_iff_le_add.mpr (low.trans (split.trans (add_le_add le_rfl bad)))

end Ten.Inspection
end

#print axioms Ten.Inspection.givenPin
#print axioms Ten.Inspection.ceilingNN
#print axioms Ten.Inspection.Fresh.jointUpper
#print axioms Ten.Inspection.Candidate.nestedMoves
#print axioms Ten.Inspection.Fresh.liveLower
end

section
/-!
# Estimating the square of the number of surviving candidates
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
variable {Y₀ : Ω → ℝ} {U₀ L₀ : ℝ}
def liveSet (F : Ω → Bool → Perm X) (h : Perm X) (l : Script X)
    (d : ℕ → Bool) (r K : ℕ) (w : Ω) :=
  univ.filter fun x => LivePin F w h x l d r K

def otherEnds (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (l : Script X) (x : X) :=
  univ.filter fun y => linked F w h x y l

omit [Fintype Ω] in
theorem liveCard (hx : x ∈ liveSet F h l step r K w) :
    (liveSet F h l step r K w).card ≤ 2+(otherEnds F w h l x).card := by
  have sub : liveSet F h l step r K w ⊆ insert x (insert (travel F w l x) (otherEnds F w h l x)) := by
    intro y hy
    by_cases e : y = x
    · exact mem_insert.mpr (.inl e)
    apply mem_insert_of_mem
    by_cases t : y = travel F w l x
    · exact mem_insert.mpr (.inl t)
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1,(mem_filter.mp hy).2.1,e,t⟩
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  have e := card_insert_le (travel F w l x) (otherEnds F w h l x)
  omega

omit [Fintype Ω] in
theorem countPairs (F : Ω → Bool → Perm X) (h : Perm X) (l : Script X)
    (d : ℕ → Bool) (r K : ℕ) (w : Ω) :
    ((liveSet F h l d r K w).card:ℝ)^2 ≤
      2*(liveSet F h l d r K w).card + ∑ x, ((otherEnds F w h l x).card:ℝ) := by
  let S := liveSet F h l d r K w
  have e (x) (hx : x ∈ S) : (S.card:ℝ) ≤ 2 + ((otherEnds F w h l x).card:ℝ) := by
    exact_mod_cast liveCard hx
  have z := sum_le_sum e
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,
    mul_comm _ (2:ℝ),←sq] at z
  exact z.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => Nat.cast_nonneg _)))

theorem Fresh.otherMean (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : Aligned J false true l u) (pow : WithPowers h l) (ne : l ≠ [])
    (space : 5+4*l.length ≤ T) (w : Ω) :
    mean p (fun v => ∑ x, ((otherEnds F v h l x).card:ℝ)) ≤
       (Fintype.card X * pinCeiling h T l.length c)^2 := by
  rw [Markers.meanSum]
  have e (x : X) (_ : x ∈ univ) := Markers.meanCountLe p univ
    (fun y v => linked F v h x y l)
    (fun y _ => a.jointUpper hc fit pow ne space x y w)
  have bound := sum_le_sum e
  rw [sum_const,nsmul_eq_mul,card_univ] at bound
  exact bound.trans_eq (by ring)

end Ten.Inspection
end

/-!
## A one-sided second moment estimate with an explicit target
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X Y : Type*} [Fintype Ω] [Fintype Y] {p : Law Ω}
    {A B C : Ω → Prop} {S U : Finset Ω} {a b c : ℝ} {f : Ω → Y}
def halfLoss (L U : ℝ) := (2*U+2*U*(U-L))/(U/2)^2

theorem lowerFromPairs (p : Law Ω) {Y Z : Ω → ℝ} {L U : ℝ}
    (pU : 0 < U) (lower : L ≤ mean p Y) (upper : mean p Y ≤ U)
    (sq : ∀ w, (Y w)^2 ≤ 2*Y w + Z w) (pairBound : mean p Z ≤ U^2) :
    prob p (fun v => Y v < U/2) ≤ halfLoss L U := by
  have moment : mean p (fun w => (Y w)^2) ≤ 2*U + U^2 := by
    have a := meanLe p sq
    rw [meanAdd,Markers.meanScale] at a
    exact a.trans (add_le_add (by linarith) pairBound)
  have e : mean p (fun w => (U - Y w)^2) ≤ 2*U + 2*U*(U-L) := by
    have eq (w : Ω) : (U - Y w)^2 = (Y w)^2 + ((-(2*U))*Y w + U^2) := by ring
    simp_rw [eq]
    rw [meanAdd,meanAdd,Markers.meanScale,Markers.meanConst]
    nlinarith [mul_le_mul_of_nonneg_left lower pU.le]
  refine le_trans ?_ (upperTail p (fun _ => sq_nonneg _) e
    (show (0:ℝ) < (U/2)^2 by positivity))
  apply probMono
  intro v hv
  have z : U/2 < U - Y v := by linarith
  exact pow_lt_pow_left₀ z (by positivity) (by decide : 2 ≠ 0)

end Ten.Inspection
end

/-!
## Many candidates survive on large orbits with high probability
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
variable {Y₀ : Ω → ℝ} {U₀ L₀ : ℝ}
def pinTarget (h : Perm X) (T L : ℕ) (c : ℝ) := (Fintype.card X:ℝ)*pinCeiling h T L c
def survivorLoss (h : Perm X) (J T L r K : ℕ) (c : ℝ) :=
  halfLoss (Fintype.card X * liveFloor h J T L r K c) (pinTarget h T L c)

theorem Fresh.countLive (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (fit : Aligned J false true l u)
    (pow : WithPowers h l) (ne : l ≠ []) {b : Bool}
    (eq : ∀ w, travel F w l = choose (nested F h step w r) b)
    (space : 3+2*l.length+2*tourSize r K ≤ T) (pairRoom : 5+4*l.length ≤ T)
    (nn : 0 ≤ lowerFixed h c) (limit : missed J T l.length c ≤ 1)
    (enough : 0 < pinTarget h T l.length c) (w : Ω) :
    prob p (fun v => ((liveSet F h l step r K v).card:ℝ) < pinTarget h T l.length c / 2) ≤
      survivorLoss h J T l.length r K c := by
  have low := Markers.meanCountGe p univ (fun x v => LivePin F v h x l step r K)
    (fun x _ => a.liveLower hc h2 fit pow ne eq space nn limit x w)
  have high := Markers.meanCountLe p univ (fun x v => LivePin F v h x l step r K)
    (fun x _ => (probMono p (B:=fun v => Candidate F v h x l) (fun v (t : LivePin F v h x l step r K) => t.1)).trans
      (a.firstUpper hc fit (by omega) h x w))
  rw [card_univ] at low high
  exact lowerFromPairs p enough low high (countPairs F h l step r K)
    (a.otherMean hc fit pow ne pairRoom w)

end Ten.Inspection
end

#print axioms Ten.Inspection.liveCard
#print axioms Ten.Inspection.countPairs
#print axioms Ten.Inspection.Fresh.otherMean
#print axioms Ten.Inspection.lowerFromPairs
#print axioms Ten.Inspection.Fresh.countLive
end

section
/-!
# A surviving candidate is on a large orbit and is fixed by both generators at the next stage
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
variable {N k K : ℕ} {v0 : Book N k}
variable {f0 : ℝ} {T L : ℕ}
variable [Fintype Ω] [Fintype X] {p : Law Ω} {c : ℝ}
variable {a0 b0 : ℝ} {A B : Ω → Prop}
variable {Y₀ : Ω → ℝ} {U₀ L₀ : ℝ}
def newPins (a b u : Perm X) (K : ℕ) :=
  univ.filter fun x => Wide (four a b) x K ∧ a x = x ∧ b x ≠ x ∧ u x = x

def pinPath (h : Perm X) (d : ℕ → Bool) (r : ℕ) :=
  expand h d r (size h (d r))

def pinLengthAt (r : ℕ) := 2*2^r-1

omit [Fintype Ω] [Fintype X] in
theorem pinPathSize (h : Perm X) (d : ℕ → Bool) (r : ℕ) :
    (pinPath h d r).length = pinLengthAt r := by
  have e := expandSize h d r (size h (d r))
  unfold pinPath pinLengthAt
  omega

omit [Fintype Ω] [Fintype X] in
theorem pinPathTravel (F : Ω → Bool → Perm X) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (w : Ω) :
    travel F w (pinPath h d r) = choose (nested F h d w r) (d r) := by
  rw [pinPath,oneExpansion,nested,chooseConj]
  rfl

omit [Fintype Ω] in
theorem liveSubset (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (d : ℕ → Bool)
    (r K : ℕ) :
    liveSet F h (pinPath h d r) d r K w ⊆
    newPins (jump F true h w) (nested F h d w r) (nested F h d w (r+1)) K := by
  intro x hx
  obtain ⟨b,large⟩ := (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,not_not.mp large,b.start,b.nestedMoves (pinPathTravel F h d r w),?_⟩
  have e := b.finish
  rw [pinPathTravel] at e
  rw [nestedStep,Perm.mul_apply,Perm.mul_apply,e,Perm.inv_def,Equiv.symm_apply_apply]

theorem Fresh.pins (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (d : ℕ → Bool)
    (space : 3+2*pinLengthAt r+2*tourSize r K ≤ T)
    (price : 5+4*pinLengthAt r ≤ T)
    (nn : 0 ≤ lowerFixed h c) (limit : missed J T (pinLengthAt r) c ≤ 1)
    (enough : 0 < pinTarget h T (pinLengthAt r) c) (w : Ω) :
    prob p (fun v => ((newPins (jump F true h v) (nested F h d v r)
      (nested F h d v (r+1)) K).card:ℝ) < pinTarget h T (pinLengthAt r) c / 2) ≤
      survivorLoss h J T (pinLengthAt r) r K c := by
  rw [←pinPathSize h d r] at space price limit enough ⊢
  have fit := expandMatch h2 d r (h2.size (d r)).both
  have powers := expansionPowers (LoosePower.size h (d r)) d r
  have ne : pinPath h d r ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [pinPathSize,pinLengthAt]
    have q : 0 < 2^r := by positivity
    omega
  refine le_trans ?_ (a.countLive hc h2 fit powers ne (pinPathTravel F h d r)
    space price nn limit enough w)
  exact probMono p fun v bad => lt_of_le_of_lt
    (Nat.cast_le.mpr (card_le_card (liveSubset F v h d r K))) bad

end Ten.Inspection
end

/-!
## Expressing the guaranteed number of new pins in terms of the fixed letters of the template
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}

variable {S D W : ℕ} {f : ℝ}
def exposedCap (n T : ℕ) : ℝ := 1/((n:ℝ)-T-1)

theorem capLower (ht : T+1 < n) : 1/(n:ℝ) ≤ exposedCap n T := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem capPos (ht : T+1 < n) : 0 < exposedCap n T := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  exact one_div_pos.mpr (by linarith)

def guarantee (h : Perm (Fin n)) := ((stalls h).card:ℝ)^2/(2*(n:ℝ))

theorem atLeastGuarantee (ht : T+1 < n) (h : Perm (Fin n)) (L : ℕ) :
    guarantee h ≤ pinTarget h T L (exposedCap n T)/2 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have nc := capPos ht
  have le : (stalls h).card/(n:ℝ) ≤ upperFixed h (exposedCap n T) := by
    rw [upperFixed,←mul_one_div]
    exact mul_le_mul_of_nonneg_left (capLower ht) (by positivity)
  rw [pinTarget,Fintype.card_fin,pinCeiling]
  calc
    guarantee h = n * (((stalls h).card/(n:ℝ))*((stalls h).card/(n:ℝ))) / 2 := by
      unfold guarantee
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hn.le
      exact mul_le_mul (le.trans (le_add_of_nonneg_left (by positivity))) le (by positivity)
        (by unfold upperFixed;positivity)

def pinsLoss (h : Perm (Fin n)) (T J r K : ℕ) :=
  survivorLoss h J T (pinLengthAt r) r K (exposedCap n T)

theorem pinLoss (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (h2 : Single J (h*h)) (d : ℕ → Bool)
    (space : 3+2*pinLengthAt r+2*tourSize r K ≤ T)
    (price : 5+4*pinLengthAt r ≤ T)
    (nn : 0 ≤ lowerFixed h (exposedCap n T))
    (limit : missed J T (pinLengthAt r) (exposedCap n T) ≤ 1)
    (some : 0 < (stalls h).card) :
    prob (pair p q) (fun v => ((newPins (jump colours true h v) (nested colours h d v r)
      (nested colours h d v (r+1)) K).card:ℝ) < guarantee h) ≤ pinsLoss h T J r K := by
  have target := atLeastGuarantee ht h (pinLengthAt r)
  have gn : 0 < guarantee h := by
    have pos : 0 < n := by omega
    unfold guarantee;positivity
  have enough : 0 < pinTarget h T (pinLengthAt r) (exposedCap n T) := by linarith
  have r0 := (finePair a b ht hA).pins (capPos ht).le h2 d space price nn limit enough (1,1)
  exact (probMono _ (fun _ e => lt_of_lt_of_le e target)).trans r0

end Ten.Inspection
end

/-!
## The three requirements at one level are met by the same pair of relabellings
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}

variable {S D W : ℕ} {f : ℝ}
variable {η : ℝ}

structure GoodStage (N k K W t D : ℕ) (w : H × H) (h : Perm (Fin n)) (d : ℕ → Bool)
    (r : ℕ) (δ η : ℝ) : Prop where
  draw : GoodDraw N k K W t D w h d r δ
  few : ((minors w h d r K).card:ℝ) ≤ (n:ℝ)*η
  pins : guarantee h ≤ (newPins (jump colours true h w) (nested colours h d w r)
    (nested colours h d w (r+1)) K).card

def stageCost (h : Perm (Fin n)) (t T J D S N k r j c K : ℕ) (δ η : ℝ) :=
  drawCost n t T J D S N k r j c K δ +
    (tinyRate J S r K (exposedCap n S) / η + pinsLoss h S J r K)

theorem stageLoss (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (ne : h ≠ 1) (h2 : Single J (h*h))
    (d : ℕ → Bool) (r : ℕ)
    (space : 4*(expanded r k)*t ≤ T)
    (room : 4*(expanded r (depth n D))*(depth n D) ≤ T)
    (cap : 2*t*(T+1) ≤ n) (pos : 1 ≤ t) (len : t*digits n ≤ k)
    (small : S ≤ T) (windows : 4*(N*expanded r k) ≤ S)
    (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ W)
    (blocks : c*(K+1) ≤ k) (hp : 0 < δ) (he : 0 < η)
    (fit : 3+2*pinLengthAt r+2*tourSize r K ≤ S)
    (price : 5+4*pinLengthAt r ≤ S)
    (nn : 0 ≤ lowerFixed h (exposedCap n S))
    (limit : missed J S (pinLengthAt r) (exposedCap n S) ≤ 1)
    (some : 0 < (stalls h).card) :
    prob (pair p q) (fun w => ¬GoodStage N k K W t D w h d r δ η) ≤
      stageCost h t T J D S N k r j c K δ η := by
  have reg := drawLoss a b ht hA ne h2 d r space room cap pos len small windows
    size budget blocks hp
  have al := allowLess a small
  have bl := allowLess b small
  have ts : S+1 < n := by omega
  have cut := minorLoss (r:=r) (K:=K) al bl ts hA h2 (by omega) he d
  have pin := pinLoss al bl ts hA h2 d fit price nn limit some
  let fail (w : H × H) := (n:ℝ)*η < (minors w h d r K).card ∨
    ((newPins (jump colours true h w) (nested colours h d w r)
      (nested colours h d w (r+1)) K).card:ℝ) < guarantee h
  have z : prob (pair p q) fail ≤ tinyRate J S r K (exposedCap n S)/η + pinsLoss h S J r K :=
    (probUnion _ (fun _ e => e)).trans (add_le_add cut pin)
  refine (probUnion _ ?_).trans (add_le_add reg z)
  intro w bad
  by_cases ok : GoodDraw N k K W t D w h d r δ
  · right
    by_contra e
    exact bad ⟨ok,le_of_not_gt (fun a => e (.inl a)),le_of_not_gt (fun b => e (.inr b))⟩
  exact .inl ok

end Ten.Inspection
end

#print axioms Ten.Inspection.pinPathSize
#print axioms Ten.Inspection.pinPathTravel
#print axioms Ten.Inspection.liveSubset
#print axioms Ten.Inspection.Fresh.pins
#print axioms Ten.Inspection.capLower
#print axioms Ten.Inspection.capPos
#print axioms Ten.Inspection.atLeastGuarantee
#print axioms Ten.Inspection.pinLoss
#print axioms Ten.Inspection.stageLoss
end

section
/-!
# Conditioning two independent samples on a common image
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

def sends (φ : G →* L) (x y : Fin t ↪ Fin m) (g : G) : Prop := acted φ g x = y

omit [Fintype G] in
theorem sends_iff (g : G) :
    sends φ x y g ↔ ∀ i, (φ g).val (x i) = y i :=
  ⟨fun h i => congrArg (fun z : Fin t ↪ Fin m => z i) h,fun e => Function.Embedding.ext fun i => e i⟩

omit [Fintype G] in
theorem common (φ : G →* L) (x y : Fin t ↪ Fin m) (u v : G) :
    sends φ x y (u⁻¹*v) ↔ acted φ v x = acted φ u y := by
  rw [sends_iff]
  simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,Perm.mul_apply,Perm.inv_def,
    Equiv.symm_apply_eq]
  exact ⟨fun e => Function.Embedding.ext fun i => e i,fun h i => congrArg (fun z : Fin t ↪ Fin m => z i) h⟩

theorem quotientMean (p : Law G) (f : G → ℝ) :
    mean p.gram f = mean p (fun u => mean p (fun v => f (u⁻¹*v))) := by
  unfold mean
  rw [Law.gram,Law.mean_prod,Law.mean_rev]

def Spread (p : Law G) (φ : G →* L) (b : ℕ) :=
  ∀ t ≤ b, ∀ x y : Fin t ↪ Fin m,
    1/2 ≤ (m.descFactorial t:ℝ)*prob p (sends φ x y) ∧
    (m.descFactorial t:ℝ)*prob p (sends φ x y) ≤ 2

theorem ofPrecision (h : Precise (p.map φ) A b) (hm : 2 ≤ m) (hA : 1 ≤ A) :
    Spread p φ b := by
  have ge : 2 ≤ (m:ℝ)^A := by
    have e : (2:ℝ) ≤ m := by exact_mod_cast hm
    apply e.trans
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ m by linarith) hA
  intro t ht x y
  have z := h t ht x y
  rw [opChance] at z
  change (m:ℝ)^A * |(m.descFactorial t:ℝ)*prob p (sends φ x y) - 1| ≤ 1 at z
  have q := abs_le.mp (show |(m.descFactorial t:ℝ)*prob p (sends φ x y) - 1| ≤ 1/2 by
    linarith [(mul_le_mul_of_nonneg_right ge (abs_nonneg
      ((m.descFactorial t:ℝ)*prob p (sends φ x y)-1))).trans z])
  constructor <;> linarith

theorem Spread.quotient (a : Spread p φ b) : Spread p.gram φ b := by
  intro t ht x y
  rw [prob,quotientMean,← Markers.meanScale]
  simp_rw [common]
  exact ⟨meanLower _ fun u => (a t ht x (acted φ u y)).1,
    meanUpper _ fun u => (a t ht x (acted φ u y)).2⟩

theorem Spread.positive (a : Spread p φ b) (ht : t ≤ b) (x y : Fin t ↪ Fin m) :
    0 < prob p (sends φ x y) := by
  by_contra! e
  have z := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (m.descFactorial t)) e
  linarith [(a t ht x y).1]

end Ten.Transport
end

/-!
## Weighted mean square on the event that two tuple images agree
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

variable {I : Type*} [Fintype I]

theorem selectedBound (p : Law I) (f : I → ℝ) (nn : ∀ z, 0 ≤ f z)
    (e : I → I → Prop) (D : ℝ)
    (upper : ∀ u, D * prob p (e u) ≤ 2) :
    D * mean p (fun u => mean p (fun v => chance (e u v) * f u)) ≤ 2 * mean p f := by
  rw [← Markers.meanScale,← Markers.meanScale]
  apply meanLe
  intro u
  have h : mean p (fun v => chance (e u v) * f u) = prob p (e u) * f u := by
    simp only [prob,mean,← mul_assoc,← sum_mul]
  rw [h,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (upper u) (nn u)

theorem Spread.energy (a : Spread p φ b) (ht : t ≤ b) (ρ : Acting G E) (ξ : E)
    (x y : Fin t ↪ Fin m) :
    (m.descFactorial t:ℝ) * mean p.gram
      (fun g => chance (sends φ x y g) * (ρ.gauge ξ).dist g ^ 2) ≤ 8*ρ.rmsSq ξ p := by
  let D : ℝ := m.descFactorial t
  let f (g : G) := (ρ.gauge ξ).dist g ^ 2
  let e (u v : G) := sends φ x y (u⁻¹*v)
  have left (u : G) : D * prob p (e u) ≤ 2 := by
    simp only [e,common]
    exact (a t ht x (acted φ u y)).2
  have right (v : G) : D * prob p (fun u => e u v) ≤ 2 := by
    have eq (u : G) : e u v ↔ sends φ y (acted φ v x) u := (common _ _ _ _ _).trans eq_comm
    simp_rw [eq]
    exact (a t ht y (acted φ v x)).2
  have l := selectedBound p f (fun _ => sq_nonneg _) e D left
  have r := selectedBound p f (fun _ => sq_nonneg _) (fun v u => e u v) D right
  rw [meanSwap] at r
  have step (u v : G) :
      chance (e u v) * f (u⁻¹*v) ≤ 2*(chance (e u v)*f u + chance (e u v)*f v) := by
    have du := twoSteps ρ ξ u⁻¹ v
    rw [Law.Gauge.rev] at du
    apply (mul_le_mul_of_nonneg_left du (chancePos (e u v))).trans_eq
    unfold f
    ring
  rw [quotientMean]
  refine (mul_le_mul_of_nonneg_left (meanLe p (fun u => meanLe p (step u)))
    (Nat.cast_nonneg (α:=ℝ) (m.descFactorial t))).trans ?_
  simp only [Markers.meanScale,meanAdd]
  change D * _ ≤ 8*mean p f
  linarith only [l,r]

end Ten.Transport
end

#print axioms Ten.Transport.common
#print axioms Ten.Transport.ofPrecision
#print axioms Ten.Transport.Spread.quotient
#print axioms Ten.Transport.Spread.positive
#print axioms Ten.Transport.selectedBound
#print axioms Ten.Transport.Spread.energy
end

section
/-!
# The conditional quotient routes the given tuple at bounded RMS cost
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

theorem givenMean {I : Type*} [Fintype I] (p : Law I) (A : I → Prop)
    (h : 0 < prob p A) (f : I → ℝ) :
    mean (given p A h) f = mean p (fun i => chance (A i) * f i) / prob p A := by
  unfold mean
  rw [sum_div]
  simp only [given,div_mul_eq_mul_div,mul_assoc]

def Sure (p : Law G) (φ : G →* L) (x y : Fin t ↪ Fin m) :=
  ∀ g, p.w g ≠ 0 → sends φ x y g

def bridgeLaw (a : Spread p φ b) (ht : t ≤ b) (x y : Fin t ↪ Fin m) :=
  given p.gram (sends φ x y) (a.quotient.positive ht x y)

theorem bridgeSure (a : Spread p φ b) (ht : t ≤ b) (x y : Fin t ↪ Fin m) :
    Sure (bridgeLaw a ht x y) φ x y :=
  fun _ h => (givenIn _ _ _ h).2

theorem bridgeEnergy (a : Spread p φ b) (ht : t ≤ b) (ρ : Acting G E) (ξ : E)
    (x y : Fin t ↪ Fin m) : ρ.rmsSq ξ (bridgeLaw a ht x y) ≤ 16*ρ.rmsSq ξ p := by
  let d := (m.descFactorial t:ℝ)
  have pos := a.quotient.positive ht x y
  have low := (a.quotient t ht x y).1
  have hd : 0 < d := by
    by_contra! bad
    exact (not_le_of_gt (by norm_num : (0:ℝ)<1/2)) (low.trans
      (mul_nonpos_of_nonpos_of_nonneg bad pos.le))
  have nn : 0 ≤ ρ.rmsSq ξ p := sum_nonneg fun g _ => mul_nonneg (p.nn g) (sq_nonneg _)
  change mean (bridgeLaw a ht x y) (fun g => (ρ.gauge ξ).dist g ^ 2) ≤ _
  rw [bridgeLaw,givenMean,div_le_iff₀ pos,← mul_le_mul_iff_right₀ hd]
  refine (a.energy ht ρ ξ x y).trans ?_
  change 1/2 ≤ d * _ at low
  linarith only [mul_le_mul_of_nonneg_left low nn]

theorem pickShort (a : Sure p φ x y) (bound : ρ.rmsSq ξ p ≤ R^2) (nn : 0 ≤ R) :
    ∃ g, sends φ x y g ∧ (ρ.gauge ξ).dist g ≤ R := by
  obtain ⟨g,hg,e⟩ := takeBelow p (fun g => (ρ.gauge ξ).dist g ^ 2) bound
  exact ⟨g,a _ hg,by nlinarith⟩

theorem Spread.short (a : Spread p φ b) (ht : t ≤ b) (x y : Fin t ↪ Fin m)
    (bound : ρ.rmsSq ξ p ≤ R^2) (nn : 0 ≤ R) :
    ∃ g, sends φ x y g ∧ (ρ.gauge ξ).dist g ≤ 4*R :=
  pickShort (bridgeSure a ht x y) ((bridgeEnergy a ht ρ ξ x y).trans (by linarith)) (by positivity)

end Ten.Transport
end

/-!
## A bound on every extra image after conditioning on the tuple
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

def prepend (x : Fin t ↪ Fin m) (z : Fin m) (hz : z ∉ Set.range x) : Fin (t+1) ↪ Fin m where
  toFun := Fin.cons (α:=fun _ => Fin m) z x
  inj' := Fin.cons_injective_iff.mpr ⟨hz,x.injective⟩

omit [Fintype G] in
theorem afterOne {g : G} {z w : Fin m}
    (hz : z ∉ Set.range x) (hw : w ∉ Set.range y)
    (move : sends φ x y g) (entry : (φ g).val z = w) :
    sends φ (prepend x z hz) (prepend y w hw) g := by
  apply (sends_iff _).mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa [prepend] using entry
  | succ i => simpa [prepend] using (sends_iff _).mp move i

omit [Fintype G] in
theorem outside {g : G} {z : Fin m} (hz : z ∉ Set.range x) (move : sends φ x y g) :
    (φ g).val z ∉ Set.range y := by
  rintro ⟨i,hi⟩
  exact hz ⟨i,(φ g).val.injective (((sends_iff _).mp move i).trans hi)⟩

def Diffuse (p : Law G) (φ : G →* L) (x : Fin t ↪ Fin m) (C : ℝ) :=
  ∀ z, z ∉ Set.range x → ∀ w, prob p (fun g => (φ g).val z = w) ≤ C

theorem Spread.jointCap (a : Spread p φ b) (ht : t+1 ≤ b)
    {z : Fin m} (hz : z ∉ Set.range x) (w : Fin m) (y : Fin t ↪ Fin m) :
    (m.descFactorial (t+1):ℝ) * prob p
      (fun g => sends φ x y g ∧ (φ g).val z = w) ≤ 2 := by
  by_cases hw : w ∈ Set.range y
  · have no (g : G) : ¬ (sends φ x y g ∧ (φ g).val z = w) := by
      rintro ⟨e,eq⟩
      exact outside hz e (eq.symm ▸ hw)
    simp [no,prob,mean,chance]
  · exact (mul_le_mul_of_nonneg_left (probMono p (fun _ e => afterOne hz hw e.1 e.2))
      (Nat.cast_nonneg _)).trans (a _ ht _ _).2

theorem bridgeCap (a : Spread p φ b) (ht : t+1 ≤ b) (fit : t < m) (x y : Fin t ↪ Fin m) :
    Diffuse (bridgeLaw a (Nat.le_of_succ_le ht) x y) φ x (4/((m:ℝ)-t)) := by
  intro z hz w
  have pos : 0 < (m:ℝ)-t := sub_pos.mpr (by exact_mod_cast fit)
  have ge : 0 < (m.descFactorial t:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr fit.le)
  have lo := (a.quotient t (Nat.le_of_succ_le ht) x y).1
  have up := a.quotient.jointCap ht hz w y
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub fit.le] at up
  rw [bridgeLaw,joint,div_le_div_iff₀ (a.quotient.positive (Nat.le_of_succ_le ht) x y) pos,
    ← mul_le_mul_iff_right₀ ge]
  linarith only [lo,up]

end Ten.Transport
end

#print axioms Ten.Transport.givenMean
#print axioms Ten.Transport.bridgeSure
#print axioms Ten.Transport.bridgeEnergy
#print axioms Ten.Transport.pickShort
#print axioms Ten.Transport.Spread.short
#print axioms Ten.Transport.afterOne
#print axioms Ten.Transport.outside
#print axioms Ten.Transport.Spread.jointCap
#print axioms Ten.Transport.bridgeCap
end

section
/-!
# Correcting a quotient value without changing the prescribed tuple
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

variable [Group Q] [Fintype Q] {χ : G →* Q} {d : Q → G} {S : ℝ}

variable {I : Type*} [Fintype I]

omit [Group G] in
theorem mapProb (q : Law I) (u : I → G) (P : G → Prop) :
    prob (q.map u) P = prob q (fun i => P (u i)) := Law.mapMean _ _ _

omit [Group G] in
theorem fromMap {q : Law I} {u : I → G} {g : G} (nz : (q.map u).w g ≠ 0) :
    ∃ i, q.w i ≠ 0 ∧ u i = g := by
  by_contra! no
  apply nz
  apply sum_eq_zero
  intro i _
  split
  · rename_i e
    exact Classical.byContradiction (fun a => no i a e)
  exact rfl

omit [Fintype G] in
theorem sends.mul {z : Fin t ↪ Fin m} {g v : G}
    (a : sends φ y z g) (h : sends φ x y v) : sends φ x z (g*v) := by
  apply (sends_iff _).mpr
  intro i
  rw [map_mul,Subgroup.coe_mul,Perm.mul_apply,(sends_iff _).mp h i,(sends_iff _).mp a i]

omit [Fintype G] in
theorem sends.inv {g : G} (a : sends φ x y g) : sends φ y x g⁻¹ := by
  apply (sends_iff _).mpr
  intro i
  rw [map_inv,Subgroup.coe_inv,Perm.inv_def,Equiv.symm_apply_eq,(sends_iff _).mp a i]

def undo (χ : G →* Q) (d : Q → G) (g : G) : G := d ((χ g)⁻¹) * g

def TrivialOn (p : Law G) (χ : G →* Q) := ∀ g, p.w g ≠ 0 → χ g = 1

structure Corrects (φ : G →* L) (χ : G →* Q) (y : Fin t ↪ Fin m) (d : Q → G)
    (D : Law.Gauge G) (S : ℝ) : Prop where
  stays : ∀ u, sends φ y y (d u)
  right : ∀ u, χ (d u) = u
  short : ∀ u, D.dist (d u) ≤ S

omit [Fintype Q] in
theorem Corrects.atOutput {D : Law.Gauge G} (a : Corrects φ χ y d D S)
    (sent : Sure p φ x y) : Sure (p.map (undo χ d)) φ x y := by
  intro g hg
  obtain ⟨v,nv,rfl⟩ := fromMap hg
  exact (a.stays _).mul (sent _ nv)

omit [Fintype Q] in
theorem Corrects.atKernel {D : Law.Gauge G} (a : Corrects φ χ y d D S) (p : Law G) :
    TrivialOn (p.map (undo χ d)) χ := by
  intro g hg
  obtain ⟨v,_,rfl⟩ := fromMap hg
  rw [undo,map_mul,a.right,inv_mul_cancel]

omit [Fintype Q] in
theorem Corrects.rms (a : Corrects φ χ y d (ρ.gauge ξ) S) (p : Law G) :
    ρ.rmsSq ξ (p.map (undo χ d)) ≤ 2*(S^2+ρ.rmsSq ξ p) := by
  rw [Acting.rmsSq,Law.mapMean]
  let f (g : G) := (ρ.gauge ξ).dist g ^ 2
  have step (g : G) : f (undo χ d g) ≤ 2*(S^2+f g) := by
    refine (twoSteps ρ ξ (d _) g).trans ?_
    have h := pow_le_pow_left₀ (distNN ρ ξ _) (a.short ((χ g)⁻¹)) 2
    exact mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by norm_num)
  change mean p (fun g => f (undo χ d g)) ≤ _
  apply (meanLe p step).trans
  rw [Markers.meanScale,meanAdd,Markers.meanConst]
  exact le_rfl

theorem Diffuse.undo (cap : Diffuse p φ x C) (χ : G →* Q) (d : Q → G) :
    Diffuse (p.map (undo χ d)) φ x (Fintype.card Q*C) := by
  intro z hz w
  rw [mapProb,← card_univ]
  refine probCount p (B:=fun i g => (φ g).val z = (φ (d i)).val.symm w)
    univ ?_ (fun _ _ => cap z hz _)
  intro g h
  refine ⟨(χ g)⁻¹,mem_univ _,?_⟩
  rw [Ten.Transport.undo,map_mul,Subgroup.coe_mul,Perm.mul_apply] at h
  exact ((φ _).val.eq_symm_apply).mpr h

end Ten.Transport
end

/-!
## Retaining the extra-letter bound under a final independent permutation
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

variable [Group Q] [Fintype Q] {χ : G →* Q} {d : Q → G} {S : ℝ}

theorem inProd {g : G} (h : (p.prod q).w g ≠ 0) :
    ∃ u v, p.w u ≠ 0 ∧ q.w v ≠ 0 ∧ u*v = g := by
  by_contra! no
  apply h
  apply sum_eq_zero
  intro u _
  by_cases hu : p.w u = 0
  · rw [hu,zero_mul]
  have hv : q.w (u⁻¹*g) = 0 := by
    by_contra nz
    exact no u _ hu nz (mul_inv_cancel_left u g)
  rw [hv,mul_zero]

theorem Sure.gram (a : Sure p φ x y) : Sure p.gram φ x x := by
  intro g h
  obtain ⟨u,v,hu,hv,rfl⟩ := inProd h
  have e := a u⁻¹ hu
  have inv := e.inv
  rw [inv_inv] at inv
  exact inv.mul (a _ hv)

omit [Fintype Q] in
theorem TrivialOn.gram (a : TrivialOn p χ) : TrivialOn p.gram χ := by
  intro g h
  obtain ⟨u,v,hu,hv,rfl⟩ := inProd h
  have e := a u⁻¹ hu
  rw [map_inv,inv_eq_one] at e
  rw [map_mul,e,a v hv,one_mul]

theorem Diffuse.thenLeft (a : Diffuse p φ x C) (q : Law G) : Diffuse (q.prod p) φ x C := by
  intro z hz w
  rw [prob,mean,Law.mean_prod]
  apply meanUpper q
  intro u
  simp only [map_mul,Subgroup.coe_mul,Perm.mul_apply,← (φ u).val.eq_symm_apply]
  exact a z hz _

theorem Diffuse.gram (a : Diffuse p φ x C) : Diffuse p.gram φ x C := a.thenLeft p.rev

structure Route (φ : G →* L) (χ : G →* Q) (ρ : Acting G E) (ξ : E)
    (x y : Fin t ↪ Fin m) (p : Law G) (W C : ℝ) : Prop where
  correct : Sure p φ x y
  fixes : TrivialOn p χ
  cap : Diffuse p φ x C
  rms : ρ.rmsSq ξ p ≤ W

omit [Fintype Q] in
theorem Route.positive {W : ℝ} (a : Route φ χ ρ ξ x y p W C) :
    Route φ χ ρ ξ x x p.gram (4*W) C ∧
    p.gram.rev = p.gram ∧ Charge.Nonneg (ρ.walk p.gram) :=
  ⟨⟨a.correct.gram,a.fixes.gram,a.cap.gram,
    (rmsGram ρ ξ p).trans (mul_le_mul_of_nonneg_left a.rms (by norm_num))⟩,
    p.gramSym,ρ.gramPositive p⟩

theorem corrected (a : Spread p φ b) (ht : t+1 ≤ b) (fit : t < m)
    (x : Fin t ↪ Fin m) (c : Corrects φ χ y d (ρ.gauge ξ) S) :
    ∃ q, Route φ χ ρ ξ x y q (2*(S^2+16*ρ.rmsSq ξ p)) (Fintype.card Q*(4/((m:ℝ)-t))) := by
  let v := bridgeLaw a (Nat.le_of_succ_le ht) x y
  exact ⟨v.map (undo χ d),c.atOutput (bridgeSure a _ x y),c.atKernel v,
    (bridgeCap a ht fit x y).undo χ d,(c.rms v).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (bridgeEnergy a _ ρ ξ x y)) (by norm_num))⟩

end Ten.Transport
end

#print axioms Ten.Transport.mapProb
#print axioms Ten.Transport.fromMap
#print axioms Ten.Transport.sends.mul
#print axioms Ten.Transport.sends.inv
#print axioms Ten.Transport.Corrects.atOutput
#print axioms Ten.Transport.Corrects.atKernel
#print axioms Ten.Transport.Corrects.rms
#print axioms Ten.Transport.Diffuse.undo
#print axioms Ten.Transport.inProd
#print axioms Ten.Transport.Sure.gram
#print axioms Ten.Transport.TrivialOn.gram
#print axioms Ten.Transport.Diffuse.thenLeft
#print axioms Ten.Transport.Route.positive
#print axioms Ten.Transport.corrected
end

section
/-!
# Simultaneous transport and the existence of spare tuples
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

variable [Group Q] [Fintype Q] {χ : G →* Q} {d : Q → G} {S : ℝ}

variable {s n : ℕ} {x' y' : Fin s ↪ Fin m}

def Apart (x : Fin t ↪ Fin m) (y : Fin s ↪ Fin m) := ∀ i j, x i ≠ y j

theorem Apart.flip (e : Apart x x') : Apart x' x := fun i j => (e j i).symm

def join (x : Fin t ↪ Fin m) (x' : Fin s ↪ Fin m) (e : Apart x x') : Fin (t+s) ↪ Fin m :=
  ⟨Fin.append x x',Fin.append_injective_iff.mpr ⟨x.injective,x'.injective,e⟩⟩

omit [Fintype G] in
theorem splitSend {g : G} {e : Apart x x'} {h : Apart y y'}
    (a : sends φ (join x x' e) (join y y' h) g) :
    sends φ x y g ∧ sends φ x' y' g := by
  have c := (sends_iff _).mp a
  constructor
  · apply (sends_iff _).mpr
    intro i
    simpa only [join,Function.Embedding.coeFn_mk,Fin.append_left] using c (Fin.castAdd s i)
  · apply (sends_iff _).mpr
    intro i
    simpa only [join,Function.Embedding.coeFn_mk,Fin.append_right] using c (Fin.natAdd t i)

theorem spare (x y : Fin t ↪ Fin m) (room : 3*t ≤ m) :
    ∃ z : Fin t ↪ Fin m, Apart x z ∧ Apart z y := by
  let V := (univ.map x ∪ univ.map y)ᶜ
  have le : Fintype.card (Fin t) ≤ Fintype.card V := by
    have a := card_union_le (univ.map x) (univ.map y)
    simp only [card_map,card_univ,Fintype.card_fin] at a
    unfold V
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨u.trans (Function.Embedding.subtype _),?_,?_⟩
  · intro i j h
    exact mem_compl.mp (u j).property (mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,h⟩))
  · intro i j h
    exact mem_compl.mp (u i).property (mem_union_right _ (mem_map.mpr ⟨j,mem_univ _,h.symm⟩))

theorem buffers (room : n*t ≤ m) :
    ∃ z : Fin n → (Fin t ↪ Fin m), ∀ i j, i ≠ j → Apart (z i) (z j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin n × Fin t) (β:=Fin m)
    (by simpa [Fintype.card_prod] using room)
  let z (i : Fin n) : Fin t ↪ Fin m :=
    ⟨fun j => e (i,j),fun _ _ h => congrArg Prod.snd (e.injective h)⟩
  exact ⟨z,fun _ _ ne _ _ h => ne (congrArg Prod.fst (e.injective h))⟩

abbrev tupleAction (φ : G →* L) (t : ℕ) : MulAction G (Fin t ↪ Fin m) where
  smul := acted φ
  one_smul x := by
    change acted φ 1 x = x
    rw [acted,map_one]
    rfl
  mul_smul u v x := by
    change acted φ (u*v) x = acted φ u (acted φ v x)
    rw [acted,map_mul]
    rfl

def budget (D : Law.Gauge G) : KernelRoute.Budget G := ⟨D.dist,D.rev,D.triangle⟩

end Ten.Transport
end

/-!
## Realize a given quotient value fixing the target tuple
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

variable [Group Q] [Fintype Q] {χ : G →* Q} {d : Q → G} {S : ℝ}

variable {s n : ℕ} {x' y' : Fin s ↪ Fin m}

theorem Spread.fix (a : Spread p φ b) (ht : t+t ≤ b) (bound : ρ.rmsSq ξ p ≤ R^2)
    (nn : 0 ≤ R) (χ : G →* Q) (room : (Fintype.card Q+1)*t ≤ m) (three : 3*t ≤ m)
    (y : Fin t ↪ Fin m) (u : G) :
    ∃ g, sends φ y y g ∧ χ g = χ u ∧ (ρ.gauge ξ).dist g ≤ (ρ.gauge ξ).dist u + 32*R := by
  let _ := tupleAction φ t
  obtain ⟨z,dis⟩ := buffers room
  let D := budget (ρ.gauge ξ)
  have many : Fintype.card Q < Fintype.card (Fin (Fintype.card Q+1)) := by simp
  have cover (i) : ∃ g, g • y = z i ∧ D.cost g ≤ 4*R :=
    a.short (by omega) y (z i) bound nn
  have lift (x v : Fin t ↪ Fin m) (e : Apart x v) : KernelRoute.bridge D z (4*R) x v := by
    intro i j ne
    obtain ⟨g,h,hg⟩ := a.short ht (join _ _ (dis i j ne)) (join _ _ e) bound nn
    obtain ⟨p1,p2⟩ := splitSend h
    exact ⟨g,p1,p2,hg⟩
  obtain ⟨w,l,r⟩ := spare (u • y) y three
  obtain ⟨g,eq,val,sz⟩ := KernelRoute.fix_output D χ z y (4*R) many cover y w u
    (lift _ _ l) (lift _ _ r)
  refine ⟨g,eq,val,?_⟩
  change (ρ.gauge ξ).dist g ≤ (ρ.gauge ξ).dist u + 8*(4*R) at sz
  linarith

omit [Fintype Q] in
theorem leastRepresentatives (χ : G →* Q) (D : Law.Gauge G) :
    ∃ r : Q → G, ∀ g, χ (r (χ g)) = χ g ∧ D.dist (r (χ g)) ≤ D.dist g := by
  have go (i : Q) : ∃ v : G, ∀ g, χ g = i → χ v = i ∧ D.dist v ≤ D.dist g := by
    let s := univ.filter (fun g => χ g = i)
    by_cases e : s.Nonempty
    · obtain ⟨v,hv,mn⟩ := exists_min_image s D.dist e
      exact ⟨v,fun g h => ⟨(mem_filter.mp hv).2,mn _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩
    exact ⟨1,fun g h => (e ⟨g,mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim⟩
  choose r hr using go
  exact ⟨r,fun g => hr (χ g) g rfl⟩

structure Affordable (φ : G →* L) (χ : G →* Q) (D : Law.Gauge G)
    (y : Fin t ↪ Fin m) (d : Q → G) (S : ℝ) : Prop where
  stays : ∀ i, sends φ y y (d i)
  right : ∀ g, χ (d (χ g)) = χ g
  price : ∀ g, D.dist (d (χ g)) ≤ D.dist g + S

theorem Spread.reps (a : Spread p φ b) (ht : t+t ≤ b) (bound : ρ.rmsSq ξ p ≤ R^2)
    (nn : 0 ≤ R) (χ : G →* Q) (room : (Fintype.card Q+1)*t ≤ m) (three : 3*t ≤ m)
    (y : Fin t ↪ Fin m) : ∃ d, Affordable φ χ (ρ.gauge ξ) y d (32*R) := by
  obtain ⟨u,hu⟩ := leastRepresentatives χ (ρ.gauge ξ)
  choose d hd hχ cost using fun i => a.fix ht bound nn χ room three y (u i)
  exact ⟨d,hd,fun g => (hχ (χ g)).trans (hu g).1,fun g =>
    (cost _).trans (add_le_add (hu g).2 le_rfl)⟩

end Ten.Transport
end

#print axioms Ten.Transport.splitSend
#print axioms Ten.Transport.spare
#print axioms Ten.Transport.buffers
#print axioms Ten.Transport.Spread.fix
#print axioms Ten.Transport.leastRepresentatives
#print axioms Ten.Transport.Spread.reps
end

section
/-!
# A tuple route that is trivial on an arbitrary bounded quotient
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Shrink
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {G E Q : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m t b A : ℕ} {L : Subgroup (Perm (Fin m))} {φ : G →* L}
    {ρ : Acting G E} {ξ : E} {p q : Law G} {x y : Fin t ↪ Fin m}
    {R C : ℝ}

variable [Group Q] [Fintype Q] {χ : G →* Q} {d : Q → G} {S : ℝ}

variable {s n : ℕ} {x' y' : Fin s ↪ Fin m}

omit [Fintype Q] in
theorem Affordable.sure {D : Law.Gauge G} (a : Affordable φ χ D y d S)
    (sent : Sure p φ x y) : Sure (p.map (undo χ d)) φ x y := by
  intro g hg
  obtain ⟨v,nv,rfl⟩ := fromMap hg
  exact (a.stays _).mul (sent _ nv)

omit [Fintype Q] in
theorem Affordable.trivial {D : Law.Gauge G} (a : Affordable φ χ D y d S) (p : Law G) :
    TrivialOn (p.map (undo χ d)) χ := by
  intro g hg
  obtain ⟨v,_,rfl⟩ := fromMap hg
  rw [undo,map_mul,← map_inv,a.right,map_inv,inv_mul_cancel]

omit [Fintype Q] in
theorem Affordable.rms (a : Affordable φ χ (ρ.gauge ξ) y d S) (p : Law G) :
    ρ.rmsSq ξ (p.map (undo χ d)) ≤ 8*ρ.rmsSq ξ p+2*S^2 := by
  rw [Acting.rmsSq,Law.mapMean]
  let f (g : G) := (ρ.gauge ξ).dist g ^ 2
  have step (g : G) : f (undo χ d g) ≤ 8*f g+2*S^2 := by
    have e := (ρ.gauge ξ).triangle (d ((χ g)⁻¹)) g
    have h := a.price g⁻¹
    rw [map_inv,Law.Gauge.rev] at h
    have le : (ρ.gauge ξ).dist (undo χ d g) ≤ 2*(ρ.gauge ξ).dist g + S := by
      unfold undo;linarith
    apply (pow_le_pow_left₀ (distNN _ _ _) le 2).trans
    unfold f
    nlinarith only [sq_nonneg (2*(ρ.gauge ξ).dist g-S)]
  change mean p (fun g => f (undo χ d g)) ≤ _
  apply (meanLe p step).trans
  rw [meanAdd,Markers.meanScale,Markers.meanConst]
  exact le_rfl

theorem Spread.route (a : Spread p φ b) (ht : t+t ≤ b) (add : t+1 ≤ b)
    (bound : ρ.rmsSq ξ p ≤ R^2) (nn : 0 ≤ R)
    (χ : G →* Q) (room : (Fintype.card Q+1)*t ≤ m) (three : 3*t ≤ m) (pos : 0 < m)
    (x y : Fin t ↪ Fin m) :
    ∃ q, Route φ χ ρ ξ x y q ((48*R)^2) (Fintype.card Q*(4/((m:ℝ)-t))) := by
  obtain ⟨d,hd⟩ := a.reps ht bound nn χ room three y
  let v := bridgeLaw a (Nat.le_of_succ_le add) x y
  refine ⟨v.map (undo χ d),hd.sure (bridgeSure a _ x y),hd.trivial v,
    (bridgeCap a add (by omega) x y).undo χ d,(hd.rms v).trans ?_⟩
  have h : ρ.rmsSq ξ v ≤ 16*ρ.rmsSq ξ p := bridgeEnergy a _ ρ ξ x y
  nlinarith only [h,bound,sq_nonneg R]

end Ten.Transport
end

#print axioms Ten.Transport.Affordable.sure
#print axioms Ten.Transport.Affordable.trivial
#print axioms Ten.Transport.Affordable.rms
#print axioms Ten.Transport.Spread.route
end

section
/-!
# Restricting the permutation action to any finite invariant set
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}
    {V W : Finset X} {a b : Perm X} {x : X} {K n m : ℕ}

def Invariant (H : Subgroup (Perm X)) (V : Finset X) :=
  ∀ g : H, ∀ x, g.val x ∈ V ↔ x ∈ V

omit [Fintype X] [DecidableEq X] in
theorem invariantOfStable (s : ∀ g : H, ∀ x ∈ V, g.val x ∈ V) : Invariant H V := by
  intro g x
  exact ⟨fun e => by simpa using s g⁻¹ (g.val x) e,s _ _⟩

theorem patchInvariant (H : Subgroup (Perm X)) (x : X) : Invariant H (patch H x) :=
  invariantOfStable fun g => patchStable g.property x

theorem sameOrbit (g : H) (x : X) : patch H (g.val x) = patch H x := by
  ext y
  rw [memPatch,memPatch]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u*g.val,H.mul_mem hu g.prop,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨u*g.val⁻¹,H.mul_mem hu (H.inv_mem g.prop),?_⟩
    exact congrArg u (g.val.symm_apply_apply x)

theorem invariantMinor (a b : Perm X) (K : ℕ) :
    Invariant (generatedPair a b) (minorSet a b K) := by
  intro g x
  rw [memMinor,memMinor,wideOn,wideOn,sameOrbit]

def major (a b : Perm X) (K : ℕ) := (minorSet a b K)ᶜ

theorem invariantMajor (a b : Perm X) (K : ℕ) :
    Invariant (generatedPair a b) (major a b K) := by
  intro g x
  rw [major,mem_compl,mem_compl,invariantMinor a b K g x]

theorem memMajor : x ∈ major a b K ↔ K < (patch (generatedPair a b) x).card := by
  rw [major,mem_compl,memMinor,not_not,wideOn]

def number (V : Finset X) : Fin V.card ↪ X :=
  (equivFin V).symm.toEmbedding.trans (Function.Embedding.subtype _)

omit [Fintype X] [DecidableEq X] in
theorem numbered (V : Finset X) (i : Fin V.card) : number V i ∈ V :=
  ((equivFin V).symm i).property

omit [Fintype X] [DecidableEq X] in
theorem numberCovers (h : x ∈ V) : ∃ i, number V i = x := by
  refine ⟨equivFin V ⟨x,h⟩,?_⟩
  exact congrArg Subtype.val ((equivFin V).symm_apply_apply ⟨x,h⟩)

def actOn (s : Invariant H V) : H →* Perm (Fin V.card) where
  toFun g := ((equivFin V).symm.trans (g.val.subtypePerm (p:=fun x => x ∈ V)
    (s g))).trans (equivFin V)
  map_one' := by
    apply Perm.ext
    intro i
    simp
  map_mul' g u := by
    apply Perm.ext
    intro i
    simp

omit [Fintype X] [DecidableEq X] in
theorem numberAct (s : Invariant H V) (g : H) (i) :
    g.val (number V i) = number V ((actOn s g) i) := by
  simp [number,actOn]

def fullAction (s : Invariant H V) : H →* (⊤ : Subgroup (Perm (Fin V.card))) :=
  (actOn s).codRestrict _ fun _ => Subgroup.mem_top _

theorem realizes {G : Subgroup (Perm (Fin n))} {U : Finset (Fin n)} (s : Invariant G U) :
    Restricts (fullAction s) (number U) := numberAct s

end Ten.Transport
end

/-!
## All permutation images of bounded degree of a two-generator group
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection
open scoped Classical
noncomputable section
namespace Ten.Transport

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}
    {V W : Finset X} {a b : Perm X} {x : X} {K n m : ℕ}

def first (a b : Perm X) : generatedPair a b :=
  ⟨a,Subgroup.subset_closure (by simp)⟩

def second (a b : Perm X) : generatedPair a b :=
  ⟨b,Subgroup.subset_closure (by simp)⟩

omit [Fintype X] [DecidableEq X] in
theorem samePair {Q : Type*} [Group Q] {φ ψ : generatedPair a b →* Q}
    (one : φ (first a b) = ψ (first a b))
    (two : φ (second a b) = ψ (second a b)) : φ = ψ := by
  apply MonoidHom.ext
  rintro ⟨u,hu⟩
  unfold generatedPair at hu
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl|rfl
    · exact one
    · exact two
  | one => exact (map_one φ).trans (map_one ψ).symm
  | mul u v hu hv iu iv =>
    change φ (⟨u,hu⟩*⟨v,hv⟩) = ψ (⟨u,hu⟩*⟨v,hv⟩)
    rw [map_mul,map_mul,iu,iv]
  | inv u hu iu =>
    change φ (⟨u,hu⟩⁻¹) = ψ (⟨u,hu⟩⁻¹)
    rw [map_inv,map_inv,iu]

abbrev Store (K : ℕ) :=
  (s : Fin (K+1)) → Perm (Fin s.val) × Perm (Fin s.val) → Perm (Fin s.val)

def capacity (K : ℕ) := Fintype.card (Store K)

def instanceAt (a b : Perm X) (m : ℕ) (z : Perm (Fin m) × Perm (Fin m)) :
    generatedPair a b →* Perm (Fin m) :=
  if h : ∃ φ : generatedPair a b →* Perm (Fin m),
      (φ (first a b),φ (second a b)) = z then Classical.choose h else 1

omit [Fintype X] [DecidableEq X] in
theorem instanceEq (φ : generatedPair a b →* Perm (Fin m)) :
    instanceAt a b m (φ (first a b),φ (second a b)) = φ := by
  have h : ∃ ψ : generatedPair a b →* Perm (Fin m),
      (ψ (first a b),ψ (second a b)) = (φ (first a b),φ (second a b)) := ⟨φ,rfl⟩
  rw [instanceAt,dite_eq_left h]
  exact samePair (congrArg Prod.fst h.choose_spec) (congrArg Prod.snd h.choose_spec)

def boundedAction (a b : Perm X) (K : ℕ) : generatedPair a b →* Store K :=
  MonoidHom.pi fun s => MonoidHom.pi (instanceAt a b s.val)

omit [Fintype X] [DecidableEq X] in
theorem recovered {g : generatedPair a b} (e : boundedAction a b K g = 1)
    (φ : generatedPair a b →* Perm (Fin m)) (le : m ≤ K) : φ g = 1 := by
  let z := (φ (first a b),φ (second a b))
  have q : instanceAt a b m z g = 1 :=
    congrFun (congrFun e ⟨m,Nat.lt_succ_of_le le⟩) z
  unfold z at q
  rwa [instanceEq] at q

theorem fixesMinor {g : generatedPair a b} (e : boundedAction a b K g = 1)
    (hx : x ∈ minorSet a b K) : g.val x = x := by
  let H := generatedPair a b
  have le : (patch H x).card ≤ K := by
    rw [memMinor,wideOn] at hx
    exact le_of_not_gt hx
  have s := patchInvariant H x
  obtain ⟨i,hi⟩ := numberCovers (patchSelf H x)
  have q := numberAct s g i
  rw [recovered e (actOn s) le,Perm.one_apply,hi] at q
  exact q

end Ten.Transport
end

#print axioms Ten.Transport.patchInvariant
#print axioms Ten.Transport.sameOrbit
#print axioms Ten.Transport.invariantMinor
#print axioms Ten.Transport.invariantMajor
#print axioms Ten.Transport.memMajor
#print axioms Ten.Transport.numberCovers
#print axioms Ten.Transport.numberAct
#print axioms Ten.Transport.realizes
#print axioms Ten.Transport.samePair
#print axioms Ten.Transport.instanceEq
#print axioms Ten.Transport.recovered
#print axioms Ten.Transport.fixesMinor
end

section
/-!
# Numbered letters and a tuple on a finite set of slots
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

structure Slots (U : Finset (Fin n)) (S : Finset I) (x : I → Fin n) : Prop where
  inside : ∀ i ∈ S, x i ∈ U
  inj : Set.InjOn x S

theorem Slots.weaken (u : Slots U S x) (e : T ⊆ S) : Slots U T x :=
  ⟨fun i h => u.inside i (e h),fun _ h _ f => u.inj (e h) (e f)⟩

theorem Slots.enlarge (u : Slots U S x) (e : U ⊆ V) : Slots V S x :=
  ⟨fun i h => e (u.inside i h),u.inj⟩

def Slots.ordered (u : Slots U S x) : Fin S.card ↪ Fin U.card where
  toFun j := equivFin U ⟨x (number S j),u.inside _ (numbered S _)⟩
  inj' := by
    intro j k e
    exact (number S).injective (u.inj (numbered S j) (numbered S k)
      (congrArg Subtype.val ((equivFin U).injective e)))

theorem Slots.read (u : Slots U S x) (j) : number U (u.ordered j) = x (number S j) :=
  congrArg Subtype.val ((equivFin U).symm_apply_apply _)

def Exact (p : Law H) (S : Finset I) (x y : I → Fin n) :=
  ∀ g, p.w g ≠ 0 → ∀ i ∈ S, g.val (x i) = y i

def Supported (p : Law H) (U : Finset (Fin n)) :=
  ∀ g, p.w g ≠ 0 → ∀ v, v ∉ U → g.val v = v

def Free (U : Finset (Fin n)) (S : Finset I) (x : I → Fin n) (v : Fin n) :=
  v ∈ U ∧ ∀ i ∈ S, v ≠ x i

def Cap (p : Law H) (U : Finset (Fin n)) (S : Finset I) (x : I → Fin n)
    (C d D : ℝ) :=
  ∀ v, Free U S x v → ∀ Z : Finset (Fin n),
    prob p (fun g => g.val v ∈ Z) ≤ C*Z.card + d*chance (v ∈ Z) + D

theorem Slots.free (u : Slots U S x) {j} (hv : Free U S x (number U j)) :
    j ∉ Set.range u.ordered := by
  rintro ⟨k,rfl⟩
  exact hv.2 _ (numbered S k) (u.read k)

theorem Supported.stable (a : Supported p U) (nz : p.w g ≠ 0) {v : Fin n} :
    g.val v ∈ U ↔ v ∈ U := by
  constructor
  · intro h
    by_contra hv
    exact hv (by rwa [a _ nz v hv] at h)
  · intro h
    by_contra hv
    have e := g.val.injective (a _ nz _ hv)
    exact hv (e.symm ▸ h)

def pullAction {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ρ : Acting G₂ E) (u : G₁ →* G₂) : Acting G₁ E where
  act g := ρ.act (u g)
  unit := by rw [map_one,ρ.unit]
  prod g h := by rw [map_mul,ρ.prod]
  norm g := ρ.norm (u g)

theorem mapRms {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Fintype G₁] [Fintype G₂]
    (ρ : Acting G₂ E) (ξ : E) (u : G₁ →* G₂) (p : Law G₁) :
    ρ.rmsSq ξ (p.map u) = (pullAction ρ u).rmsSq ξ p := Law.mapMean _ _ _

end Ten.Passage
end

/-!
## Transferring tuple and extra-letter estimates to the ambient group
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {v : Law G} {joinG : G ≤ H} {s : Invariant G U}

theorem exactFrom (le : G ≤ H) {a : Slots U S x} {b : Slots U S y}
    (sure : Sure v (fullAction s) a.ordered b.ordered) :
    Exact (v.map (Subgroup.inclusion le)) S x y := by
  intro g nz i hi
  obtain ⟨g,nv,rfl⟩ := fromMap nz
  obtain ⟨j,rfl⟩ := numberCovers hi
  change g.val (x _) = y _
  rw [← a.read,realizes s g,(sends_iff _).mp (sure g nv) j,b.read]

theorem oneAtom {a : Slots U S x} (cap : Diffuse v (fullAction s) a.ordered C)
    (nn : 0 ≤ C) {z : Fin n} (hz : Free U S x z) (w : Fin n) :
    prob v (fun g => g.val z = w) ≤ C := by
  by_cases hw : w ∈ U
  · obtain ⟨j,rfl⟩ := numberCovers hz.1
    obtain ⟨k,rfl⟩ := numberCovers hw
    refine (probMono v ?_).trans (cap j (a.free hz) k)
    intro g h
    rw [realizes s g] at h
    exact (number U).injective h
  have no (g : G) : g.val z ≠ w := fun e => hw (e ▸ (s g z).mpr hz.1)
  simpa [prob,mean,chance,no] using nn

theorem capFrom (le : G ≤ H) {a : Slots U S x}
    (cap : Diffuse v (fullAction s) a.ordered C) (nn : 0 ≤ C) :
    Cap (v.map (Subgroup.inclusion le)) U S x C 0 0 := by
  intro z hz Z
  rw [zero_mul,add_zero,add_zero,mul_comm,mapProb]
  exact probCount v (B:=fun w g => g.val z = w) Z
    (fun g h => ⟨g.val z,h,rfl⟩) (fun w _ => oneAtom cap nn hz w)

theorem supportFrom {a b : Perm (Fin n)} (le : generatedPair a b ≤ H)
    {v : Law (generatedPair a b)} (fix : TrivialOn v (boundedAction a b K)) :
    Supported (v.map (Subgroup.inclusion le)) (major a b K) := by
  intro g nz z hz
  obtain ⟨g,nv,rfl⟩ := fromMap nz
  exact fixesMinor (fix g nv) (by simpa only [major,mem_compl,not_not] using hz)

end Ten.Passage
end

#print axioms Ten.Passage.Slots.weaken
#print axioms Ten.Passage.Slots.enlarge
#print axioms Ten.Passage.Slots.read
#print axioms Ten.Passage.Slots.free
#print axioms Ten.Passage.Supported.stable
#print axioms Ten.Passage.mapRms
#print axioms Ten.Passage.exactFrom
#print axioms Ten.Passage.oneAtom
#print axioms Ten.Passage.capFrom
#print axioms Ten.Passage.supportFrom
end

section
/-!
# Exact routes from an accurate law on the large orbits
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

def Positive (ρ : Acting H E) (p : Law H) :=
  p.rev = p ∧ Charge.Nonneg (ρ.walk p)

structure Straight (ρ : Acting H E) (ξ : E) (U : Finset (Fin n))
    (S : Finset I) (x y : I → Fin n) (p : Law H) (R C : ℝ) : Prop where
  moves : Exact p S x y
  support : Supported p U
  entry : Cap p U S x C 0 0
  radius : ρ.rmsSq ξ p ≤ R^2

def Leaf (I : Type*) (ρ : Acting H E) (ξ : E) (U : Finset (Fin n)) (r : ℕ) (R C : ℝ) :=
  ∀ (S : Finset I) (x y : I → Fin n), S.card ≤ r → Slots U S x → Slots U S y →
    ∃ p, Straight ρ ξ U S x y p R C ∧ (x = y → Positive ρ p)

theorem Cap.raise (h : Cap p U S x C 0 0) (le : C ≤ W) : Cap p U S x W 0 0 := by
  intro v hv Z
  exact (h v hv Z).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right le
    (Nat.cast_nonneg _)) le_rfl) le_rfl)

theorem fromRoute {a b : Perm (Fin n)} (le : generatedPair a b ≤ H)
    {v : Law (generatedPair a b)}
    {X : Slots (major a b K) S x} {Y : Slots (major a b K) S y}
    (route : Route (fullAction (invariantMajor a b K)) (boundedAction a b K)
      (pullAction ρ (Subgroup.inclusion le)) ξ X.ordered Y.ordered v W C)
    (pos : 0 ≤ C) (price : W ≤ R^2) (cap : C ≤ D) :
    Straight ρ ξ (major a b K) S x y (v.map (Subgroup.inclusion le)) R D :=
  ⟨exactFrom le route.correct,supportFrom le route.fixes,
    (capFrom le route.cap pos).raise cap,by rw [mapRms]; exact route.rms.trans price⟩

def leafCap (K n : ℕ) := 8*(capacity K:ℝ)/n

theorem entryBound (many : 99*n ≤ 100*m) (three : 3*t ≤ m) (pos : 0 < n) (K : ℕ) :
    0 ≤ (capacity K:ℝ)*(4/((m:ℝ)-t)) ∧
    (capacity K:ℝ)*(4/((m:ℝ)-t)) ≤ leafCap K n := by
  have hn : (0:ℝ) < n := by exact_mod_cast pos
  have fit : (n:ℝ) ≤ 2*((m:ℝ)-t) := by
    have lm : (n:ℝ)+2*t ≤ 2*m := by exact_mod_cast (show n+2*t ≤ 2*m by omega)
    linarith
  have hp : 0 < (m:ℝ)-t := by linarith
  refine ⟨by positivity,?_⟩
  unfold leafCap
  rw [← mul_div_assoc,div_le_div_iff₀ hp hn]
  linarith only [mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg (α:=ℝ) (capacity K))]

theorem leafOfSpread (I : Type*) {a b : Perm (Fin n)} (le : generatedPair a b ≤ H)
    {v : Law (generatedPair a b)}
    (spread : Spread v (fullAction (invariantMajor a b K)) (2*r+1))
    (cost : (pullAction ρ (Subgroup.inclusion le)).rmsSq ξ v ≤ R^2) (nn : 0 ≤ R)
    (many : 99*n ≤ 100*(major a b K).card)
    (room : (capacity K+1)*r ≤ (major a b K).card)
    (three : 3*r ≤ (major a b K).card) (pos : 0 < n) :
    Leaf I ρ ξ (major a b K) r (96*R) (leafCap K n) := by
  intro S x y len X Y
  have e := Nat.mul_le_mul_left (capacity K+1) len
  have rc : 3*S.card ≤ (major a b K).card := by omega
  obtain ⟨nnc,cap⟩ := entryBound many rc pos K
  obtain ⟨q,route⟩ := spread.route (t:=S.card) (by omega) (by omega) cost nn
    (boundedAction a b K) (e.trans room) rc (by omega) X.ordered Y.ordered
  by_cases eq : x = y
  · refine ⟨q.gram.map (Subgroup.inclusion le),?_,?_⟩
    · subst y
      exact fromRoute (X:=X) (Y:=X) le route.positive.1 nnc (by nlinarith) cap
    · intro _
      rw [Law.mapGram]
      exact ⟨Law.gramSym _,ρ.gramPositive _⟩
  exact ⟨_,fromRoute (X:=X) (Y:=Y) le route nnc (by nlinarith [sq_nonneg R]) cap,
    fun h => (eq h).elim⟩

end Ten.Passage
end

#print axioms Ten.Passage.Cap.raise
#print axioms Ten.Passage.fromRoute
#print axioms Ten.Passage.entryBound
#print axioms Ten.Passage.leafOfSpread
end

section
/-!
# Nested sets of available letters and the supply of positions lost at the next level
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {N k j D₀ W₀ : ℕ} {a b c : Perm (Fin n)} {w : H × H}
    {u : ℕ → Bool} {δ η : ℝ}

theorem pairLe (ha : a ∈ H) (hb : b ∈ H) : generatedPair a b ≤ H := by
  apply (Subgroup.closure_le H).2
  intro v hv
  rcases hv with rfl|rfl
  · exact ha
  exact hb

theorem majorMono (le : generatedPair a b ≤ generatedPair a c) :
    major a b K ⊆ major a c K := by
  intro v hv
  apply memMajor.mpr
  refine (memMajor.mp hv).trans_le (card_le_card ?_)
  intro z h
  obtain ⟨g,hg,rfl⟩ := memPatch.mp h
  exact memPatch.mpr ⟨_,le hg,rfl⟩

theorem pinConditions {X : Type*} [Fintype X] {a b c : Perm X} {v : X}
    (h : v ∈ newPins a b c K) : Wide (four a b) v K ∧ a v = v ∧ b v ≠ v ∧ c v = v :=
  (mem_filter.mp h).2

theorem pinsInside (a b c : Perm (Fin n)) (one : 1 ≤ K) :
    newPins a b c K ⊆ major a b K \ major a c K := by
  intro v hv
  obtain ⟨wide,ha,_,hc⟩ := pinConditions hv
  refine mem_sdiff.mpr ⟨memMajor.mpr ((wideOn a b v K).mp wide),?_⟩
  intro e
  have go := (wideOn a c v K).mpr (memMajor.mp e)
  have h (z : Fin n) (hz : z ∈ ({v} : Finset _)) (u : Bits) : four a c u z ∈ ({v} : Finset _) := by
    rw [mem_singleton.mp hz,mem_singleton]
    rcases u with ⟨_|_,_|_⟩ <;> simp [four,plus,Inspection.move,choice,Inspection.choose,ha,hc]
  have l := go _ (mem_singleton_self _) h
  rw [card_singleton] at l
  omega

def places (w : H × H) (a : Perm (Fin n)) (u : ℕ → Bool) (K j : ℕ) :=
  major (jump colours true a w) (nested colours a u w j) K

theorem nextPlaces (w : H × H) (a : Perm (Fin n)) (u : ℕ → Bool) (K j : ℕ) :
    places w a u K (j+1) ⊆ places w a u K j := by
  unfold places
  rw [nestedStep]
  apply majorMono
  have hx := (Ten.Transport.first (jump colours true a w) (nested colours a u w j)).property
  have hy := (Ten.Transport.second (jump colours true a w) (nested colours a u w j)).property
  have hm : Inspection.choose (nested colours a u w j) (u j) ∈
      generatedPair (jump colours true a w) (nested colours a u w j) := by
    cases u j
    · exact hy
    exact Subgroup.mul_mem _ hy hy
  exact pairLe hx (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hm) hx) hm)

theorem available (ok : GoodStage N k K W₀ t D₀ w a u j δ η) (one : 1 ≤ K)
    (enough : (r:ℝ) ≤ guarantee a) :
    r ≤ ((places w a u K j) \ (places w a u K (j+1))).card := by
  have le := card_le_card (pinsInside (jump colours true a w) (nested colours a u w j)
    (nested colours a u w (j+1)) one)
  exact le_trans (Nat.cast_le.mp (enough.trans ok.pins)) le

theorem placesSize (ok : GoodStage N k K W₀ t D₀ w a u j δ η) (frac : η ≤ 1/100) :
    99*n ≤ 100*(places w a u K j).card := by
  have e : (places w a u K j).card + (minors w a u j K).card = n := by
    unfold places major minors
    rw [card_compl_add_card,Fintype.card_fin]
  have l : (100:ℝ)*(minors w a u j K).card ≤ n := by
    linarith only [ok.few,mul_le_mul_of_nonneg_left frac (Nat.cast_nonneg (α:=ℝ) n)]
  have z : 100*(minors w a u j K).card ≤ n := by exact_mod_cast l
  omega

end Ten.Passage
end

/-!
## A complete leaf from a successful draw and displacement bounds
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

open Filter Real
universe v

def leafPrice (n m k t D N : ℕ) (R : ℝ) :=
  (D:ℝ)*Inspection.allowance n m k t R (N*(4*k*R))

theorem shortUp {G : Subgroup (Perm (Fin n))} (le : G ≤ H)
    (e : ShortWide ((pullAction ρ (Subgroup.inclusion le)).gauge ξ) R) :
    ShortWide (ρ.gauge ξ) R := by
  obtain ⟨g,ne,sz,small⟩ := e
  refine ⟨Subgroup.inclusion le g,?_,sz,small⟩
  exact fun eq => ne (Subtype.ext (congrArg (fun v : H => v.val) eq))

theorem drawToLeaf (I : Type*) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {n k t D r : ℕ} {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (ρ : Acting H E) (ξ : E) {R : ℝ} {N K W : ℕ} [NeZero N]
      {w : H × H} {h : Perm (Fin n)} {d : ℕ → Bool} {j : ℕ} {a b : H} {δ η : ℝ},
      GoodStage N k K W t D w h d j δ η → (places w h d K j).card = m → η ≤ 1/100 →
      (1000*log m)^2 ≤ t → 1 ≤ t → t ≤ D → 1000*D ≤ m → 2*D^2 ≤ m →
      a.val = jump colours true h w → b.val = nested colours h d w j →
      0 ≤ R → (ρ.gauge ξ).dist a ≤ R → (ρ.gauge ξ).dist b ≤ R →
      (t:ℝ)^2*((W:ℝ)/N+δ) ≤ 1/16 → 100*(2*r+1) ≤ D → (capacity K+1)*r ≤ m →
      ShortWide (ρ.gauge ξ) (2*√(leafPrice n m k t D N R)) ∨
        Leaf I ρ ξ (places w h d K j) r
          (96*√(leafPrice n m k t D N R*(n:ℝ)^ε)) (leafCap K n) := by
  apply (GoodDraw.upgrade.{v} 2 he).mono
  intro m go n k t D r H E hE hI ρ ξ R N K W hN w h d j a b δ η
    ok num frac base ht td small few av bv pos ha hb fit levels room
  subst m
  let A := jump colours true h w
  let B := nested colours h d w j
  have led : generatedPair A B ≤ H := pairLe (by unfold A;rw [←av];exact a.prop) (by unfold B;rw [←bv];exact b.prop)
  let ι := Subgroup.inclusion led
  let σ := pullAction ρ ι
  have ca : (σ.gauge ξ).dist (Ten.Transport.first A B) ≤ R := by
    have e : ι (Ten.Transport.first A B) = a := Subtype.ext av.symm
    change (ρ.gauge ξ).dist (ι _) ≤ R
    rwa [e]
  have cb : (σ.gauge ξ).dist (Ten.Transport.second A B) ≤ R := by
    have e : ι (Ten.Transport.second A B) = b := Subtype.ext bv.symm
    change (ρ.gauge ξ).dist (ι _) ≤ R
    rwa [e]
  have large (i) : K < (patch (generatedPair A B) (number (major A B K) i)).card :=
    memMajor.mp (numbered _ _)
  have many := placesSize ok frac
  have choice := go (a:=Ten.Transport.first A B) (b:=Ten.Transport.second A B)
    (fullAction (invariantMajor A B K)) σ ξ ok.draw (realizes _) many large
      base ht td small few rfl rfl pos ca cb fit levels
  rcases choice with stop|⟨p,_,hp,price⟩
  · exact .inl (shortUp led stop)
  have hn : 0 < n := by
    have l : (places w h d K j).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  right
  have mm : 2 ≤ (places w h d K j).card := by omega
  have rr : 3*r ≤ (places w h d K j).card := by omega
  refine leafOfSpread I led (ofPrecision hp mm (by decide))
    (price.trans ?_) (sqrt_nonneg _) many room rr hn
  unfold leafPrice Inspection.allowance
  rw [Real.sq_sqrt (by positivity)]

end Ten.Passage
end

#print axioms Ten.Passage.pairLe
#print axioms Ten.Passage.majorMono
#print axioms Ten.Passage.pinsInside
#print axioms Ten.Passage.nextPlaces
#print axioms Ten.Passage.available
#print axioms Ten.Passage.placesSize
#print axioms Ten.Passage.shortUp
#print axioms Ten.Passage.drawToLeaf
end

section
/-!
# Finite sampling after an initial random choice
-/

open Finset Equiv Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I J Y : Type*} [Fintype I] [Fintype J] [Fintype Y]
    {p : Law I} {q : Law J} {c d : ℝ} {f g h : I → ℝ}

def draw (p : Law I) (r : I → Law J) : Law (I × J) where
  w a := p.w a.1 * (r a.1).w a.2
  nn _ := mul_nonneg (p.nn _) ((r _).nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

theorem drawMean (p : Law I) (r : I → Law J) (f : I × J → ℝ) :
    mean (draw p r) f = mean p (fun i => mean (r i) (fun j => f (i,j))) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp only [draw,mul_assoc,mul_sum]

theorem pushMean (p : Law I) (u : I → J) (f : J → ℝ) :
    mean (p.map u) f = mean p (fun i => f (u i)) := Law.mapMean _ _ _

theorem meanOn (p : Law I) (h : ∀ i, p.w i ≠ 0 → f i ≤ g i) : mean p f ≤ mean p g := by
  apply sum_le_sum
  intro i _
  by_cases e : p.w i = 0
  · rw [e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h i e) (p.nn i)

theorem boundOn (p : Law I) (h : ∀ i, p.w i ≠ 0 → f i ≤ c) : mean p f ≤ c :=
  (meanOn p (g:=fun _ => c) h).trans_eq (Markers.meanConst p c)

theorem nonnegOn (p : Law I) (h : ∀ i, p.w i ≠ 0 → 0 ≤ f i) : 0 ≤ mean p f :=
  (Markers.meanConst p 0).symm.trans_le (meanOn p h)

theorem equalOn (p : Law I) (h : ∀ i, p.w i ≠ 0 → f i = g i) : mean p f = mean p g :=
  le_antisymm (meanOn p fun i a => (h i a).le) (meanOn p fun i a => (h i a).ge)

theorem meanSum {K : Type*} (p : Law I) (T : Finset K) (f : I → K → ℝ) :
    mean p (fun i => ∑ k ∈ T, f i k) = ∑ k ∈ T, mean p (fun i => f i k) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem drawPos {r : I → Law J} {a : I × J} (nz : (draw p r).w a ≠ 0) :
    p.w a.1 ≠ 0 ∧ (r a.1).w a.2 ≠ 0 :=
  ⟨fun e => nz (by simp [draw,e]),fun e => nz (by simp [draw,e])⟩

theorem mapNZ {u : I → J} {i : I} (nz : p.w i ≠ 0) : (p.map u).w (u i) ≠ 0 := by
  have a : 0 < p.w i := lt_of_le_of_ne (p.nn _) (Ne.symm nz)
  have e : p.w i ≤ (p.map u).w (u i) := by
    let f (j : I) := if u j = u i then p.w j else 0
    have h : f i ≤ ∑ j, f j := single_le_sum (f:=f)
      (fun j _ => by unfold f;split;exact p.nn _;exact le_rfl) (mem_univ _)
    simpa [f,Law.map] using h
  exact ne_of_gt (lt_of_lt_of_le a e)

end Ten.Passage
end

/-!
## The triangle inequality for the RMS cost of a finite random experiment
-/

open Finset Equiv Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I J Y : Type*} [Fintype I] [Fintype J] [Fintype Y]
    {p : Law I} {q : Law J} {c d : ℝ} {f g h : I → ℝ}

open Real

theorem weightedCS (p : Law I) (f g : I → ℝ) :
    mean p (fun i => f i*g i) ^ 2 ≤
    mean p (fun i => f i ^ 2) * mean p (fun i => g i ^ 2) := by
  have z := sum_mul_sq_le_sq_mul_sq univ (fun i => √(p.w i)*f i) (fun i => √(p.w i)*g i)
  have h (i) : √(p.w i)*f i*(√(p.w i)*g i) = p.w i*(f i*g i) := by
    rw [mul_mul_mul_comm,← sq,sq_sqrt (p.nn i)]
  simp only [h,mul_pow,sq_sqrt (p.nn _)] at z
  exact z

def Price (p : Law I) (f : I → ℝ) (c : ℝ) := 0 ≤ c ∧ mean p (fun i => f i ^ 2) ≤ c^2

theorem Price.add (a : Price p f c) (b : Price p g d) :
    Price p (fun i => f i+g i) (c+d) := by
  refine ⟨add_nonneg a.1 b.1,?_⟩
  have cs := (weightedCS p f g).trans
    (mul_le_mul a.2 b.2 (meanLower _ (fun _ => sq_nonneg _)) (sq_nonneg _))
  have le : mean p (fun i => f i*g i) ≤ c*d := by
    rw [← mul_pow] at cs
    nlinarith only [cs,mul_nonneg a.1 b.1]
  have h (i) : (f i+g i)^2 = f i^2 + g i^2 + 2*(f i*g i) := by ring
  simp only [h,meanAdd,Markers.meanScale]
  linarith only [a.2,b.2,le]

theorem Price.less (a : Price p g c) (nn : ∀ i, 0 ≤ f i)
    (le : ∀ i, p.w i ≠ 0 → f i ≤ g i) : Price p f c :=
  ⟨a.1,(meanOn p fun i h => pow_le_pow_left₀ (nn i) (le i h) 2).trans a.2⟩

theorem Price.initial {r : I → Law J} (a : Price p f c) :
    Price (draw p r) (fun z => f z.1) c := by
  refine ⟨a.1,?_⟩
  simp only [drawMean,Markers.meanConst]
  exact a.2

theorem finalPrice {r : I → Law J} (p : Law I) {f : I → J → ℝ} (nn : 0 ≤ c)
    (h : ∀ i, p.w i ≠ 0 → mean (r i) (fun j => f i j ^ 2) ≤ c^2) :
    Price (draw p r) (fun z => f z.1 z.2) c := by
  refine ⟨nn,?_⟩
  rw [drawMean]
  exact boundOn _ h

end Ten.Passage
end

#print axioms Ten.Passage.drawMean
#print axioms Ten.Passage.pushMean
#print axioms Ten.Passage.meanOn
#print axioms Ten.Passage.boundOn
#print axioms Ten.Passage.nonnegOn
#print axioms Ten.Passage.equalOn
#print axioms Ten.Passage.meanSum
#print axioms Ten.Passage.drawPos
#print axioms Ten.Passage.mapNZ
#print axioms Ten.Passage.weightedCS
#print axioms Ten.Passage.Price.add
#print axioms Ten.Passage.Price.less
#print axioms Ten.Passage.Price.initial
#print axioms Ten.Passage.finalPrice
end
