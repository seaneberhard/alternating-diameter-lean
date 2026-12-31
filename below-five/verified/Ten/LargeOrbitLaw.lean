import Ten.RecordedChoices
import Ten.BlockProbabilities
import Ten.AbelianCoordinates
import Ten.PrefixLaw

section
/-!
# Concatenating the groups of steps of a word with positive blocks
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
def window (h : Perm X) (d : ℕ → Bool) (r : ℕ) {k : ℕ} (u : Code k) :=
  script h d r (positive k) u

def earlierWords (h : Perm X) (d : ℕ → Bool) (r : ℕ) (v : Book N k) : ℕ → Script X
  | 0 => []
  | t+1 => if e : t < N then earlierWords h d r v t ++ window h d r (v ⟨t,e⟩)
      else earlierWords h d r v t

theorem nextWindow (h : Perm X) (d : ℕ → Bool) (r : ℕ) (v : Book N k) (i : Fin N) :
    earlierWords h d r v (i.val+1) =
      earlierWords h d r v i.val ++ window h d r (v i) := by
  rw [earlierWords,dite_eq_left i.isLt]

theorem sameEarlier (h : Perm X) (d : ℕ → Bool) (r : ℕ)
    (v : Book N k) (i : Fin N) (u : Code k) {t : ℕ} (le : t ≤ i.val) :
    earlierWords h d r (Function.update v i u) t = earlierWords h d r v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t < N := by omega
    have ne : (⟨t,ht⟩ : Fin N) ≠ i := by intro e; have := congrArg Fin.val e; simp at this; omega
    rw [earlierWords,earlierWords,dite_eq_left ht,dite_eq_left ht,Function.update_of_ne ne,ih (by omega)]

theorem earlierSize (h : Perm X) (d : ℕ → Bool) (r : ℕ) (v : Book N k)
    {t : ℕ} (le : t ≤ N) :
    (earlierWords h d r v t).length = t * expanded r k := by
  induction t with
  | zero => simp [earlierWords]
  | succ t ih =>
    rw [earlierWords,dite_eq_left (show t < N from le),List.length_append,window,scriptLength,
      ih (by omega),Nat.succ_mul t]
    rfl

theorem earlierTravel (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (v : Book N k) {t : ℕ} (le : t ≤ N) :
    travel F w (earlierWords h d r v t) =
      before (jump F true h w) (nested F h d w r) (positive k) v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [earlierWords,before,dite_eq_left (show t < N from le),dite_eq_left (show t < N from le),travelAppend,window,allTravel,ih (by omega)]

end Ten.Inspection
end

/-!
## The record and traveller positions at the start of each group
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
variable {c : ℕ} {i₁ i₂ : Fin N}

theorem earlierMatch [Fintype X] (h2 : Single J (h*h)) (d : ℕ → Bool) (r : ℕ)
    (v : Book N k) (t : ℕ) :
    Aligned J false false (earlierWords h d r v t) (earlierWords h d r v t) := by
  induction t with
  | zero => exact .done _
  | succ t ih =>
    rw [earlierWords]
    split
    · exact ih.link (scriptMatch h2 d r _ _ _)
    exact ih

theorem earlierComm (h : Perm X) (d : ℕ → Bool) (r : ℕ) (v : Book N k) (t : ℕ) :
    compatible h (earlierWords h d r v t) := by
  induction t with
  | zero => simp [earlierWords,compatible]
  | succ t ih =>
    rw [earlierWords]
    split
    · exact ih.append (scriptComm h d r _ _)
    exact ih

theorem Wide.walk {a b : Perm X} (large : Wide (four a b) x K) (v : Code k) :
    Wide (four a b) (run a b (positive k) v x) K := by
  induction k generalizing x with
  | zero => exact large
  | succ k ih =>
    rw [run,Perm.mul_apply]
    exact ih (large.next (v 0)) (Fin.tail v)

theorem Wide.stopped {a b : Perm X} (large : Wide (four a b) x K) (v : Book N k) (t : ℕ) :
    Wide (four a b) (before a b (positive k) v t x) K := by
  induction t with
  | zero => exact large
  | succ t ih =>
    rw [before]
    split
    · exact ih.walk _
    exact ih

structure Watch (Ω X : Type*) where
  F : Ω → Bool → Perm X
  w : Ω
  h : Perm X
  d : ℕ → Bool
  r : ℕ
  V : Finset X

variable (A : Watch Ω X) (v : Book N k)

def Watch.route (t : ℕ) := earlierWords A.h A.d A.r v t
def Watch.atTime (t : ℕ) := arrive A.F A.w A.V (A.route v t)
def Watch.known (t : ℕ) := history A.F A.w (blank X) A.V (A.route v t)
def Watch.number (t : ℕ) := disruptions A.F A.w A.h (blank X) A.V (A.route v t)
def Watch.trial (u : Code k) := window A.h A.d A.r u
def Watch.large (K : ℕ) (x : X) := Wide (four (jump A.F true A.h A.w)
    (nested A.F A.h A.d A.w A.r)) x K

theorem Watch.largeAt (wide : ∀ x ∈ A.V, A.large K x)
    {t : ℕ} (le : t ≤ N) (x : X) (hx : x ∈ A.atTime v t) : A.large K x := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [Watch.route,earlierTravel _ _ _ _ _ _ le]
  exact Wide.stopped (wide _ hy) v t

theorem Watch.routeNext (i : Fin N) :
    A.route v (i.val+1) = A.route v i.val ++ A.trial (v i) := nextWindow _ _ _ _ _

theorem Watch.atNext (i : Fin N) :
    A.atTime v (i.val+1) = arrive A.F A.w (A.atTime v i.val) (A.trial (v i)) := by
  rw [atTime,routeNext,arriveAppend];rfl

theorem Watch.knownNext (i : Fin N) :
    A.known v (i.val+1) =
      history A.F A.w (A.known v i.val) (A.atTime v i.val) (A.trial (v i)) := by
  rw [known,routeNext,historyAppend];rfl

end Ten.Inspection
end

#print axioms Ten.Inspection.nextWindow
#print axioms Ten.Inspection.sameEarlier
#print axioms Ten.Inspection.earlierSize
#print axioms Ten.Inspection.earlierTravel
#print axioms Ten.Inspection.earlierMatch
#print axioms Ten.Inspection.earlierComm
#print axioms Ten.Inspection.Wide.walk
#print axioms Ten.Inspection.Wide.stopped
#print axioms Ten.Inspection.Watch.largeAt
#print axioms Ten.Inspection.Watch.atNext
#print axioms Ten.Inspection.Watch.knownNext
end

section
/-!
# Counting disturbances and choices in a prefix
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
variable {c : ℕ} {i₁ i₂ : Fin N}
variable (A : Watch Ω X) (v : Book N k)
def Watch.flaw (i : Fin N) := A.number v i.val < A.number v (i.val+1)
def Watch.flaws := univ.filter (A.flaw v)
def Watch.faults := faultCount A.F A.w A.h (blank X) A.V (A.route v N)

theorem Watch.numberNext (i : Fin N) :
    A.number v (i.val+1) = A.number v i.val +
      disruptions A.F A.w A.h (A.known v i.val) (A.atTime v i.val) (A.trial (v i)) := by
  rw [number,routeNext,disruptionsAppend];rfl

theorem Watch.numberMono : Monotone (A.number v) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases le : t < N
  · rw [A.numberNext v ⟨t,le⟩]
    exact Nat.le_add_right _ _
  unfold number route
  rw [earlierWords,dite_eq_right le]

theorem Watch.quiet {i : Fin N} (ok : ¬A.flaw v i) :
    disruptions A.F A.w A.h (A.known v i.val) (A.atTime v i.val) (A.trial (v i)) = 0 := by
  rw [flaw,numberNext] at ok
  omega

theorem Watch.flawBound : (A.flaws v).card ≤ A.number v N := by
  have imp (i j : Fin N) (hi : i ∈ A.flaws v) (lt : i.val < j.val) :
      A.number v i.val < A.number v j.val :=
    lt_of_lt_of_le (show A.flaw v i from (mem_filter.mp hi).2) (A.numberMono v lt)
  rw [←card_range (A.number v N)]
  apply card_le_card_of_injOn fun i => A.number v i.val
  · intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (show A.flaw v i from (mem_filter.mp hi).2)
      (A.numberMono v i.isLt))
  intro i hi j hj e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim ((imp i j hi h).ne e)
  · exact Fin.ext h
  · exact False.elim ((imp j i hj h).ne e.symm)

theorem Watch.numberBound [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2) :
    A.number v N ≤ 3*A.faults v+2 :=
  (Nat.le_add_right _ _).trans (disruptionBound
    (earlierMatch h2 A.d A.r v N).ok two A.F A.w A.h (blank X))

theorem Watch.optionsAt (two : A.V.card ≤ 2) (i : Fin N) :
    (options A.F A.w A.h A.d A.r (A.known v i.val)).card ≤ 12*A.number v N := by
  rw [optionsBound]
  refine (branchTotal A.F A.w (blank X) two (active A.r)
    (earlierComm A.h A.d A.r v i.val)).trans ?_
  have e : (branches (jump A.F (active A.r) A.h A.w) (blank X (active A.r))).card = 0 :=
    by simp [blank,branches]
  rw [e,zero_add]
  exact Nat.mul_le_mul_left _ (A.numberMono v i.isLt.le)

end Ten.Inspection
end

/-!
## Two undisturbed groups force spacing unless a trajectory stays in the record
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
variable {c : ℕ} {i₁ i₂ : Fin N}
variable (A : Watch Ω X) (v : Book N k)
def Watch.test (K : ℕ) (i : Fin N) (u : Code k) : Prop :=
  (options A.F A.w A.h A.d A.r (A.known v i.val)).card ≤ K ∧
  ∃ x ∈ A.atTime v i.val, A.large K x ∧ remains A.F A.w A.h (A.known v i.val)
    (A.atTime v i.val) x (A.trial u)

def Watch.stuck (K : ℕ) := ∃ i : Fin N, A.test v K i (v i)
def Watch.bad (i : Fin N) :=
  ¬Spaced A.F A.h (A.atTime v i.val) (A.trial (v i)) A.w
def Watch.failures := univ.filter (A.bad v)

theorem Watch.preceding [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2)
    (wide : ∀ x ∈ A.V, A.large K x) (small : 12*A.number v N ≤ K)
    (free : ¬A.stuck v K) (i j : Fin N) (succ : j.val = i.val+1)
    (bad : A.bad v j) (quiet : ¬A.flaw v j) : A.flaw v i := by
  by_contra before
  apply bad
  refine quietClean (scriptMatch h2 A.d A.r (positive k) (v j) (v j)).ok (A.quiet v quiet) ?_
  intro y hy e
  rw [succ,A.atNext] at hy
  rw [succ,A.knownNext] at e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact free ⟨i,(A.optionsAt v two i).trans small,x,hx,
    A.largeAt v wide i.isLt.le x hx,hx,A.quiet v before,e⟩

theorem Watch.failureBound [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2)
    (wide : ∀ x ∈ A.V, A.large K x) (small : 12*A.number v N ≤ K)
    (free : ¬A.stuck v K) : (A.failures v).card ≤ 1+2*A.number v N := by
  let S := A.flaws v
  let C := insert 0 (S.image Fin.val ∪ S.image (fun i => i.val+1))
  have sub : (A.failures v).image Fin.val ⊆ C := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    by_cases e : j.val = 0
    · exact mem_insert.mpr (.inl e)
    apply mem_insert_of_mem
    by_cases q : A.flaw v j
    · exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ j,q⟩)))
    let i : Fin N := ⟨j.val-1,by omega⟩
    have s : j.val = i.val+1 := by dsimp [i]; omega
    have f := A.preceding v h2 two wide small free i j s (mem_filter.mp hj).2 q
    exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,f⟩,s.symm⟩))
  rw [←card_image_of_injective _ Fin.val_injective]
  have count : S.card ≤ A.number v N := A.flawBound v
  apply (card_le_card sub).trans
  refine (card_insert_le _ _).trans ?_
  have b := (card_union_le (S.image Fin.val) (S.image (fun i => i.val+1))).trans
    (Nat.add_le_add (card_image_le.trans count) (card_image_le.trans count))
  omega

end Ten.Inspection
end

#print axioms Ten.Inspection.Watch.numberNext
#print axioms Ten.Inspection.Watch.numberMono
#print axioms Ten.Inspection.Watch.quiet
#print axioms Ten.Inspection.Watch.flawBound
#print axioms Ten.Inspection.Watch.numberBound
#print axioms Ten.Inspection.Watch.optionsAt
#print axioms Ten.Inspection.Watch.preceding
#print axioms Ten.Inspection.Watch.failureBound
end

section
/-!
# A uniform probability bound conditional on the earlier groups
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
variable {c : ℕ} {i₁ i₂ : Fin N}
variable (A : Watch Ω X) (v : Book N k)
theorem Watch.independent (K : ℕ) (i : Fin N) (u : Code k) :
    A.test (Function.update v i u) K i = A.test v K i := by
  funext z
  unfold test known atTime route
  rw [sameEarlier _ _ _ _ _ _ le_rfl]

theorem Watch.givenPast [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2)
    (blocks : c*(K+1) ≤ k) (i : Fin N) :
    prob (uniform (Code k)) (A.test v K i) ≤ 2 * Reader.rate K ^ c := by
  let m := A.known v i.val
  let z := A.atTime v i.val
  let B (x : X) (u : Code k) := A.large K x ∧
    (options A.F A.w A.h A.d A.r m).card ≤ K ∧ remains A.F A.w A.h m z x (A.trial u)
  have nn := pow_nonneg (Reader.rateNN K) c
  have le : z.card ≤ 2 := (sameSize _ _ _ _).le.trans two
  refine (probCount _ (B:=B) (z:=Reader.rate K ^ c) z ?_ ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le) nn)
  · rintro u ⟨few,x,hx,large,yes⟩
    exact ⟨x,hx,large,few,yes⟩
  intro x _
  by_cases e : ∃ u, B x u
  · obtain ⟨u,large,few,_⟩ := e
    refine le_trans ?_ (escape h2 large few blocks z)
    exact probMono _ fun _ a => a.2.2
  apply meanUpper
  intro u
  rw [chance,ite_eq_right (show ¬B x u from fun a => e ⟨u,a⟩)]
  exact nn

theorem Watch.atOne [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2)
    (blocks : c*(K+1) ≤ k) (i : Fin N) :
    prob (uniform (Book N k)) (fun u => A.test u K i (u i)) ≤
      2 * Reader.rate K ^ c := by
  let f (v : Book N k) (u : Code k) := chance (A.test v K i u)
  have eq : ∀ v u, f (Function.update v i u) = f v := by
    intro v u;funext z;unfold f;rw [independent]
  unfold prob mean
  rw [uniformMean,← refresh i f eq]
  apply U_le
  intro v
  rw [←uniformMean]
  exact A.givenPast v h2 two blocks i

theorem Watch.anyStuck [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2)
    (blocks : c*(K+1) ≤ k) (N : ℕ) :
    prob (uniform (Book N k)) (fun u => A.stuck u K) ≤ N*(2*Reader.rate K ^ c) := by
  have r := probCount (uniform (Book N k)) (A:=fun v => A.stuck v K)
    (B:=fun i v => A.test v K i (v i)) univ
    (fun u h => by obtain ⟨i,e⟩ := h;exact ⟨i,mem_univ _,e⟩)
    (fun i _ => A.atOne h2 two blocks i)
  simpa only [card_univ,Fintype.card_fin] using r

end Ten.Inspection
end

/-!
## Separating accidents in the relabellings from long paths in the record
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
variable {c : ℕ} {i₁ i₂ : Fin N}
variable (A : Watch Ω X) (v : Book N k)
def critical (A : Watch Ω X) (K B : ℕ) (v : Book N k) :=
  (∀ x ∈ A.V, A.large K x) ∧ B < (A.failures v).card

theorem Watch.split [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2)
    {B j : ℕ} (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ B)
    (e : critical A K B v) : j ≤ A.faults v ∨ A.stuck v K := by
  by_cases f : j ≤ A.faults v
  · exact .inl f
  refine  .inr (Classical.byContradiction fun free => e.2.not_ge ?_)
  have a : A.number v N ≤ 3*j+2 := (A.numberBound v h2 two).trans (by omega)
  exact (A.failureBound v h2 two e.1 (by omega) free).trans (by omega)

theorem Watch.prob [Fintype X] (h2 : Single J (A.h*A.h)) (two : A.V.card ≤ 2)
    {B j : ℕ} (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ B)
    (blocks : c*(K+1) ≤ k) (N : ℕ) :
    Ten.Three.prob (uniform (Book N k)) (critical A K B) ≤
      Ten.Three.prob (uniform (Book N k)) (fun v => j ≤ A.faults v) +
        N*(2*Reader.rate K ^ c) := by
  refine (probUnion _ ?_).trans (add_le_add le_rfl (A.anyStuck h2 two blocks N))
  exact fun v => A.split v h2 two size budget

end Ten.Inspection
end

/-!
## Averaging first over the relabellings for accidents and first over the walk for traps
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}

def watchPair (w : H × H) (h : Perm (Fin n)) (d : ℕ → Bool) (r : ℕ) (V : Finset (Fin n)) :
    Watch (H × H) (Fin n) := ⟨colours,w,h,d,r,V⟩

def criticalCost (n T J N k r j c K : ℕ) :=
  (((N*expanded r k:ℕ):ℝ)*fee J T (1/((n:ℝ)-T-1)))^j + N*(2*Reader.rate K ^ c)

theorem criticalMean (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (h2 : Single J (h*h)) (two : V.card ≤ 2)
    (space : 4*(N*expanded r k) ≤ T) (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ B)
    (blocks : c*(K+1) ≤ k) (d : ℕ → Bool) :
    mean (pair p q) (fun w => prob (uniform (Book N k)) (critical (watchPair w h d r V) K B)) ≤
      criticalCost n T J N k r j c K := by
  have h0 := meanLe (pair p q) fun w => (watchPair w h d r V).prob h2 two size budget blocks N
  rw [meanAdd,Markers.meanConst] at h0
  apply h0.trans
  refine add_le_add ?_ le_rfl
  unfold prob
  rw [meanSwap]
  apply meanUpper
  intro v
  have el := earlierSize h d r v (le_refl N)
  have s := fixedFaults a b ht hA h2 (earlierMatch h2 d r v N).ok
    (by rw [el];exact space) V two j
  rw [el] at s
  exact s

theorem upperTail {I : Type*} [Fintype I] (p : Law I) {f : I → ℝ} {z : ℝ}
    (nn : ∀ i, 0 ≤ f i) (cost : mean p f ≤ z) (pos : 0 < δ) :
    prob p (fun i => δ < f i) ≤ z/δ := by
  rw [le_div_iff₀ pos,mul_comm,prob,←Markers.meanScale]
  apply le_trans _ cost
  apply meanLe
  intro i
  by_cases e : δ < f i
  · rw [chance,ite_eq_left e,mul_one];exact e.le
  rw [chance,ite_eq_right e,mul_zero]
  exact nn _

end Ten.Inspection
end

/-!
## One choice of relabellings for every starting pair on a large orbit
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}

def PairControl (N k K B : ℕ) (w : H × H) (h : Perm (Fin n)) (d : ℕ → Bool)
    (r : ℕ) (δ : ℝ) :=
  ∀ x y, prob (uniform (Book N k)) (critical (watchPair w h d r {x,y}) K B) ≤ δ

def pairCost (n T J N k r j c K : ℕ) (δ : ℝ) :=
  (n:ℝ)^2*(criticalCost n T J N k r j c K/δ)

theorem allPairs (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (h2 : Single J (h*h))
    (space : 4*(N*expanded r k) ≤ T) (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ B)
    (blocks : c*(K+1) ≤ k) (pos : 0 < δ) (d : ℕ → Bool) :
    prob (pair p q) (fun w => ¬PairControl N k K B w h d r δ) ≤
      pairCost n T J N k r j c K δ := by
  let f (z : Fin n × Fin n) (w : H × H) :=
    prob (uniform (Book N k)) (critical (watchPair w h d r {z.1,z.2}) K B)
  have e (z : Fin n × Fin n) (_ : z ∈ univ) :
      prob (pair p q) (fun w => δ < f z w) ≤ criticalCost n T J N k r j c K / δ := by
    have two : ({z.1,z.2} : Finset (Fin n)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact upperTail _ (fun _ => probNN _ _) (criticalMean a b ht hA h2 two space size
      budget blocks d) pos
  unfold pairCost
  have hc : (n:ℝ)^2 = ((univ : Finset (Fin n × Fin n)).card : ℝ) := by
    simp [sq]
  rw [hc]
  refine probCount _ (B:=fun z w => δ < f z w) univ ?_ e
  intro w bad
  unfold PairControl at bad
  push Not at bad
  obtain ⟨x,y,large⟩ := bad
  exact ⟨(x,y),mem_univ _,large⟩

end Ten.Inspection
end

#print axioms Ten.Inspection.Watch.independent
#print axioms Ten.Inspection.Watch.givenPast
#print axioms Ten.Inspection.Watch.atOne
#print axioms Ten.Inspection.Watch.anyStuck
#print axioms Ten.Inspection.Watch.split
#print axioms Ten.Inspection.Watch.prob
#print axioms Ten.Inspection.criticalMean
#print axioms Ten.Inspection.upperTail
#print axioms Ten.Inspection.allPairs
end

section
/-!
# The four positive moves suffice to test the orbit size
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X : Type*} {a b : Perm X} {x : X} {V : Finset X} {K : ℕ}

theorem closeFour (cl : ∀ x ∈ V, ∀ u, four a b u x ∈ V) :
    (∀ x ∈ V, a x ∈ V) ∧ (∀ x ∈ V, b x ∈ V) := by
  have e := closedUnder (a*b) (V:=V) (fun x hx => cl x hx (false,false))
  have ha (x) (hx : x ∈ V) : a x ∈ V := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (e.symm ▸ hx : x ∈ V.image (a*b))
    exact cl _ hy (false,true)
  refine ⟨ha,?_⟩
  have ea := closedUnder a ha
  intro x hx
  have hh : a (b x) ∈ V := cl x hx (false,false)
  rw [←ea] at hh
  obtain ⟨z,hz,eq⟩ := mem_image.mp hh
  exact a.injective eq ▸ hz

def generatedPair (a b : Perm X) := Subgroup.closure ({a,b} : Set (Perm X))

theorem pairClosed (ha : ∀ y ∈ V, a y ∈ V) (hb : ∀ y ∈ V, b y ∈ V)
    {g : Perm X} (hg : g ∈ generatedPair a b) : ∀ y ∈ V, g y ∈ V := by
  unfold generatedPair at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl|e
    · exact ha
    have h : g = b := e
    exact h.symm ▸ hb
  | one => exact fun _ h => h
  | mul g h _ _ left right => exact fun _ hy => left _ (right _ hy)
  | inv g _ ih =>
    intro y hy
    rw [← closedUnder g ih] at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rwa [show g⁻¹ (g z) = z from g.symm_apply_apply z]

end Ten.Inspection
end

/-!
## The orbit criterion with a specified equality test on letters
-/

open Equiv Finset Ten.Three Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X : Type*} {a b : Perm X} {x : X} {V : Finset X} {K : ℕ}

theorem wideOn [DecidableEq X] [Fintype X] (a b : Perm X) (x : X) (K : ℕ) :
    Wide (four a b) x K ↔ K < (patch (generatedPair a b) x).card := by
  constructor
  · intro large
    refine large _ (patchSelf _ _) ?_
    intro y hy z
    apply patchStable _ _ _ hy
    have ha : a ∈ generatedPair a b := Subgroup.subset_closure (by simp)
    have hb : b ∈ generatedPair a b := Subgroup.subset_closure (by simp)
    rcases z with ⟨_|_,_|_⟩ <;> exact Subgroup.mul_mem _
      (by first | exact ha | exact Subgroup.mul_mem _ ha ha)
      (by first | exact hb | exact Subgroup.mul_mem _ hb hb)
  intro big S hx cl
  refine big.trans_le (card_le_card ?_)
  intro y hy
  obtain ⟨g,hg,rfl⟩ := memPatch.mp hy
  exact pairClosed (closeFour cl).1 (closeFour cl).2 hg x hx

end Ten.Inspection
end

/-!
## Reading the group action at the boundaries of the windows
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}
variable {G : Subgroup (Perm (Fin n))} {a b : G} {e : Fin m ↪ Fin n} {w : H × H}
theorem mapBefore {Y Z : Type*} [Group Y] [Group Z] (f : Y →* Z) (a b : Y) (s : Code k)
    (v : Book N k) (t : ℕ) :
    f (before a b s v t) = before (f a) (f b) s v t := by
  induction t with
  | zero => exact map_one _
  | succ t ih =>
    rw [before,before]
    split
    · rw [map_mul,mapRun,ih]
    exact ih

theorem stoppedPositions (w : H × H) (av : a.val = jump colours true h w)
    (bv : b.val = nested colours h d w r) (x y : Fin n) (v : Book N k) (i : Fin N) :
    arrive colours w {x,y} (earlierWords h d r v i.val) =
      {(before a b (positive k) v i.val).val x,(before a b (positive k) v i.val).val y} := by
  have eq : (before a b (positive k) v i.val).val =
      before (jump colours true h w) (nested colours h d w r) (positive k) v i.val := by
    rw [←av,←bv]
    exact mapBefore G.subtype a b (positive k) v i.val
  rw [arrive,earlierTravel _ _ _ _ _ _ i.isLt.le,eq]
  ext z
  simp only [mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨u,rfl|rfl,rfl⟩
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (eq|eq)
  · exact ⟨x,.inl rfl,eq.symm⟩
  exact ⟨y,.inr rfl,eq.symm⟩

end Ten.Inspection
end

/-!
## Converting the event on relabellings to the pair test inside an arbitrary invariant set
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}
variable {G : Subgroup (Perm (Fin n))} {a b : G} {e : Fin m ↪ Fin n} {w : H × H}
theorem failureTimes (w : H × H) (av : a.val = jump colours true h w)
    (bv : b.val = nested colours h d w r) (x y : Fin n) (v : Book N k) :
    (watchPair w h d r {x,y}).failures v =
    badTimes a b (positive k) (twoFailures colours w h d r (positive k) x y) v := by
  unfold Watch.failures badTimes
  apply filter_congr
  intro i _
  unfold Watch.bad twoFailures
  have e : (watchPair w h d r {x,y}).atTime v i.val =
      {(before a b (positive k) v i.val).val x,(before a b (positive k) v i.val).val y} :=
    stoppedPositions w av bv x y v i
  rw [e]
  rfl

theorem PairControl.few (good : PairControl N k K B w h d r δ)
    (av : a.val = jump colours true h w) (bv : b.val = nested colours h d w r)
    (wide : ∀ x, Wide (four a.val b.val) (e x) K) :
    FewGroups N B colours w h d r (positive k) e a b δ := by
  intro x y
  refine le_trans ?_ (good (e x) (e y))
  apply probMono
  intro v bad
  refine ⟨?_,?_⟩
  · intro z hz
    change z ∈ ({e x,e y} : Finset (Fin n)) at hz
    have p := wide x
    have q := wide y
    rw [av,bv] at p q
    rcases mem_insert.mp hz with hx|hy
    · exact hx.symm ▸ p
    exact (mem_singleton.mp hy).symm ▸ q
  rw [failureTimes w av bv]
  exact bad

end Ten.Inspection
end

#print axioms Ten.Inspection.closeFour
#print axioms Ten.Inspection.pairClosed
#print axioms Ten.Inspection.wideOn
#print axioms Ten.Inspection.mapBefore
#print axioms Ten.Inspection.stoppedPositions
#print axioms Ten.Inspection.failureTimes
#print axioms Ten.Inspection.PairControl.few
end

section
/-!
# Failure probability for the three tests on the same two relabellings
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}
variable {G : Subgroup (Perm (Fin n))} {a b : G} {e : Fin m ↪ Fin n} {w : H × H}
structure GoodDraw (N k K W t D : ℕ) (w : H × H) (h : Perm (Fin n)) (d : ℕ → Bool)
    (r : ℕ) (δ : ℝ) : Prop where
  localTest : Local colours h d r (positive k) t D w
  pairs : PairControl N k K W w h d r δ

def drawCost (n t T J D S N k r j c K : ℕ) (δ : ℝ) :=
  twoCosts n t J T k r D + pairCost n S J N k r j c K δ

theorem drawLoss {S D W : ℕ} (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (ne : h ≠ 1) (h2 : Single J (h*h))
    (d : ℕ → Bool) (r : ℕ)
    (space : 4*(expanded r k)*t ≤ T)
    (room : 4*(expanded r (depth n D))*(depth n D) ≤ T)
    (cap : 2*t*(T+1) ≤ n) (pos : 1 ≤ t) (len : t*digits n ≤ k)
    (small : S ≤ T) (windows : 4*(N*expanded r k) ≤ S)
    (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ W)
    (blocks : c*(K+1) ≤ k) (hp : 0 < δ) :
    prob (pair p q) (fun w => ¬GoodDraw N k K W t D w h d r δ) ≤
      drawCost n t T J D S N k r j c K δ := by
  have weak := localLoss a b ht hA ne h2 d r (positive k) space room cap pos len
  have strong := allPairs (allowLess a small) (allowLess b small) (by omega)
    hA h2 windows size budget blocks hp d
  refine (probUnion _ ?_).trans (add_le_add weak strong)
  intro w bad
  by_cases localTest : Local colours h d r (positive k) t D w
  · exact .inr (fun e => bad ⟨localTest,e⟩)
  exact .inl localTest

end Ten.Inspection
end

/-!
## An accurate law on every large invariant set made up of sufficiently large orbits
-/

open Real Filter Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

universe u

theorem GoodDraw.upgrade (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {n k t D B : ℕ} {G H : Subgroup (Perm (Fin n))}
      {L : Subgroup (Perm (Fin m))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : G →* L) (ρ : Acting G E) (ξ : E) {R : ℝ} {N K W : ℕ} [NeZero N]
      {e : Fin m ↪ Fin n} {w : H × H} {h : Perm (Fin n)}
      {d : ℕ → Bool} {r : ℕ} {a b : G} {δ : ℝ},
      GoodDraw N k K W t D w h d r δ → Restricts φ e → 99*n ≤ 100*m →
      (∀ x, K < (patch (generatedPair a.val b.val) (e x)).card) →
      (1000*log m)^2 ≤ t → 1 ≤ t → t ≤ D → 1000*D ≤ m → 2*D^2 ≤ m →
      a.val = jump colours true h w → b.val = nested colours h d w r →
      0 ≤ R → (ρ.gauge ξ).dist a ≤ R → (ρ.gauge ξ).dist b ≤ R →
      (t:ℝ)^2*((W:ℝ)/N+δ) ≤ 1/16 → 100*B ≤ D →
      ShortWide (ρ.gauge ξ) (2*√(D*allowance n m k t R (N*(4*k*R)))) ∨
        ∃ p : Law G, p.rev = p ∧ Precise (p.map φ) A B ∧
          ρ.rmsSq ξ p ≤ D*allowance n m k t R (N*(4*k*R))*(n:ℝ)^ε := by
  apply (Local.byWindows.{u,0} A he).mono
  intro m go n k t D B G H L E hE hI φ ρ ξ R N K W hN e w h d r a b δ
    ok res many wide base ht td small few av bv pos ha hb fit levels
  have wa (x : Fin m) : Wide (four a.val b.val) (e x) K :=
    (wideOn a.val b.val (e x) K).mpr (wide x)
  have prep := @PairControl.few n m k N r K W H h d δ G a b e w ok.pairs av bv wa
  exact @go n k t D B G L E hE hI φ ρ ξ R N W hN e (H × H) w colours h d r
    (positive k) a b δ ok.localTest res many base ht td small few av bv pos ha hb prep fit levels

end Ten.Inspection
end

#print axioms Ten.Inspection.drawLoss
#print axioms Ten.Inspection.GoodDraw.upgrade
end
