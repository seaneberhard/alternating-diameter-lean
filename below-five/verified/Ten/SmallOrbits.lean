import Ten.LargeOrbitLaw

section
/-!
# Between two stationary jumps the alternating walk retraces a path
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
structure Reflection (R T : α → α) : Prop where
  inj : Injective T
  reverse : ∀ x, T (R (T x)) = R x

theorem Reflection.iterate (a : Reflection R₀ T₀) (k : ℕ) (x : α) :
    T₀^[k] (R₀ (T₀^[k] x)) = R₀ x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply,iterate_succ_apply' T₀ k x,a.reverse,ih]

theorem Reflection.fixed (a : Reflection R₀ T₀) (start : R₀ z₀ = z₀) (k : ℕ) :
    R₀ (T₀^[k] z₀) = T₀^[k] z₀ ↔ IsPeriodicPt (T₀^[2]) k z₀ := by
  have q := (a.iterate k z₀).trans start
  change _ ↔ T₀^[2]^[k] z₀ = z₀
  rw [←iterate_mul,two_mul,iterate_add_apply]
  constructor
  · exact fun e => e ▸ q
  exact fun e => a.inj.iterate k (q.trans e.symm)

theorem Reflection.first (a : Reflection R₀ T₀) (start : R₀ z₀ = z₀)
    (stop : R₀ (T₀^[2^r] z₀) = T₀^[2^r] z₀) :
    ∃ j ≤ r, R₀ (T₀^[2^j] z₀) = T₀^[2^j] z₀ ∧
      ∀ t, 0 < t → t < 2^j → R₀ (T₀^[t] z₀) ≠ T₀^[t] z₀ := by
  have q := (a.fixed start _).mp stop
  obtain ⟨j,hj,f⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp q.minimalPeriod_dvd
  refine ⟨j,hj,(a.fixed start _).mpr ?_,?_⟩
  · rw [←f];exact isPeriodicPt_minimalPeriod _ _
  intro t hp ht eq
  have le := Nat.le_of_dvd hp ((a.fixed start t).mp eq).minimalPeriod_dvd
  rw [f] at le
  exact ht.not_ge le

end Ten.Inspection
end

/-!
## The graph of recorded steps when it is a matching, with loops allowed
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
def CloseBy (P : Perm X) (x y : X) := ∃ s d, oriented P s d x = y

theorem CloseBy.rev (e : CloseBy P x y) : CloseBy P y x := by
  obtain ⟨s,d,rfl⟩ := e
  refine ⟨!s,d,?_⟩
  cases s
  · exact (size P d).symm_apply_apply x
  exact (size P d).apply_symm_apply x

theorem CloseBy.square (e : CloseBy P x x) : (P*P) x = x := by
  obtain ⟨s,d,k⟩ := e
  have a : size P d x = x := by
    cases s
    · exact k
    have b := congrArg (size P d) k
    exact b.symm.trans ((size P d).apply_symm_apply _)
  cases d
  · change P x = x at a
    rw [Perm.mul_apply,a,a]
  exact a

theorem CloseBy.other (e : CloseBy P x y) (ne : (P*P) x ≠ x) : (P*P) y ≠ y := by
  obtain ⟨s,d,rfl⟩ := e
  intro eq
  have a : P*P*oriented P s d = oriented P s d*(P*P) := orientedComm P s d
  apply ne
  apply (oriented P s d).injective
  rwa [←Perm.mul_apply,←a,Perm.mul_apply]

def Matching (P : Perm X) (V : Finset X) :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, CloseBy P x y → CloseBy P x z → y = z

theorem matchLoop (P : Perm X) (x : X) : Matching P {x} := by
  intro _ _ _ hy _ hz _ _
  exact (mem_singleton.mp hy).trans (mem_singleton.mp hz).symm

theorem matchEdge (edge : CloseBy P x y) (non : (P*P) x ≠ x) : Matching P {x,y} := by
  have q : ¬CloseBy P x x := fun e => non e.square
  have r : ¬CloseBy P y y := fun e => edge.other non e.square
  intro a ha b hb z hz s t
  simp only [mem_insert,mem_singleton] at ha hb hz
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hz with rfl|rfl <;> first | rfl | contradiction

theorem Matching.join (m1 : Matching P V) (m2 : Matching P W)
    (sep : ∀ x ∈ W, ∀ y ∈ V, ¬CloseBy P x y) : Matching P (V ∪ W) := by
  intro x hx y hy z hz a b
  rcases mem_union.mp hx with v|w
  · refine m1 _ v y ?_ z ?_ a b
    · exact (mem_union.mp hy).resolve_right (fun e => sep _ e _ v a.rev)
    exact (mem_union.mp hz).resolve_right (fun e => sep _ e _ v b.rev)
  refine m2 _ w y ?_ z ?_ a b
  · exact (mem_union.mp hy).resolve_left (fun e => sep _ w _ e a)
  exact (mem_union.mp hz).resolve_left (fun e => sep _ w _ e b)

end Ten.Inspection
end

/-!
## Reading an alternating walk by means of two partial matchings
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
def partner (P : Perm X) (V : Finset X) (x : X) :=
  if e : ∃ y, x ∈ V ∧ y ∈ V ∧ CloseBy P x y then e.choose else x

theorem Matching.hit (ok : Matching P V) (hx : x ∈ V) (hy : y ∈ V)
    (hit : CloseBy P x y) : partner P V x = y := by
  have e : ∃ y, x ∈ V ∧ y ∈ V ∧ CloseBy P x y := ⟨y,hx,hy,hit⟩
  rw [partner,dite_eq_left e]
  exact ok _ hx _ e.choose_spec.2.1 _ hy e.choose_spec.2.2 hit

theorem Matching.twice (ok : Matching P V) : Involutive (partner P V) := by
  intro x
  by_cases e : ∃ y, x ∈ V ∧ y ∈ V ∧ CloseBy P x y
  · obtain ⟨y,hx,hy,edge⟩ := e
    rw [ok.hit hx hy edge,ok.hit hy hx edge.rev]
  have a : partner P V x = x := by rw [partner,dite_eq_right e]
  rw [a,a]

def Paired (p : Bool → Perm X) (m : Mask X) := ∀ i, Matching (p i) (m i)

def reflectAt (p : Bool → Perm X) (m : Mask X) (z : Bool × X) :=
  (z.1,partner (p z.1) (m z.1) z.2)

def crossStep (p : Bool → Perm X) (m : Mask X) (z : Bool × X) :=
  (!z.1,partner (p z.1) (m z.1) z.2)

theorem Paired.reflect (ok : Paired p m) :
    Reflection (reflectAt p m) (crossStep p m) where
  inj := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have a : (!i) = (!j) := congrArg Prod.fst e
    have b : i = j := by simpa using congrArg Bool.not a
    subst j
    exact congrArg (Prod.mk i) ((ok i).twice.injective (congrArg Prod.snd e))
  reverse := by
    rintro ⟨i,x⟩
    change (!(!i),partner (p (!i)) (m (!i))
      (partner (p (!i)) (m (!i)) (partner (p i) (m i) x))) = (i,partner (p i) (m i) x)
    rw [(ok (!i)).twice _, Bool.not_not]

theorem Paired.fixedHere (ok : Paired p m) (hx : x ∈ m i) (hy : y ∈ m i)
    (hit : CloseBy (p i) x y) :
    reflectAt p m (i,x) = (i,x) ↔ y = x := by
  change (i,partner (p i) (m i) x) = (i,x) ↔ _
  rw [(ok i).hit hx hy hit]
  simp

end Ten.Inspection
end

#print axioms Ten.Inspection.Reflection.iterate
#print axioms Ten.Inspection.Reflection.fixed
#print axioms Ten.Inspection.Reflection.first
#print axioms Ten.Inspection.CloseBy.rev
#print axioms Ten.Inspection.CloseBy.square
#print axioms Ten.Inspection.CloseBy.other
#print axioms Ten.Inspection.matchLoop
#print axioms Ten.Inspection.matchEdge
#print axioms Ten.Inspection.Matching.join
#print axioms Ten.Inspection.Matching.hit
#print axioms Ten.Inspection.Matching.twice
#print axioms Ten.Inspection.Paired.reflect
#print axioms Ten.Inspection.Paired.fixedHere
end

section
/-!
# Both colours are present at every vertex of a closed alternating walk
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
def ReadAt (F : Ω → Bool → Perm X) (w : Ω) (m : Mask X) (x : X) (l : Script X) :=
  ∀ i, footprint F w {x} l i ⊆ m i

theorem ReadAt.head (r : ReadAt F w m x ((i,g)::l)) :
    x ∈ m i ∧ jump F i g w x ∈ m i := by
  have e := r i
  rw [footprint] at e
  simp only [bothMasks,atOwn,image_singleton] at e
  exact ⟨e (mem_union_left _ (mem_union_left _ (mem_singleton_self _))),
    e (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))⟩

theorem ReadAt.tail (r : ReadAt F w m x ((i,g)::l)) :
    ReadAt F w m (jump F i g w x) l := by
  intro k
  have e := r k
  simp only [footprint,bothMasks,image_singleton] at e
  exact Subset.trans subset_union_right e

theorem ReadAt.cut (r : ReadAt F w m x (l++u)) :
    ReadAt F w m x l ∧ ReadAt F w m (travel F w l x) u := by
  have s (i : Bool) := r i
  simp only [←fromBlank,historyAppend,arrive,image_singleton] at s
  constructor
  · intro i
    rw [←fromBlank]
    exact (historyExtends _ _ _ _ _ _).trans (s i)
  intro i
  exact Subset.trans subset_union_right (s i)

theorem ReadAt.ends [Fintype X] (r : ReadAt F w m x l)
    (fit : Aligned J i j l u) (ne : l ≠ []) :
    x ∈ m i ∧ travel F w l x ∈ m (!j) := by
  induction fit generalizing x with
  | done => exact (ne rfl).elim
  | @more i j g h l v pair fit ih =>
    refine ⟨r.head.1,?_⟩
    rw [travel,Perm.mul_apply]
    by_cases e : l = []
    · subst l
      cases fit
      rw [Bool.not_not,travel,Perm.one_apply]
      exact r.head.2
    exact (ih r.tail e).2

theorem ReadAt.cover [Fintype X] (r : ReadAt F w m x l)
    (fit : Aligned J i j l u) (first : x ∈ m (!i)) (last : travel F w l x ∈ m j) :
    ∀ k, insert x (used (footprint F w {x} l)) ⊆ m k := by
  induction fit generalizing x with
  | done i =>
    intro k
    simp only [footprint,used,blank,union_empty]
    refine insert_subset ?_ (empty_subset _)
    cases k <;> cases i <;> first | exact first | exact last
  | @more i j g h l v pair fit ih =>
    rw [travel,Perm.mul_apply] at last
    have a := ih r.tail (by rw [Bool.not_not];exact r.head.2) last
    intro k
    have start : x ∈ m k := by cases k <;> cases i <;> first | exact first | exact r.head.1
    apply insert_subset start
    have b := a k
    intro z hz
    simp only [used,footprint,bothMasks,image_singleton,onlyAt] at hz
    apply Or.elim (show z = x ∨ z ∈ insert (jump F i g w x)
        (used (footprint F w {jump F i g w x} l)) by
      cases i <;> simp [used] at hz ⊢ <;> tauto)
    · exact fun e => e.symm ▸ start
    exact fun e => b e

end Ten.Inspection
end

/-!
## Only four powers of the template occur in the expanded walk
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
def LoosePower (h g : Perm X) := ∃ s d, g = oriented h s d
def WithPowers (h : Perm X) (l : Script X) := ∀ a ∈ l, LoosePower h a.2
def relabelled (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (i : Bool) :=
  jump F i h w

theorem LoosePower.size (h : Perm X) (b : Bool) :
    LoosePower h (Inspection.size h b) := ⟨false,b,rfl⟩

theorem LoosePower.back (a : LoosePower h g) : LoosePower h g⁻¹ := by
  obtain ⟨s,d,rfl⟩ := a
  exact ⟨!s,d,by cases s <;> simp [oriented]⟩

theorem orientLift (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (i s d : Bool) :
    jump F i (oriented h s d) w = oriented (jump F i h w) s d := by
  cases s <;> cases d <;> simp [oriented,size,jumpBack,jumpMul]

theorem LoosePower.near (a : LoosePower h g) (F : Ω → Bool → Perm X) (w : Ω)
    (i : Bool) (x : X) : CloseBy (jump F i h w) x (jump F i g w x) := by
  obtain ⟨s,d,rfl⟩ := a
  exact ⟨s,d,by rw [orientLift]⟩

theorem WithPowers.append (a : WithPowers h l) (b : WithPowers h u) :
    WithPowers h (l++u) := fun _ e => (List.mem_append.mp e).elim (a _) (b _)

theorem WithPowers.head (a : WithPowers h ((i,g)::l)) : LoosePower h g :=
  a (i,g) List.mem_cons_self

theorem WithPowers.tail (a : WithPowers h ((i,g)::l)) : WithPowers h l :=
  fun _ e => a _ (List.mem_cons_of_mem _ e)

theorem WithPowers.one (a : LoosePower h g) (i : Bool) : WithPowers h [(i,g)] := by
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact a

theorem expansionPowers (a : LoosePower h g) (d : ℕ → Bool) (r : ℕ) :
    WithPowers h (expand h d r g) := by
  induction r generalizing g with
  | zero => exact WithPowers.one a _
  | succ r ih =>
    rw [expand]
    have k := LoosePower.size h (d r)
    exact (ih k).append ((WithPowers.one a _).append (ih k.back))

theorem leadingPowers (h : Perm X) (d : ℕ → Bool) (r : ℕ) :
    WithPowers h (leading h d r) := by
  cases r
  · simp [WithPowers,leading]
  exact expansionPowers (LoosePower.size _ _) _ _

end Ten.Inspection
end

/-!
## A matching determines the walk, independently of the powers at the recorded jumps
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
theorem Paired.agrees (ok : Paired (relabelled F w h) m)
    (e : LoosePower h g) (r : ReadAt F w m x ((i,g)::l)) :
    partner (relabelled F w h i) (m i) x = jump F i g w x :=
  (ok i).hit r.head.1 r.head.2 (e.near F w i x)

theorem Paired.firstChoice (ok : Paired (relabelled F w h) m)
    (r : ReadAt F w m x ((i,h)::l)) (s : ReadAt F w m x ((i,h*h)::u)) :
    jump F i h w x = x := by
  have a := ok.agrees (LoosePower.size h false) r
  have b := ok.agrees (LoosePower.size h true) s
  have e : jump F i (h*h) w x = jump F i h w x := b.symm.trans a
  rw [jumpMul,Perm.mul_apply] at e
  exact (jump F i h w).injective e

theorem Paired.walk [Fintype X] (ok : Paired (relabelled F w h) m)
    (fit : Aligned J i j l u) (powers : WithPowers h l) (r : ReadAt F w m x l) :
    (crossStep (relabelled F w h) m)^[l.length] (i,x) = (j,travel F w l x) := by
  induction fit generalizing x with
  | done => rfl
  | @more i j g h' l v pair fit ih =>
    rw [List.length_cons,iterate_succ_apply,travel,Perm.mul_apply]
    have start : crossStep (relabelled F w h) m (i,x) = (!i,jump F i g w x) :=
      congrArg (Prod.mk (!i)) (ok.agrees powers.head r)
    rw [start,ih powers.tail r.tail]

theorem leadingFit [Fintype X] (a : Single J (h*h)) (d : ℕ → Bool) (r : ℕ) :
    Aligned J false (active r) (leading h d r) (leading h d r) := by
  cases r
  · exact .done false
  exact expandMatch a _ _ (a.size _).both

theorem leadingSize (h : Perm X) (d : ℕ → Bool) (r : ℕ) :
    (leading h d r).length + 1 = 2^r := by
  cases r with
  | zero => rfl
  | succ r => rw [leading,expandSize,pow_succ,mul_comm]

theorem centreCut (h : Perm X) (d : ℕ → Bool) (r : ℕ) :
    ∃ l : Script X, ∀ g, expand h d r g = leading h d r ++ (active r,g)::l := by
  cases r with
  | zero => exact ⟨[],fun _ => rfl⟩
  | succ r =>
    exact ⟨expand h d r (size h (d r))⁻¹,fun _ => rfl⟩

end Ten.Inspection
end

#print axioms Ten.Inspection.ReadAt.head
#print axioms Ten.Inspection.ReadAt.tail
#print axioms Ten.Inspection.ReadAt.cut
#print axioms Ten.Inspection.ReadAt.ends
#print axioms Ten.Inspection.ReadAt.cover
#print axioms Ten.Inspection.LoosePower.back
#print axioms Ten.Inspection.orientLift
#print axioms Ten.Inspection.LoosePower.near
#print axioms Ten.Inspection.expansionPowers
#print axioms Ten.Inspection.leadingPowers
#print axioms Ten.Inspection.Paired.agrees
#print axioms Ten.Inspection.Paired.firstChoice
#print axioms Ten.Inspection.Paired.walk
#print axioms Ten.Inspection.leadingFit
#print axioms Ten.Inspection.leadingSize
#print axioms Ten.Inspection.centreCut
end

section
/-!
# A walk in an orbit of at most K letters returns after K factorial repetitions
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
theorem smallReturn [Fintype X] {G : Subgroup (Perm X)}
    (small : (patch G x).card ≤ K) (hg : g ∈ G) : (g^K.factorial) x = x := by
  let a (i : Fin (K+1)) : ↥(patch G x) :=
    ⟨(g^i.val) x,memPatch.mpr ⟨_,G.pow_mem hg i.val,rfl⟩⟩
  have aux (i j : Fin (K+1)) (lt : i < j) (eq : a i = a j) : (g^K.factorial) x = x := by
    have l : i.val < j.val := lt
    have e : (g^i.val) x = (g^j.val) x := congrArg Subtype.val eq
    have q : (g^(j.val-i.val)) x = x := by
      apply (g^i.val).injective
      rw [←Perm.mul_apply,←pow_add,Nat.add_sub_of_le l.le,e]
    have p : IsPeriodicPt g (j.val-i.val) x := by rwa [Perm.coe_pow] at q
    obtain ⟨c,hc⟩ := Nat.dvd_factorial (m:=j.val-i.val) (n:=K) (by omega) (by omega)
    rw [hc,Perm.coe_pow]
    exact p.mul_const c
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by
    rw [Fintype.card_coe,Fintype.card_fin]
    omega)
  exact (lt_or_gt_of_ne ne).elim (fun l => aux i j l eq) (fun l => aux j i l eq.symm)

def strand (h : Perm X) (d : ℕ → Bool) (r : ℕ) (b : Bool) :=
  (true,size h b)::expand h d r (size h b)

def repeatStrand (h : Perm X) (d : ℕ → Bool) (r : ℕ) (b : Bool) : ℕ → Script X
  | 0 => []
  | n+1 => strand h d r b ++ repeatStrand h d r b n

def tour (h : Perm X) (d : ℕ → Bool) (r K : ℕ) :=
  repeatStrand h d r false K.factorial ++ repeatStrand h d r true K.factorial

theorem strandTravel (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (b : Bool) :
    travel F w (strand h d r b) =
      choose (nested F h d w r) b * choose (jump F true h w) b := by
  rw [strand,travel,oneExpansion,nested,jump,jump,chooseConj,chooseConj]
  rfl

theorem repeatTravel (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (d : ℕ → Bool)
    (r : ℕ) (b : Bool) (M : ℕ) :
    travel F w (repeatStrand h d r b M) = travel F w (strand h d r b) ^ M := by
  induction M with
  | zero => rw [pow_zero];rfl
  | succ M ih => rw [repeatStrand,travelAppend,ih,pow_succ]

def TinyOrbit (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) (d : ℕ → Bool)
    (r K : ℕ) (x : X) :=
  ¬Wide (four (jump F true h w) (nested F h d w r)) x K

theorem TinyOrbit.lap [Fintype X] (a : TinyOrbit F w h step r K x) (b : Bool) :
    travel F w (repeatStrand h step r b K.factorial) x = x := by
  rw [repeatTravel,strandTravel]
  let A := jump F true h w
  let C := nested F h step w r
  let G := generatedPair A C
  have ha : A ∈ G := Subgroup.subset_closure (by simp)
  have hb : C ∈ G := Subgroup.subset_closure (by simp)
  have small : (patch G x).card ≤ K := le_of_not_gt (fun q => a ((wideOn A C x K).mpr q))
  exact smallReturn small (G.mul_mem (by cases b;exact hb;exact G.mul_mem hb hb)
    (by cases b;exact ha;exact G.mul_mem ha ha))

theorem TinyOrbit.closed [Fintype X] (a : TinyOrbit F w h step r K x) :
    travel F w (tour h step r K) x = x := by
  rw [tour,travelAppend,Perm.mul_apply,a.lap,a.lap]

end Ten.Inspection
end

/-!
## Length, alternation and initial segments of the two closed walks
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
theorem repeatSize (h : Perm X) (d : ℕ → Bool) (r : ℕ) (b : Bool) (M : ℕ) :
    (repeatStrand h d r b M).length = M*(2*2^r) := by
  induction M with
  | zero => simp [repeatStrand]
  | succ M ih =>
    rw [repeatStrand,List.length_append,strand,List.length_cons,expandSize,ih,
      Nat.succ_mul M,add_comm]

def tourSize (r K : ℕ) := 2*(K.factorial*(2*2^r))

theorem tourLength (h : Perm X) (d : ℕ → Bool) (r K : ℕ) :
    (tour h d r K).length = tourSize r K := by
  rw [tour,List.length_append,repeatSize,repeatSize,tourSize,two_mul (K.factorial*(2*2^r))]

theorem tourPositive (h : Perm X) (d : ℕ → Bool) (r K : ℕ) :
    2^r < (tour h d r K).length := by
  rw [tourLength,tourSize]
  have a := Nat.factorial_pos K
  have b : 0 < 2^r := by positivity
  nlinarith

theorem repeatFit [Fintype X] (a : Single J (h*h)) (d : ℕ → Bool) (r : ℕ)
    (b : Bool) (M : ℕ) :
    Aligned J true true (repeatStrand h d r b M) (repeatStrand h d r b M) := by
  induction M with
  | zero => exact .done _
  | succ M ih =>
    rw [repeatStrand]
    exact (Aligned.more (i:=true) (a.size b).both (expandMatch a d r (a.size b).both)).link ih

theorem tourFit [Fintype X] (a : Single J (h*h)) (d : ℕ → Bool) (r K : ℕ) :
    Aligned J true true (tour h d r K) (tour h d r K) :=
  (repeatFit a d r _ _).link (repeatFit a d r _ _)

theorem repeatPowers (h : Perm X) (d : ℕ → Bool) (r : ℕ) (b : Bool) (M : ℕ) :
    WithPowers h (repeatStrand h d r b M) := by
  induction M with
  | zero => simp [WithPowers,repeatStrand]
  | succ M ih =>
    rw [repeatStrand]
    have a := LoosePower.size h b
    exact ((WithPowers.one a true).append (expansionPowers a d r)).append ih

theorem tourPowers (h : Perm X) (d : ℕ → Bool) (r K : ℕ) :
    WithPowers h (tour h d r K) :=
  (repeatPowers _ _ _ _ _).append (repeatPowers _ _ _ _ _)

theorem TinyOrbit.records [Fintype X] (sm : TinyOrbit F w h step r K x)
    (see : ReadAt F w m x (tour h step r K)) (b : Bool) :
    ReadAt F w m x (strand h step r b) := by
  have p : ReadAt F w m x (repeatStrand h step r b K.factorial) := by
    cases b
    · exact see.cut.1
    have e := see.cut.2
    rw [sm.lap] at e
    exact e
  have eq : K.factorial = K.factorial-1+1 := (Nat.sub_add_cancel (Nat.factorial_pos K)).symm
  rw [eq,repeatStrand] at p
  exact p.cut.1

end Ten.Inspection
end

/-!
## Two choices of magnitude force both generators to fix the starting point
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
variable [Fintype X]
theorem TinyOrbit.firstFixed (sm : TinyOrbit F w h step r K x)
    (see : ReadAt F w m x (tour h step r K)) (ok : Paired (relabelled F w h) m) :
    jump F true h w x = x :=
  ok.firstChoice (sm.records see false) (sm.records see true)

theorem TinyOrbit.lawOfMotion (sm : TinyOrbit F w h step r K x)
    (see : ReadAt F w m x (tour h step r K)) (ok : Paired (relabelled F w h) m)
    (h2 : Single J (h*h)) (b : Bool) :
    (crossStep (relabelled F w h) m)^[2*2^r] (true,x) =
      (true,choose (nested F h step w r) b x) := by
  have fit : Aligned J true true (strand h step r b) (strand h step r b) :=
    .more (h2.size b).both (expandMatch h2 step r (h2.size b).both)
  have powers : WithPowers h (strand h step r b) :=
    (WithPowers.one (LoosePower.size h b) true).append
      (expansionPowers (LoosePower.size h b) _ _)
  have init : choose (jump F true h w) b x = x := by
    cases b <;> simp [choose,sm.firstFixed see ok]
  have a := ok.walk fit powers (sm.records see b)
  rw [strandTravel,Perm.mul_apply,init,strand,List.length_cons,expandSize] at a
  exact a

theorem TinyOrbit.secondFixed (sm : TinyOrbit F w h step r K x)
    (see : ReadAt F w m x (tour h step r K)) (ok : Paired (relabelled F w h) m)
    (h2 : Single J (h*h)) : nested F h step w r x = x := by
  have eq := (sm.lawOfMotion see ok h2 true).symm.trans (sm.lawOfMotion see ok h2 false)
  exact (nested F h step w r).injective (congrArg Prod.snd eq)

theorem TinyOrbit.firstStop (sm : TinyOrbit F w h step r K x)
    (see : ReadAt F w m x (tour h step r K)) (ok : Paired (relabelled F w h) m)
    (h2 : Single J (h*h)) :
    let R := reflectAt (relabelled F w h) m
    let T := crossStep (relabelled F w h) m
    ∃ j ≤ r, R (T^[2^j] (true,x)) = T^[2^j] (true,x) ∧
      ∀ t, 0 < t → t < 2^j → R (T^[t] (true,x)) ≠ T^[t] (true,x) := by
  have a := sm.records see false
  have hx : reflectAt (relabelled F w h) m (true,x) = (true,x) :=
    (ok.fixedHere a.head.1 a.head.2 ((LoosePower.size h false).near F w true x)).mpr
      (sm.firstFixed see ok)
  apply ok.reflect.first hx
  apply (ok.reflect.fixed hx _).mpr
  change (crossStep (relabelled F w h) m)^[2]^[2^r] (true,x) = _
  rw [←iterate_mul,sm.lawOfMotion see ok h2 false]
  exact congrArg (Prod.mk true) (sm.secondFixed see ok h2)

end Ten.Inspection
end

#print axioms Ten.Inspection.smallReturn
#print axioms Ten.Inspection.strandTravel
#print axioms Ten.Inspection.repeatTravel
#print axioms Ten.Inspection.TinyOrbit.lap
#print axioms Ten.Inspection.TinyOrbit.closed
#print axioms Ten.Inspection.tourLength
#print axioms Ten.Inspection.tourPositive
#print axioms Ten.Inspection.tourFit
#print axioms Ten.Inspection.tourPowers
#print axioms Ten.Inspection.TinyOrbit.records
#print axioms Ten.Inspection.TinyOrbit.firstFixed
#print axioms Ten.Inspection.TinyOrbit.lawOfMotion
#print axioms Ten.Inspection.TinyOrbit.secondFixed
#print axioms Ten.Inspection.TinyOrbit.firstStop
end

section
/-!
# Counting the missing assignments for all labels seen so far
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
def enter (m : Mask X) (i : Bool) (x y : X) := bothMasks m (onlyAt i {x,y})

theorem enterHere (m : Mask X) (i : Bool) (x y : X) :
    enter m i x y i = m i ∪ {x,y} := by rw [enter,bothMasks,atOwn]

theorem enterAway (m : Mask X) (i : Bool) (x y : X) :
    enter m i x y (!i) = m (!i) := by cases i <;> simp [enter,bothMasks,onlyAt]

theorem enterRenew (m : Mask X) (i : Bool) (x : X) (P : Perm X) :
    renew m {x} i P = enter m i x (P x) := by
  simp [renew,enter]

theorem enterWidth (m : Mask X) (i : Bool) (x y : X) :
    width (enter m i x y) = (m i ∪ {x,y}).card + (m (!i)).card := by
  have e (m : Mask X) : width m = (m i).card + (m (!i)).card := by
    cases i <;> simp [width,add_comm]
  rw [e,enterHere,enterAway]

def seenAll (m : Mask X) (x : X) := insert x (used m)
def holes (m : Mask X) (x : X) : ℤ := 2*((seenAll m x).card:ℤ) - width m

theorem holesBlank (x : X) : holes (blank X) x = 2 := by
  simp [holes,seenAll,blank,used,width]

theorem holesFull (all : ∀ i, seenAll m x ⊆ m i) : holes m x = 0 := by
  have eq (i : Bool) : seenAll m x = m i :=
    Subset.antisymm (all i) (fun _ h => mem_insert_of_mem (known i h))
  rw [holes,width,←eq false,←eq true]
  omega

theorem readHistory (F : Ω → Bool → Perm X) (w : Ω) (m : Mask X) (x : X) (l : Script X) :
    ReadAt F w (history F w m {x} l) x l := fun _ => subset_union_right

theorem closedHoles [Fintype X] (fit : Aligned J i i l u) (ne : l ≠ [])
    (ret : travel F w l x = x) (init : ∀ k, used m ⊆ m k) :
    holes (history F w m {x} l) (travel F w l x) = 0 := by
  have r := readHistory F w m x l
  obtain ⟨a,b⟩ := r.ends fit ne
  rw [ret] at b ⊢
  have e := r.cover fit b (ret.symm ▸ a)
  apply holesFull
  intro k z hz
  have occ : z ∈ used m ∨ z ∈ insert x (used (footprint F w {x} l)) := by
    simp only [seenAll,used,history,bothMasks,mem_union,mem_insert] at hz ⊢
    tauto
  exact occ.elim (fun h => historyExtends _ _ _ _ _ k (init k h)) (fun h => e k h)

end Ten.Inspection
end

/-!
## Fresh edges leave the count unchanged, and fresh loops decrease it by one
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
theorem seenAfter (m : Mask X) (i : Bool) (x y : X) :
    seenAll (enter m i x y) y = insert y (seenAll m x) := by
  ext a
  cases i <;> simp [seenAll,used,enter,bothMasks,onlyAt] <;> tauto

theorem colourWidth (m : Mask X) (i : Bool) :
    width m = (m i).card + (m (!i)).card := by cases i <;> simp [width,add_comm]

theorem oldPair (hx : x ∈ m i) (hy : y ∈ m i) : enter m i x y = m := by
  funext j
  by_cases eq : j = i
  · subst j
    rw [enterHere]
    exact union_eq_left.mpr (insert_subset hx (singleton_subset_iff.mpr hy))
  have e : j = (!i) := by cases j <;> cases i <;> simp_all
  rw [e,enterAway]

theorem oldCost (hx : x ∈ m i) (hy : y ∈ m i) :
    holes (enter m i x y) y = holes m x := by
  have a : seenAll m y = used m := insert_eq_of_mem (known i hy)
  have b : seenAll m x = used m := insert_eq_of_mem (known i hx)
  rw [oldPair hx hy,holes,holes,a,b]

theorem loopCost (hx : x ∉ m i) : holes (enter m i x x) x + 1 = holes m x := by
  have e : m i ∪ {x,x} = insert x (m i) := by ext; simp
  rw [holes,seenAfter,insert_eq_of_mem (show x ∈ seenAll m x from mem_insert_self _ _),
    enterWidth,e,card_insert_of_notMem hx,holes,colourWidth m i]
  omega

theorem edgeCost (hx : x ∉ m i) (hy : y ∉ seenAll m x) :
    holes (enter m i x y) y = holes m x := by
  have e : m i ∪ {x,y} = insert y (insert x (m i)) := by
    ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
  have ne : y ∉ insert x (m i) := fun h => hy (insert_subset (mem_insert_self _ _)
    (fun _ hz => mem_insert_of_mem (known i hz)) h)
  rw [holes,seenAfter,card_insert_of_notMem hy,enterWidth,e,card_insert_of_notMem ne,
    card_insert_of_notMem hx,holes,colourWidth m i]
  omega

theorem outputCost (hx : x ∈ m i) (hy : y ∉ seenAll m x) :
    holes (enter m i x y) y = holes m x + 1 := by
  have e : m i ∪ {x,y} = insert y (m i) := by
    ext z; simp only [mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (h|rfl|rfl)
      · exact .inr h
      · exact .inr hx
      exact .inl rfl
    tauto
  have ne : y ∉ m i := fun h => hy (mem_insert_of_mem (known i h))
  rw [holes,seenAfter,card_insert_of_notMem hy,enterWidth,e,card_insert_of_notMem ne,
    holes,colourWidth m i]
  omega

end Ten.Inspection
end

/-!
## An equality case in the assignment count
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
structure Guarded (P : Perm X) (m : Mask X) (i : Bool) (x y : X) : Prop where
  fresh : x ∉ m i → y ∉ m i
  separate : x ∉ m i → ∀ u ∈ ({x,y} : Finset X), ∀ v ∈ m i, ¬CloseBy P u v
  unique : y ∉ m i → y ≠ x → y ∉ seenAll m x

theorem Guarded.next (guard : Guarded P m i x y) (hx : x ∉ m i) (ne : y ≠ x) :
    y ∉ enter m i x y (!i) := by
  rw [enterAway]
  exact fun e => guard.unique (guard.fresh hx) ne (mem_insert_of_mem (known _ e))

theorem Paired.more (old : Paired p m) (guard : Guarded (p i) m i x y) (hx : x ∉ m i)
    (e : Matching (p i) {x,y}) : Paired p (enter m i x y) := by
  intro j
  by_cases b : j = i
  · subst j
    rw [enterHere]
    exact (old i).join e (guard.separate hx)
  have a : j = (!i) := by cases i <;> cases j <;> simp_all
  rw [a,enterAway];exact old _

theorem Guarded.ledger (guard : Guarded (p i) m i x y) (edge : CloseBy (p i) x y)
    (short : x ∉ m i → (p i*p i) x = x → 1 ≤ c) :
    holes m x ≤ holes (enter m i x y) y + c ∧
      (holes (enter m i x y) y + c ≤ holes m x → Paired p m → Paired p (enter m i x y)) := by
  by_cases old : x ∈ m i
  · by_cases placed : y ∈ m i
    · rw [oldCost old placed,oldPair old placed]
      exact ⟨by omega,fun _ h => h⟩
    have diff : y ≠ x := by rintro rfl;exact placed old
    rw [outputCost old (guard.unique placed diff)]
    exact ⟨by omega,fun h => False.elim (by omega)⟩
  by_cases e : y = x
  · subst y
    have a := short old edge.square
    have b := loopCost old
    refine ⟨by omega,fun _ h => h.more guard old ?_⟩
    rw [insert_eq_of_mem (mem_singleton_self x)]
    exact matchLoop _ _
  rw [edgeCost old (guard.unique (guard.fresh old) e)]
  exact ⟨by omega,fun h ok => ok.more guard old (matchEdge edge
    (fun k => by have := short old k;omega))⟩

def tollAt (F : Ω → Bool → Perm X) (w : Ω) (h g : Perm X) (m : Mask X) (i : Bool) (x : X) : ℕ :=
  if Safe F w h g m {x} i then 0 else 1

theorem tollPositive (hx : x ∉ m i) (s : (relabelled F w h i*relabelled F w h i) x = x)
    (g : Perm X) : 1 ≤ tollAt F w h g m i x := by
  unfold tollAt
  split
  · rename_i a
    apply False.elim
    apply (a.fresh x (mem_singleton_self _) hx).1
    rw [jumpMul]
    exact s
  exact le_rfl

end Ten.Inspection
end

#print axioms Ten.Inspection.enterRenew
#print axioms Ten.Inspection.enterWidth
#print axioms Ten.Inspection.holesBlank
#print axioms Ten.Inspection.holesFull
#print axioms Ten.Inspection.readHistory
#print axioms Ten.Inspection.closedHoles
#print axioms Ten.Inspection.seenAfter
#print axioms Ten.Inspection.oldPair
#print axioms Ten.Inspection.oldCost
#print axioms Ten.Inspection.loopCost
#print axioms Ten.Inspection.edgeCost
#print axioms Ten.Inspection.outputCost
#print axioms Ten.Inspection.Guarded.next
#print axioms Ten.Inspection.Paired.more
#print axioms Ten.Inspection.Guarded.ledger
#print axioms Ten.Inspection.tollPositive
end

section
/-!
# The equality case for a whole closed walk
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
def GuardedPath (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X) :
    Mask X → X → Script X → Prop
  | _,_,[] => True
  | m,x,(i,g)::l =>
    let y := jump F i g w x
    Guarded (jump F i h w) m i x y ∧ GuardedPath F w h (enter m i x y) y l

theorem GuardedPath.sum (all : GuardedPath F w h m x l) (pow : WithPowers h l) :
    let n := history F w m {x} l
    let c := faultCount F w h m {x} l
    holes m x ≤ holes n (travel F w l x) + c ∧
    (holes n (travel F w l x) + c ≤ holes m x →
      Paired (relabelled F w h) m → Paired (relabelled F w h) n) := by
  dsimp only
  induction l generalizing x m with
  | nil =>
    rw [faultCount,historyNil,travel,Perm.one_apply]
    exact ⟨by simp,fun _ t => t⟩
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    rw [GuardedPath] at all
    have e := all.1.ledger (p:=relabelled F w h) (c:=tollAt F w h g m i x)
      (pow.head.near F w i x) (fun hx s => tollPositive hx s g)
    have b := ih all.2 pow.tail
    rw [recordCons,travel,Perm.mul_apply,faultCount,enterRenew,image_singleton]
    unfold tollAt at e
    refine ⟨by omega,fun le start => ?_⟩
    exact b.2 (by omega) (e.2 (by omega) start)

theorem GuardedPath.paired [Fintype X] (all : GuardedPath F w h m x l)
    (pow : WithPowers h l) (fit : Aligned J i i l u) (ne : l ≠ [])
    (ret : travel F w l x = x) (init : ∀ k, used m ⊆ m k)
    (few : (faultCount F w h m {x} l : ℤ) ≤ holes m x)
    (start : Paired (relabelled F w h) m) :
    Paired (relabelled F w h) (history F w m {x} l) := by
  refine (all.sum pow).2 ?_ start
  rwa [closedHoles fit ne ret init,zero_add]

theorem pairedEmpty (p : Bool → Perm X) : Paired p (blank X) := by
  simp [Paired,Matching,blank]

theorem TinyOrbit.paired [Fintype X] (sm : TinyOrbit F w h step r K x)
    (h2 : Single J (h*h)) (all : GuardedPath F w h (blank X) x (tour h step r K))
    (few : faultCount F w h (blank X) {x} (tour h step r K) ≤ 2) :
    Paired (relabelled F w h) (footprint F w {x} (tour h step r K)) := by
  rw [← fromBlank]
  have ne : tour h step r K ≠ [] :=
    List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) (tourPositive h step r K))
  exact all.paired (tourPowers _ _ _ _) (tourFit h2 step r K) ne sm.closed
    (by simp [used,blank]) (by rw [holesBlank]; exact_mod_cast few) (pairedEmpty _)

end Ten.Inspection
end

/-!
## Reading the first stationary step from a fresh source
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
def newLoop (F : Ω → Bool → Perm X) (w : Ω) :
    Mask X → X → Script X → ℕ → Prop
  | _,_,[],_ => False
  | m,x,(i,g)::_,0 => x ∉ m i ∧ jump F i g w x = x
  | m,x,(i,g)::l,t+1 =>
    let y := jump F i g w x
    newLoop F w (enter m i x y) y l t

def FirstMark (p : Bool → Perm X) (m : Mask X) (i : Bool) (x : X) (t : ℕ) :=
  let R := reflectAt p m
  let T := crossStep p m
  R (T^[t] (i,x)) = T^[t] (i,x) ∧ ∀ s < t, R (T^[s] (i,x)) ≠ T^[s] (i,x)

theorem FirstMark.after (b : FirstMark p m i x (c+1)) (e : partner (p i) (m i) x = y) :
    y ≠ x ∧ FirstMark p m (!i) y c := by
  have first : crossStep p m (i,x) = (!i,y) := congrArg (Prod.mk (!i)) e
  have shift (t : ℕ) : (crossStep p m)^[t+1] (i,x) = (crossStep p m)^[t] (!i,y) :=
    by rw [iterate_succ_apply,first]
  refine ⟨fun f => b.2 0 (Nat.succ_pos _) (congrArg (Prod.mk i) (e.trans f)),?_,?_⟩
  · rw [←shift]
    exact b.1
  intro t ht
  rw [←shift]
  exact b.2 _ (Nat.succ_lt_succ ht)

theorem GuardedPath.firstMark [Fintype X] (all : GuardedPath F w h m x l)
    (pow : WithPowers h l) (fit : Aligned J i j l u)
    (read : ReadAt F w m' x l) (ok : Paired (relabelled F w h) m')
    (new : x ∉ m i) (le : c < l.length)
    (stop : FirstMark (relabelled F w h) m' i x c) : newLoop F w m x l c := by
  induction fit generalizing c x m with
  | done => simp at le
  | @more i j g t l v pair fit ih =>
    have a := ok.agrees pow.head read
    cases c with
    | zero =>
      have q : partner (relabelled F w h i) (m' i) x = x := congrArg Prod.snd stop.1
      exact ⟨new,a.symm.trans q⟩
    | succ c =>
      rw [GuardedPath] at all
      obtain ⟨ne,b⟩ := stop.after a
      exact ih all.2 pow.tail read.tail (all.1.next new ne) (Nat.lt_of_succ_lt_succ le) b

end Ten.Inspection
end

/-!
## Only the powers of two can be the second fresh stationary observation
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
theorem GuardedPath.secondMark [Fintype X] (all : GuardedPath F w h (blank X) x l)
    (pow : WithPowers h l) (fit : Aligned J i j l u)
    (read : ReadAt F w m' x l) (ok : Paired (relabelled F w h) m')
    (le : c+1 < l.length)
    (stop :
      let R := reflectAt (relabelled F w h) m'
      let T := crossStep (relabelled F w h) m'
      R (T^[c+1] (i,x)) = T^[c+1] (i,x) ∧
      ∀ t, 0 < t → t < c+1 → R (T^[t] (i,x)) ≠ T^[t] (i,x)) :
    newLoop F w (blank X) x l (c+1) := by
  cases fit with
  | done => simp at le
  | @more i j g t l v pair fit =>
    have a := ok.agrees pow.head read
    have shift (n : ℕ) : (crossStep (relabelled F w h) m')^[n+1] (i,x) =
        (crossStep (relabelled F w h) m')^[n] (!i,jump F i g w x) := by
      rw [iterate_succ_apply]
      exact congrArg ((crossStep (relabelled F w h) m')^[n]) (congrArg (Prod.mk (!i)) a)
    rw [GuardedPath] at all
    apply all.2.firstMark pow.tail fit read.tail ok _ (Nat.lt_of_succ_lt_succ le)
    · constructor
      · rw [←shift]
        exact stop.1
      intro t ht
      rw [←shift]
      exact stop.2 (t+1) (by omega) (by omega)
    · rw [enterAway]
      simp [blank]

theorem TinyOrbit.loopPair [Fintype X] (sm : TinyOrbit F w h step r K x)
    (h2 : Single J (h*h)) (all : GuardedPath F w h (blank X) x (tour h step r K))
    (few : faultCount F w h (blank X) {x} (tour h step r K) ≤ 2) :
    ∃ j ≤ r, newLoop F w (blank X) x (tour h step r K) 0 ∧
        newLoop F w (blank X) x (tour h step r K) (2^j) := by
  have ok := sm.paired h2 all few
  have read : ReadAt F w (footprint F w {x} (tour h step r K)) x (tour h step r K) :=
    fun _ => Subset.refl _
  obtain ⟨j,hj,e⟩ := sm.firstStop read ok h2
  refine ⟨j,hj,?_,?_⟩
  · have start := sm.firstFixed read ok
    have eq : K.factorial = K.factorial-1+1 := (Nat.sub_add_cancel (Nat.factorial_pos K)).symm
    rw [tour,eq,repeatStrand,strand,List.cons_append,List.cons_append,newLoop]
    exact ⟨by simp [blank],start⟩
  have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans_lt (tourPositive h step r K)
  have pos : 0 < 2^j := by positivity
  generalize 2^j = y at bound e pos ⊢
  cases y with
  | zero => omega
  | succ y => exact all.secondMark (tourPowers _ _ _ _) (tourFit h2 step r K) read ok bound e

end Ten.Inspection
end

#print axioms Ten.Inspection.GuardedPath.sum
#print axioms Ten.Inspection.GuardedPath.paired
#print axioms Ten.Inspection.pairedEmpty
#print axioms Ten.Inspection.TinyOrbit.paired
#print axioms Ten.Inspection.FirstMark.after
#print axioms Ten.Inspection.GuardedPath.firstMark
#print axioms Ten.Inspection.GuardedPath.secondMark
#print axioms Ten.Inspection.TinyOrbit.loopPair
end

section
/-!
# An estimate after the next observed jump, uniformly in its result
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
omit [Fintype Ω] [Fintype X] in
theorem enterAfter (m : Mask X) (i : Bool) (x y : X) :
    enter m i x y = after m i x y := by
  funext j
  ext z
  cases i <;> cases j <;> simp [enter,after,add,bothMasks,onlyAt] <;> tauto

omit [Fintype Ω] [Fintype X] in
theorem nextRoom (ht : width m + 2*(L+1) ≤ T) (i : Bool) (x y : X) :
    width (enter m i x y) + 2*L ≤ T := by
  rw [enterAfter]
  have a : width (after m i x y) ≤ width m + 2 := afterWidth
  omega

theorem boundAfter (i : Bool) (g : Perm X) (x : X) (w : Ω)
    (Q : Mask X → X → Ω → Prop)
    (go : ∀ v ∈ cell F m w, let y := jump F i g v x
      Bounds p (cell F (enter m i x y) v) c (Q (enter m i x y) y)) :
    Bounds p (cell F m w) c (fun v => let y := jump F i g v x
      Q (enter m i x y) y v) := by
  apply Bounds.combine (record F i g x)
  intro u hu
  have a := go u hu
  rw [observation _ _ _ hu]
  simp only [enterAfter] at a ⊢
  refine a.restrict ?_
  intro v hv e
  rw [←observation i g x hu] at hv
  have eq : jump F i g v x = jump F i g u x := congrArg Prod.snd (memSlice.mp hv).2
  rwa [eq] at e

theorem Fresh.loopAt (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : valid J i l) (room : width m + 2*l.length ≤ T)
    (x : X) (w : Ω) (k : ℕ) :
    Bounds p (cell F m w) (J*c) (fun v => newLoop F v m x l k) := by
  induction l generalizing m i x w k with
  | nil => exact (Bounds.empty _ _ _ (by simp [newLoop])).raise (by positivity)
  | cons u l ih =>
    obtain ⟨j,g⟩ := u
    rw [valid] at fit
    rw [List.length_cons] at room
    cases k with
    | zero =>
      by_cases free : x ∉ m j
      · refine ((a.stay (by omega) free g w).raise
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fit.2.1) hc)).restrict ?_
        exact fun _ _ z => z.2
      exact (Bounds.empty _ _ _ (fun _ _ e => free e.1)).raise (by positivity)
    | succ k =>
      exact boundAfter j g x w (fun n y v => newLoop F v n y l k)
        (fun v _ => ih fit.2.2 (nextRoom room _ _ _) _ v k)

end Ten.Inspection
end

/-!
## Probability of two fresh stationary observations with specified separation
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
theorem Fresh.twoLoops (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : valid J i l) (room : width m + 2*l.length ≤ T)
    (x : X) (w : Ω) (k : ℕ) (pos : 0 < k) :
    Bounds p (cell F m w) ((J*c)^2)
      (fun v => newLoop F v m x l 0 ∧ newLoop F v m x l k) := by
  cases l with
  | nil => exact (Bounds.empty _ _ _ (by simp [newLoop])).raise (by positivity)
  | cons u l =>
    obtain ⟨j,g⟩ := u
    cases k with
    | zero => omega
    | succ k =>
      let bad (z : X × X) := x ∉ m j ∧ z.2 = x
      have one : Bounds p (cell F m w) (J*c) (fun v => bad (record F j g x v)) :=
        a.loopAt hc fit room x w 0
      rw [List.length_cons] at room
      rw [valid] at fit
      rw [sq,← zero_add (J*c*(J*c))]
      refine Bounds.split (f:=record F j g x) bad (by positivity) le_rfl one ?_ ?_
      · intro u hu _
        have b := a.loopAt hc fit.2.2 (nextRoom room j x (jump F j g u x))
          (jump F j g u x) u k
        rw [enterAfter,←observation j g x hu] at b
        refine b.restrict ?_
        intro v hv e
        have eq : jump F j g v x = jump F j g u x := congrArg Prod.snd (memSlice.mp hv).2
        have t := e.2
        rwa [newLoop,enterAfter,eq] at t
      intro u _ no
      apply Bounds.empty
      intro v hv e
      apply no
      rw [←(memSlice.mp hv).2]
      exact e.1

theorem Fresh.powersOfTwo (a : Fresh p F T c) (hc : 0 ≤ c)
    (fit : valid J i l) (room : width m + 2*l.length ≤ T)
    (x : X) (w : Ω) (r : ℕ) :
    Bounds p (cell F m w) (((r:ℝ)+1)*(J*c)^2) (fun v =>
      ∃ j ≤ r, newLoop F v m x l 0 ∧ newLoop F v m x l (2^j)) := by
  have e : (r:ℝ)+1 = ((range (r+1)).card:ℝ) := by simp
  rw [e]
  apply Bounds.union (range (r+1)) (fun j v => newLoop F v m x l 0 ∧
    newLoop F v m x l (2^j)) (fun j _ => a.twoLoops hc fit room x w _ (by positivity))
  rintro v _ ⟨j,hj,a⟩
  exact ⟨j,mem_range.mpr (by omega),a⟩

end Ten.Inspection
end

#print axioms Ten.Inspection.enterAfter
#print axioms Ten.Inspection.nextRoom
#print axioms Ten.Inspection.boundAfter
#print axioms Ten.Inspection.Fresh.loopAt
#print axioms Ten.Inspection.Fresh.twoLoops
#print axioms Ten.Inspection.Fresh.powersOfTwo
end

section
/-!
# Nine tests of a new source suffice for separation from older assignments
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
def inspections (h g : Perm X) : Finset (Perm X) :=
  insert g (univ.image (fun z : Bool × Bool × Bool =>
    if z.1 then oriented h z.2.1 z.2.2 * g else oriented h z.2.1 z.2.2))

theorem inspectionSize (h g : Perm X) : (inspections h g).card ≤ 9 := by
  have e : (univ : Finset (Bool × Bool × Bool)).card = 8 := by simp
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans e.le))

theorem inspect (h g : Perm X) (s d : Bool) :
    oriented h s d ∈ inspections h g ∧ oriented h s d * g ∈ inspections h g := by
  exact ⟨mem_insert_of_mem (mem_image.mpr ⟨(false,s,d),mem_univ _,rfl⟩),
    mem_insert_of_mem (mem_image.mpr ⟨(true,s,d),mem_univ _,rfl⟩)⟩

def TouchedOld (F : Ω → Bool → Perm X) (w : Ω) (h g : Perm X) (m : Mask X)
    (i : Bool) (x : X) :=
  x ∉ m i ∧ ∃ f ∈ inspections h g, ∃ y ∈ m i, jump F i f w x = y

def Reused (m : Mask X) (i : Bool) (x y : X) := y ∉ m i ∧ y ≠ x ∧ y ∈ used m

theorem guardFromTests (old : ¬ TouchedOld F w h g m i x)
    (out : ¬ Reused m i x (jump F i g w x)) :
    Guarded (jump F i h w) m i x (jump F i g w x) := by
  constructor
  · exact fun hx hy => old ⟨hx,g,mem_insert_self _ _,_,hy,rfl⟩
  · intro hx u hu y hy near
    obtain ⟨s,d,e⟩ := near
    rw [←orientLift] at e
    rcases mem_insert.mp hu with eq|eq
    · subst u
      exact old ⟨hx,_,(inspect h g s d).1,y,hy,e⟩
    rw [mem_singleton.mp eq,←Perm.mul_apply,←jumpMul] at e
    exact old ⟨hx,_,(inspect h g s d).2,y,hy,e⟩
  exact fun hy ne e => out ⟨hy,ne,(mem_insert.mp e).resolve_left ne⟩

end Ten.Inspection
end

/-!
## Price of touching an old assignment or landing on an earlier label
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
theorem Fresh.touchCost (a : Fresh p F T c) (hc : 0 ≤ c)
    (room : width m + 2 ≤ T) (h g : Perm X) (i : Bool) (x : X) (w : Ω) :
    Bounds p (cell F m w) (9*(T:ℝ)*c) (fun v => TouchedOld F v h g m i x) := by
  by_cases free : x ∉ m i
  · have le : ((m i).erase x).card ≤ T := by
      have e := colourWidth m i
      exact card_le_card (erase_subset _ _) |>.trans (by omega)
    let Q (f : Perm X) (v : Ω) := ∃ y ∈ m i, y ≠ x ∧ jump F i f v x = y
    have cost := Bounds.union (p:=p) (inspections h g) Q
      (fun f _ => a.offList room free f (m i) w)
      (A:=fun v => TouchedOld F v h g m i x) (by
        rintro v _ ⟨_,f,hf,y,hy,e⟩
        exact ⟨f,hf,y,hy,fun eq => free (eq ▸ hy),e⟩)
    apply cost.raise
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast inspectionSize h g)
      (Nat.cast_le.mpr le) (by positivity) (by positivity)) hc
  exact (Bounds.empty _ _ _ (fun _ _ e => free e.1)).raise (by positivity)

theorem Fresh.reuseCost (a : Fresh p F T c) (hc : 0 ≤ c)
    (room : width m + 2 ≤ T) (g : Perm X) (i : Bool) (x : X) (w : Ω) :
    Bounds p (cell F m w) ((T:ℝ)*c) (fun v => Reused m i x (jump F i g v x)) := by
  let S := (used m \ m i).erase x
  have le : S.card ≤ T := (card_le_card (erase_subset _ _)).trans
    ((card_le_card sdiff_subset).trans ((cardUsed m).trans (by omega)))
  have each (y) (hy : y ∈ S) : Bounds p (cell F m w) c (fun v => jump F i g v x = y) := by
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    refine (a.land room (mem_sdiff.mp h).2 ne.symm g⁻¹ w).restrict ?_
    intro v _ eq
    rw [jumpBack,←eq,Perm.inv_def,Equiv.symm_apply_apply]
  refine (Bounds.union S (fun y v => jump F i g v x = y) each ?_).raise
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hc)
  rintro v _ ⟨free,ne,used⟩
  exact ⟨_,mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨used,free⟩⟩,rfl⟩

end Ten.Inspection
end

/-!
## Uniform bound for exclusions during an entire expanded walk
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
theorem Fresh.oneGuard (a : Fresh p F T c) (hc : 0 ≤ c)
    (room : width m + 2 ≤ T) (h g : Perm X) (i : Bool) (x : X) (w : Ω) :
    Bounds p (cell F m w) (10*(T:ℝ)*c)
      (fun v => ¬Guarded (jump F i h v) m i x (jump F i g v x)) := by
  rw [show 10*(T:ℝ)*c=9*(T:ℝ)*c+T*c by ring]
  refine (a.touchCost hc room h g i x w).add (a.reuseCost hc room g i x w) ?_
  intro v _ ne
  by_contra! no
  exact ne (guardFromTests no.1 no.2)

theorem Fresh.guardCost (a : Fresh p F T c) (hc : 0 ≤ c)
    (room : width m + 2*l.length ≤ T) (h : Perm X) (x : X) (w : Ω) :
    Bounds p (cell F m w) (l.length*(10*(T:ℝ)*c))
      (fun v => ¬GuardedPath F v h m x l) := by
  induction l generalizing m x w with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,zero_mul]
    exact Bounds.empty _ _ _ (by simp [GuardedPath])
  | cons u l ih =>
    obtain ⟨j,g⟩ := u
    rw [List.length_cons] at room ⊢
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    have b := boundAfter (F:=F) (m:=m) (p:=p) (c:=l.length*(10*(T:ℝ)*c)) j g x w
      (fun n y v => ¬GuardedPath F v h n y l)
      (fun v _ => ih (nextRoom room _ _ _) _ v)
    refine (a.oneGuard hc (by omega) h g j x w).add b ?_
    intro v _ bad
    rw [GuardedPath] at bad
    by_contra! no
    exact bad ⟨no.1,not_not.mp no.2⟩

end Ten.Inspection
end

#print axioms Ten.Inspection.inspectionSize
#print axioms Ten.Inspection.inspect
#print axioms Ten.Inspection.guardFromTests
#print axioms Ten.Inspection.Fresh.touchCost
#print axioms Ten.Inspection.Fresh.reuseCost
#print axioms Ten.Inspection.Fresh.oneGuard
#print axioms Ten.Inspection.Fresh.guardCost
end

section
/-!
# Small orbit probability for a fixed starting letter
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
def tinyRate (J T r K : ℕ) (c : ℝ) :=
  tourSize r K * (10*(T:ℝ)*c)
    + (tourSize r K * fee J T c)^3 + (r+1:ℝ)*(J*c)^2

omit [Fintype X] in
theorem tourNonempty (h : Perm X) (d : ℕ → Bool) (r K : ℕ) :
    tour h d r K ≠ [] :=
  List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) (tourPositive h d r K))

theorem Fresh.tiny (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (d : ℕ → Bool) (room : 2*tourSize r K ≤ T)
    (x : X) (w : Ω) :
    prob p (fun v => TinyOrbit F v h d r K x) ≤ tinyRate J T r K c := by
  let l := tour h d r K
  have e : l.length = tourSize r K := tourLength _ _ _ _
  have ht : width (blank X) + 2*l.length ≤ T := by rw [startWidth,zero_add,e];exact room
  have fit := (tourFit h2 d r K).ok
  have guard := a.guardCost hc ht h x w
  have accidents := a.faults hc h2 (show ({x} : Finset X).card ≤ 2 by simp)
    (m:=blank X) (l:=l) (by simpa only [card_singleton,mul_one] using ht) fit w 3
  have stops := a.powersOfTwo hc fit ht x w r
  let fail (v : Ω) := ¬GuardedPath F v h (blank X) x l ∨ 3 ≤ faultCount F v h (blank X) {x} l
  have either := guard.add accidents (D:=fail) (fun _ _ h => h)
  have b := either.add stops (D:=fun v => TinyOrbit F v h d r K x) (by
    intro v _ tiny
    by_cases p : fail v
    · exact .inl p
    unfold fail at p
    push Not at p
    exact .inr (tiny.loopPair h2 p.1 (by change faultCount F v h (blank X) {x} l ≤ 2;omega)))
  rw [blankCell] at b
  unfold tinyRate
  rw [←e]
  exact b.cost

end Ten.Inspection
end

/-!
## A nontrivial action at a previously exposed point rules out a small orbit unless there is another fault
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
def extensionRate (J T r K : ℕ) (c : ℝ) :=
  tourSize r K * (10*(T:ℝ)*c) + tourSize r K * fee J T c

theorem Fresh.tinyGiven (a : Fresh p F T c) (hc : 0 ≤ c)
    (h2 : Single J (h*h)) (d : ℕ → Bool) (room : width m + 2*tourSize r K ≤ T)
    (x : X) (w : Ω) (full : ∀ k, used m ⊆ m k) (seen : x ∈ used m)
    (matchOn : ∀ v ∈ cell F m w, Paired (relabelled F v h) m) :
    Bounds p (cell F m w) (extensionRate J T r K c) (fun v =>
      TinyOrbit F v h d r K x ∧ nested F h d v r x ≠ x) := by
  let l := tour h d r K
  have e : l.length = tourSize r K := tourLength _ _ _ _
  have ht : width m + 2*l.length ≤ T := by rw [e];exact room
  have fit := tourFit h2 d r K
  have guard := a.guardCost hc ht h x w
  have accident := a.faults hc h2 (show ({x} : Finset X).card ≤ 2 by simp)
    (m:=m) (l:=l) (by simpa only [card_singleton,mul_one] using ht) fit.ok w 1
  rw [pow_one] at accident
  unfold extensionRate
  rw [←e]
  refine guard.add accident ?_
  rintro v hv ⟨sm,ne⟩
  by_contra! good
  have z : holes m x = 0 := holesFull (fun i => insert_subset (full i seen) (full i))
  have few : (faultCount F v h m {x} l : ℤ) ≤ holes m x := by rw [z];omega
  have ok := good.1.paired (tourPowers _ _ _ _) fit (tourNonempty _ _ _ _) sm.closed full
    few (matchOn _ hv)
  exact ne (sm.secondFixed (readHistory F v m x l) ok h2)

end Ten.Inspection
end

/-!
## The number of letters in small orbits of the generated pair
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}

def minorSet {X : Type*} [Fintype X] (a b : Perm X) (K : ℕ) :=
  univ.filter fun x => ¬Wide (four a b) x K

theorem memMinor {X : Type*} [Fintype X] {a b : Perm X} {x : X} :
    x ∈ minorSet a b K ↔ ¬Wide (four a b) x K :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

def minors (w : H × H) (h : Perm (Fin n)) (d : ℕ → Bool) (r K : ℕ) :=
  minorSet (jump colours true h w) (nested colours h d w r) K

theorem minorMean (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (h2 : Single J (h*h))
    (room : 2*tourSize r K ≤ T) (d : ℕ → Bool) :
    mean (pair p q) (fun w => ((minors w h d r K).card:ℝ)) ≤
      n*tinyRate J T r K (1/((n:ℝ)-T-1)) := by
  have e : (T:ℝ)+1 < n := by exact_mod_cast ht
  have nn : 0 ≤ 1/((n:ℝ)-T-1) := one_div_nonneg.mpr (by linarith)
  have z := Markers.meanCountLe (pair p q) univ
    (fun x w => TinyOrbit colours w h d r K x)
    (fun x _ => (finePair a b ht hA).tiny nn h2 d room x (1,1))
  rw [card_univ,Fintype.card_fin] at z
  have e' (w : H × H) : minors w h d r K = univ.filter fun x => TinyOrbit colours w h d r K x := by
    ext x
    rw [minors,memMinor,mem_filter]
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  simp_rw [e']
  exact z

theorem minorLoss (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (h2 : Single J (h*h))
    (room : 2*tourSize r K ≤ T) (pos : 0 < δ) (d : ℕ → Bool) :
    prob (pair p q) (fun w => (n:ℝ)*δ < (minors w h d r K).card) ≤
      tinyRate J T r K (1/((n:ℝ)-T-1))/δ := by
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have z := upperTail _ (fun w => Nat.cast_nonneg _) (minorMean a b ht hA h2 room d)
    (mul_pos nn pos)
  rwa [mul_div_mul_left _ _ nn.ne'] at z

end Ten.Inspection
end

#print axioms Ten.Inspection.tourNonempty
#print axioms Ten.Inspection.Fresh.tiny
#print axioms Ten.Inspection.Fresh.tinyGiven
#print axioms Ten.Inspection.minorMean
#print axioms Ten.Inspection.minorLoss
end
