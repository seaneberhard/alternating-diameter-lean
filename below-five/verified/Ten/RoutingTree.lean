import Ten.TreeRecursion
import Mathlib.Data.Finset.Preimage

section
/-!
# One outcome obeying two bounds simultaneously
-/
 
open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I : Type*} [Fintype I] {p : Law I} {f g : I → ℝ} {R D : ℝ}

theorem someSample (p : Law I) : ∃ i, p.w i ≠ 0 := by
  by_contra! h
  have t := p.total
  simp [h] at t

theorem meanChoice (p : Law I) (f : I → ℝ) : ∃ i, p.w i ≠ 0 ∧ f i ≤ mean p f := by
  obtain ⟨i,hi⟩ := someSample p
  have a : (univ.filter fun k => p.w k ≠ 0).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,le⟩ := exists_min_image _ f a
  exact ⟨j,(mem_filter.mp hj).2,(Markers.meanConst p (f j)).symm.trans_le
    (meanOn p fun k hk => le k (mem_filter.mpr ⟨mem_univ _,hk⟩))⟩

theorem zeroSample (nn : ∀ i, 0 ≤ f i) (h : mean p f ≤ 0) {i : I} (hi : p.w i ≠ 0) :
    f i ≤ 0 := by
  have w : p.w i*f i ≤ mean p f :=
    single_le_sum (f:=fun j => p.w j*f j) (fun j _ => mul_nonneg (p.nn j) (nn j)) (mem_univ i)
  exact nonpos_of_mul_nonpos_right (w.trans h) ((p.nn i).lt_of_ne hi.symm)

theorem selectTwo (nf : ∀ i, 0 ≤ f i) (ng : ∀ i, 0 ≤ g i)
    (hf : mean p f ≤ R) (hg : mean p g ≤ D) :
    ∃ i, p.w i ≠ 0 ∧ f i ≤ 2*R ∧ g i ≤ 2*D := by
  have rf := (meanLower p nf).trans hf
  have rg := (meanLower p ng).trans hg
  rcases rf.eq_or_lt with e|r
  · obtain ⟨i,hi,h⟩ := meanChoice p g
    exact ⟨i,hi,(zeroSample nf (hf.trans e.ge) hi).trans (by linarith),h.trans (by linarith)⟩
  rcases rg.eq_or_lt with e|d
  · obtain ⟨i,hi,h⟩ := meanChoice p f
    exact ⟨i,hi,h.trans (by linarith),(zeroSample ng (hg.trans e.ge) hi).trans (by linarith)⟩
  obtain ⟨i,hi,h⟩ := meanChoice p (fun j => D*f j + R*g j)
  rw [meanAdd,Markers.meanScale,Markers.meanScale] at h
  have k := h.trans (add_le_add (mul_le_mul_of_nonneg_left hf rg) (mul_le_mul_of_nonneg_left hg rf))
  refine ⟨i,hi,le_of_mul_le_mul_left ?_ d,le_of_mul_le_mul_left ?_ r⟩
  · linarith only [k,mul_nonneg rf (ng i)]
  · linarith only [k,mul_nonneg rg (nf i)]

end Ten.Passage
end

/-!
## Recording only the prescribed images at erroneous positions
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

def bad (g : H) (x y : Fin t → Fin n) :=
  univ.filter fun i => g.val (x i) ≠ y i

theorem badCount (g : H) (x y : Fin t → Fin n) :
    ((bad g x y).card:ℝ) = mistakes univ x y g := by
  unfold bad mistakes
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  unfold chance
  split_ifs <;> rfl

def patchCode (m : ℕ) (a : Fin n) (S : Finset (Fin t)) (y : Fin t → Fin n) : Fin m → Fin n :=
  fun j => if h : j.val < S.card then y (number S ⟨j.val,h⟩) else a

theorem patchRead {a : Fin n} {S : Finset (Fin t)} {y z : Fin t → Fin n}
    (l : S.card ≤ m) (e : patchCode m a S y = patchCode m a S z)
    {i : Fin t} (h : i ∈ S) : y i = z i := by
  obtain ⟨j,rfl⟩ := numberCovers h
  have k := congrFun e ⟨j.val,j.isLt.trans_le l⟩
  simpa only [patchCode,dite_eq_left j.isLt,Fin.eta] using k

def coding (m : ℕ) (a : Fin n) (g : H) (x y : Fin t → Fin n) :=
  (bad g x y,patchCode m a (bad g x y) y)

theorem decode {a : Fin n} {x y z : Fin t → Fin n}
    (l : (bad g x y).card ≤ m) (e : coding m a g x y = coding m a g x z) :
    y = z := by
  obtain ⟨s,w⟩ := Prod.mk.inj e
  rw [← s] at w
  funext i
  by_cases h : i ∈ bad g x y
  · exact patchRead l w h
  have k : i ∉ bad g x z := s ▸ h
  simp only [bad,mem_filter,mem_univ,true_and,ne_eq,not_not] at h k
  exact h.symm.trans k

theorem Paid.select {b : Bill} (h : Paid ρ ξ U S x y p b) :
    ∃ g : H, p.w g ≠ 0 ∧ (ρ.gauge ξ).dist g ^ 2 ≤ 2*b.rad^2 ∧
      Ten.Passage.mistakes S x y g ≤ 2*b.err :=
  selectTwo (f:=fun g => (ρ.gauge ξ).dist g ^ 2)
    (fun _ => sq_nonneg _) (mistakesNN S x y) h.rms h.mistakes

end Ten.Passage
end

#print axioms Ten.Passage.meanChoice
#print axioms Ten.Passage.zeroSample
#print axioms Ten.Passage.selectTwo
#print axioms Ten.Passage.badCount
#print axioms Ten.Passage.patchRead
#print axioms Ten.Passage.decode
#print axioms Ten.Passage.Paid.select
end

section
/-!
# Counting distinct permutations with a specified number of wrong positions
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

def tuple (y : Fin t ↪ ↥U) (i : Fin t) : Fin n := (y i).val

theorem tupleOK (y : Fin t ↪ ↥U) : Slots U univ (tuple y) :=
  ⟨fun i _ => (y i).property,fun _ _ _ _ e => y.injective (Subtype.ext e)⟩

theorem countRoutes {x : Fin t → Fin n} {P : Finset H} (hn : 0 < n)
    (h : ∀ y : Fin t ↪ ↥U, ∃ g : ↥P, (bad g.val x (tuple y)).card ≤ m) :
    U.card.descFactorial t ≤ P.card * (2^t*n^m) := by
  choose a ha using h
  let f := fun y => (a y,coding m ⟨0,hn⟩ (a y).val x (tuple y))
  have inj : Function.Injective f := by
    intro y z eq
    obtain ⟨g,k⟩ := Prod.mk.inj eq
    rw [← g] at k
    have d := decode (ha y) k
    exact Function.Embedding.ext fun i => Subtype.ext (congrFun d i)
  have b := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_finset,Fintype.card_fin,Fintype.card_coe] using b

def smallBall (ρ : Acting H E) (ξ : E) (C : ℝ) :=
  univ.filter fun g : H => (ρ.gauge ξ).dist g ^ 2 ≤ C

theorem Handles.volume {x : Fin t → Fin n} (h : Handles (Fin t) ρ ξ U M r b)
    (hn : 0 < n) (fits : t ≤ r) (start : Slots U univ x)
    (e : 2*b.t.err ≤ m) (p : 2*b.t.rad^2 ≤ C) :
    U.card.descFactorial t ≤ (smallBall ρ ξ C).card * (2^t*n^m) := by
  apply countRoutes (x := x) hn
  intro y
  obtain ⟨p',hp,_⟩ := h.anyPair (by simpa using fits) start (tupleOK y)
  obtain ⟨g,_,price,err⟩ := hp.select
  refine ⟨⟨g,mem_filter.mpr ⟨mem_univ _,price.trans p⟩⟩,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  exact (badCount g x (tuple y)).trans_le (err.trans e)

end Ten.Passage
end

/-!
## The finite ball bound for any routing tree
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

variable {q : Scale} {ℓ i j : ℕ} {A : ℕ → Finset (Fin n)} {p : Shape}

theorem Ladder.volume (h : Ladder (Fin t) ρ ξ q A ℓ R)
    (hn : 0 < n) (size : p.size ≤ q.count) (depth : p.depth ≤ q.steps)
    (turns : p.turns ≤ ℓ) (fits : t ≤ q.slots p.size) (space : t ≤ (A 0).card)
    (e : 2*(p.depth*q.loss*p.ew.t) ≤ m)
    (w : 2*(2*R*(p.rw q.rate).t)^2 ≤ C) :
    (A 0).card.descFactorial t ≤ (smallBall ρ ξ C).card * (2^t*n^m) := by
  obtain ⟨x,hx⟩ := fitSlots (S:=univ) (M:=A 0) (fun _ : Fin t => ⟨0,hn⟩)
    (by simpa using space)
  exact (h.root size depth turns).volume hn fits hx e w

theorem Ladder.many (h : Ladder (Fin t) ρ ξ q A ℓ R)
    (hn : 0 < n) (size : p.size ≤ q.count) (depth : p.depth ≤ q.steps)
    (turns : p.turns ≤ ℓ) (fits : t ≤ q.slots p.size) (space : t ≤ (A 0).card)
    (e : 2*(p.depth*q.loss*p.ew.t) ≤ m)
    (w : 2*(2*R*(p.rw q.rate).t)^2 ≤ C)
    (enough : K*(2^t*n^m) ≤ ((A 0).card+1-t)^t) :
    ∃ B : Finset H, K ≤ B.card ∧ ∀ g ∈ B, (ρ.gauge ξ).dist g ^ 2 ≤ C := by
  have le := enough.trans ((Nat.pow_sub_le_descFactorial ..).trans
    (h.volume hn size depth turns fits space e w))
  exact ⟨smallBall ρ ξ C,Nat.le_of_mul_le_mul_right le (by positivity),
    fun _ a => (mem_filter.mp a).2⟩

end Ten.Passage
end

#print axioms Ten.Passage.tupleOK
#print axioms Ten.Passage.countRoutes
#print axioms Ten.Passage.Handles.volume
#print axioms Ten.Passage.Ladder.volume
#print axioms Ten.Passage.Ladder.many
end

section
/-!
# A common invariant for deleting turns in both recurrences
-/

open Ten.TreeWeights Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Passage

variable {x y z w : Four} {g c : ℝ}

structure Below (x y : Four) : Prop where
  t : x.t ≤ y.t
  h : x.h ≤ y.h
  s : x.s ≤ y.s
  a : x.a ≤ y.a

theorem Below.refl (x) : Below x x := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem Below.trans (a : Below x y) (b : Below y z) : Below x z :=
  ⟨a.t.trans b.t,a.h.trans b.h,a.s.trans b.s,a.a.trans b.a⟩

theorem Below.plus (a : Below x y) (b : Below z w) : Below (sum4 x z) (sum4 y w) :=
  ⟨add_le_add a.t b.t,add_le_add a.h b.h,add_le_add a.s b.s,add_le_add a.a b.a⟩

def left4 (c : ℝ) (x : Four) : Four := ⟨2*x.h,x.h+x.s,c*x.s,c*x.h⟩

structure Cone4 (c : ℝ) (x : Four) : Prop where
  pos : 0 ≤ x.s
  hs : x.s ≤ x.h
  as' : x.s ≤ x.a
  th : x.h ≤ x.t
  ta : x.a ≤ x.t
  amax : x.a ≤ c*x.h
  tmax : x.t ≤ 2*x.h

theorem Cone4.sum (a : Cone4 c x) (b : Cone4 c y) : Cone4 c (sum4 x y) := by
  refine ⟨add_nonneg a.pos b.pos,add_le_add a.hs b.hs,add_le_add a.as' b.as',
    add_le_add a.th b.th,add_le_add a.ta b.ta,?_,?_⟩
  · dsimp only [sum4]
    rw [mul_add]
    exact add_le_add a.amax b.amax
  · dsimp only [sum4]
    rw [mul_add]
    exact add_le_add a.tmax b.tmax

theorem Cone4.left (a : Cone4 c x) (hc : 1 ≤ c) (lc : c ≤ 2) :
    Cone4 c (left4 c x) := by
  have cp : 0 ≤ c := le_trans zero_le_one hc
  have hp := a.pos.trans a.hs
  have ls := mul_le_mul_of_nonneg_right lc a.pos
  have lh := mul_le_mul_of_nonneg_right lc hp
  refine ⟨mul_nonneg cp a.pos,?_,mul_le_mul_of_nonneg_left a.hs cp,?_,lh,
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a.pos) cp,?_⟩
  all_goals dsimp only [left4]; linarith only [a.hs,a.pos,ls]

theorem Cone4.right (a : Cone4 c x) (hc : 1 ≤ c) (hg : 1 ≤ g) :
    Cone4 c (turnR g x) := by
  have gp : 0 ≤ g := le_trans zero_le_one hg
  have le := mul_le_mul_of_nonneg_left a.ta gp
  have ap := mul_nonneg gp (a.pos.trans a.as')
  have tp := ap.trans le
  exact ⟨ap,le,le_rfl,le_rfl,le,le.trans (le_mul_of_one_le_left tp hc),
    le_mul_of_one_le_left tp (by norm_num)⟩

theorem Cone4.underLeft (a : Cone4 c x) (hc : 1 ≤ c) : Below x (left4 c x) :=
  ⟨a.tmax,le_add_of_nonneg_right a.pos,le_mul_of_one_le_left a.pos hc,a.amax⟩

theorem Cone4.underRight (a : Cone4 c x) (hg : 1 ≤ g) : Below x (turnR g x) := by
  have r := le_mul_of_one_le_left (a.pos.trans a.as') hg
  have s := le_mul_of_one_le_left ((a.pos.trans a.as').trans a.ta) hg
  exact ⟨s,a.th.trans s,a.as'.trans r,r⟩

end Ten.Passage
end

/-!
## Bounding the cost of a contracted branch by that of the original
-/

open Ten.TreeWeights Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Passage

variable {x y z w : Four} {g c : ℝ}

structure Test4 where
  c : ℝ
  g : ℝ
  v : Four
  lo : 1 ≤ c
  hi : c ≤ 2
  slow : 1 ≤ g
  cone : Cone4 c v

namespace Test4

variable (u : Test4)

def cost (p : Shape) := p.fold4 (left4 u.c) u.g u.v
def pathCost := path (left4 u.c) u.g u.v

theorem valid (p : Shape) : Cone4 u.c (u.cost p) := by
  induction p with
  | tip => exact u.cone
  | fork l r il ir => exact (il.left u.lo u.hi).sum (ir.right u.lo u.slow)

theorem monoL (a : Below x y) : Below (left4 u.c x) (left4 u.c y) := by
  have h := zero_le_one.trans u.lo
  exact ⟨mul_le_mul_of_nonneg_left a.h (by norm_num),add_le_add a.h a.s,
    mul_le_mul_of_nonneg_left a.s h,mul_le_mul_of_nonneg_left a.h h⟩

theorem monoR (a : Below x y) : Below (turnR u.g x) (turnR u.g y) := by
  have h := zero_le_one.trans u.slow
  have h₁ := mul_le_mul_of_nonneg_left a.t h
  have h₂ := mul_le_mul_of_nonneg_left a.a h
  exact ⟨h₁,h₁,h₂,h₂⟩

theorem pruneL {p : Shape} (a : Below (u.cost p) y) :
    Below (u.cost p) (left4 u.c y) :=
  ((u.valid p).underLeft u.lo).trans (u.monoL a)

theorem pruneR {p : Shape} (a : Below (u.cost p) y) :
    Below (u.cost p) (turnR u.g y) :=
  ((u.valid p).underRight u.slow).trans (u.monoR a)

theorem retain {p q : Shape} (a : Below (u.cost p) x) (b : Below (u.cost q) y) :
    Below (u.cost (.fork p q)) (sum4 (left4 u.c x) (turnR u.g y)) :=
  (u.monoL a).plus (u.monoR b)

def rad (g : ℝ) (e : 1 ≤ g) : Test4 where
  c := d
  g := g
  v := radiusRun 1 0
  lo := d_ge
  hi := by nlinarith [d2]
  slow := e
  cone := by
    have h : d ≤ 2 := by nlinarith [d2]
    constructor <;> simp only [radiusRun,Nat.zero_add,f_zero,f_one,pow_zero] <;>
      linarith only [h,d_ge]

def err : Test4 where
  c := 1
  g := 1
  v := errorRun 1 0
  lo := le_rfl
  hi := by norm_num
  slow := le_rfl
  cone := by constructor <;> norm_num [errorRun]

theorem leftError : left4 1 = errorL := by
  funext v
  simp [left4,errorL]

theorem radCost (e : 1 ≤ g) (p) : (rad g e).cost p = p.rw g := rfl

theorem errCost (p) : err.cost p = p.ew := by
  simp only [cost,err,leftError,Shape.ew]

theorem radPath (e : 1 ≤ g) (w) : ((rad g e).pathCost w).t = weight f g w :=
  path_radius g w

theorem errPath (w) : (err.pathCost w).t = 2 * weight bErr 1 w := by
  simp only [pathCost,err,leftError,path_error]

end Test4

end Ten.Passage
end

#print axioms Ten.Passage.Cone4.left
#print axioms Ten.Passage.Cone4.right
#print axioms Ten.Passage.Cone4.underLeft
#print axioms Ten.Passage.Cone4.underRight
#print axioms Ten.Passage.Test4.valid
#print axioms Ten.Passage.Test4.pruneL
#print axioms Ten.Passage.Test4.pruneR
#print axioms Ten.Passage.Test4.retain
#print axioms Ten.Passage.Test4.radPath
#print axioms Ten.Passage.Test4.errPath
end

section
/-!
# Splitting a family of strings into the two branches
-/

open Ten.TreeWeights Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Passage

variable {x y z w : Four} {g c : ℝ}

namespace Book

variable {S T : Finset (List ℕ)} {h k m : ℕ} {v : List ℕ}

def span : List ℕ → ℕ
  | [] => 0
  | j::js => j+1+span js

def more : List ℕ → List ℕ
  | [] => []
  | j::js => (j+1)::js

theorem moreInj : Function.Injective more := by
  intro x y e
  cases x <;> cases y <;> simp_all [more]

theorem zeroInj : Function.Injective (List.cons (0:ℕ)) := fun _ _ h =>
  (List.cons.inj h).2

def L (S : Finset (List ℕ)) := S.preimage more moreInj.injOn
def R (S : Finset (List ℕ)) := S.preimage (List.cons 0) zeroInj.injOn

theorem memL : v ∈ L S ↔ more v ∈ S := mem_preimage
theorem memR : v ∈ R S ↔ 0 :: v ∈ S := mem_preimage

theorem partition (S) : S = (L S).image more ∪ (R S).image (List.cons 0) := by
  ext v
  rw [mem_union,mem_image,mem_image]
  constructor
  · intro e
    match v with
    | [] => exact Or.inl ⟨[],memL.mpr e,rfl⟩
    | 0::js => exact Or.inr ⟨js,memR.mpr e,rfl⟩
    | (j+1)::js => exact Or.inl ⟨j::js,memL.mpr e,rfl⟩
  · rintro (⟨i,h,rfl⟩ | ⟨i,h,rfl⟩)
    · exact memL.mp h
    · exact memR.mp h

theorem apart (S) : Disjoint ((L S).image more) ((R S).image (List.cons 0)) := by
  refine disjoint_left.mpr ?_
  intro v e f
  obtain ⟨j,_,rfl⟩ := mem_image.mp e
  obtain ⟨i,_,eq⟩ := mem_image.mp f
  cases j <;> simp [more] at eq

theorem count (S) : S.card = (L S).card + (R S).card := by
  conv => lhs; rw [partition S]
  rw [card_union_of_disjoint (apart S),card_image_of_injective _ moreInj,
    card_image_of_injective _ zeroInj]

structure Allowed (S : Finset (List ℕ)) (k h : ℕ) : Prop where
  levels : ∀ v ∈ S, v.length = k
  length : ∀ v ∈ S, span v ≤ h

theorem Allowed.right (a : Allowed S (k+1) (h+1)) : Allowed (R S) k h := by
  constructor
  · intro v e
    exact Nat.succ.inj (a.levels _ (memR.mp e))
  · intro v e
    have w := a.length _ (memR.mp e)
    rw [span] at w
    omega

theorem Allowed.noLeftNil (a : Allowed S (k+1) h) : [] ∉ L S := by
  intro e
  have w := a.levels _ (memL.mp e)
  simp [more] at w

theorem Allowed.left (a : Allowed S (k+1) (h+1)) : Allowed (L S) (k+1) h := by
  constructor
  · intro v e
    have w := a.levels _ (memL.mp e)
    cases v <;> simpa only [more,List.length_cons] using w
  · intro v e
    have w := a.length _ (memL.mp e)
    cases v with
    | nil => exact False.elim (a.noLeftNil e)
    | cons i v =>
      rw [more,span] at w
      rw [span]
      omega

end Book

end Ten.Passage
end

/-!
## Summing the four path coordinates over a set of strings
-/

open Ten.TreeWeights Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Passage

variable {x y z w : Four} {g c : ℝ}

namespace Book

variable {S T : Finset (List ℕ)} {h k m : ℕ} {v : List ℕ}

def total (S : Finset (List ℕ)) (F : List ℕ → Four) : Four :=
  ⟨∑ j ∈ S, (F j).t,∑ j ∈ S, (F j).h,∑ j ∈ S, (F j).s,∑ j ∈ S, (F j).a⟩

def sumCost (u : Test4) (S : Finset (List ℕ)) := total S u.pathCost

theorem totalCongr {F G : List ℕ → Four} (e : ∀ j ∈ S, F j = G j) :
    total S F = total S G := by
  unfold total
  simp only [Four.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> exact sum_congr rfl fun j h => by rw [e j h]

theorem totalSplit (S : Finset (List ℕ)) (F : List ℕ → Four) :
    total S F = sum4 (total (L S) (fun j => F (more j))) (total (R S) (fun j => F (0::j))) := by
  conv => lhs; rw [partition S]
  simp only [total,sum_union (apart S),sum_image moreInj.injOn,sum_image zeroInj.injOn,sum4]

theorem totalL (S) (F : List ℕ → Four) (c) :
    total S (fun j => left4 c (F j)) = left4 c (total S F) := by
  simp only [total,left4,mul_sum,sum_add_distrib]

theorem totalR (S) (F : List ℕ → Four) (g) :
    total S (fun j => turnR g (F j)) = turnR g (total S F) := by
  simp only [total,turnR,mul_sum]

theorem sumCostSplit (a : Allowed S (k+1) h) (u : Test4) :
    sumCost u S = sum4 (left4 u.c (sumCost u (L S))) (turnR u.g (sumCost u (R S))) := by
  unfold sumCost
  rw [totalSplit S,← totalL,← totalR]
  refine congrArg₂ sum4 (totalCongr ?_) (totalCongr ?_)
  · intro v hv
    cases v with
    | nil => exact False.elim (a.noLeftNil hv)
    | cons j js => rfl
  · intro v _
    rfl

theorem sumCostL (a : Allowed S (k+1) h) (e : R S = ∅) (u : Test4) :
    sumCost u S = left4 u.c (sumCost u (L S)) := by
  rw [sumCostSplit a,e]
  simp [sumCost,total,sum4,turnR]

theorem sumCostR (a : Allowed S (k+1) h) (e : L S = ∅) (u : Test4) :
    sumCost u S = turnR u.g (sumCost u (R S)) := by
  rw [sumCostSplit a,e]
  simp [sumCost,total,sum4,left4]

end Book

end Ten.Passage
end

#print axioms Ten.Passage.Book.partition
#print axioms Ten.Passage.Book.apart
#print axioms Ten.Passage.Book.count
#print axioms Ten.Passage.Book.Allowed.right
#print axioms Ten.Passage.Book.Allowed.left
#print axioms Ten.Passage.Book.totalSplit
#print axioms Ten.Passage.Book.sumCostSplit
#print axioms Ten.Passage.Book.sumCostL
#print axioms Ten.Passage.Book.sumCostR
end

section
/-!
# Contracting unary vertices of the prefix tree
-/

open Ten.TreeWeights Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Passage

variable {x y z w : Four} {g c : ℝ}

namespace Book

variable {S T : Finset (List ℕ)} {h k m : ℕ} {v : List ℕ}

structure Fits (p : Shape) (S : Finset (List ℕ)) (k h : ℕ) : Prop where
  size : p.size = S.card
  depth : p.depth ≤ h
  turns : p.turns ≤ k
  bound : ∀ u : Test4, Below (u.cost p) (sumCost u S)

theorem justNil (a : Allowed S 0 h) (e : S.Nonempty) : S = {[]} := by
  have b (v) (f : v ∈ S) := List.length_eq_zero_iff.mp (a.levels _ f)
  obtain ⟨v,hv⟩ := e
  ext i
  rw [mem_singleton]
  exact ⟨b i,fun he => he.symm ▸ (b v hv ▸ hv : [] ∈ S)⟩

theorem nilFits (a : Allowed S 0 h) (e : S.Nonempty) : Fits .tip S 0 h := by
  rw [justNil a e]
  refine ⟨by simp [Shape.size],Nat.zero_le _,le_rfl,?_⟩
  intro u
  simpa [sumCost,total,Test4.pathCost,path,Test4.cost,Shape.fold4] using Below.refl u.v

theorem spanPos (a : Allowed S (k+1) h) (e : S.Nonempty) : 0 < h := by
  obtain ⟨v,b⟩ := e
  have l := a.levels _ b
  have c := a.length _ b
  cases v with
  | nil => simp at l
  | cons j w => rw [span] at c; omega

theorem build (a : Allowed S k h) (e : S.Nonempty) : ∃ p, Fits p S k h := by
  induction h generalizing S k with
  | zero =>
    cases k with
    | zero => exact ⟨_,nilFits a e⟩
    | succ k => exact False.elim ((spanPos a e).false)
  | succ h ih =>
    cases k with
    | zero => exact ⟨_,nilFits a e⟩
    | succ k =>
      have hs := count S
      have ne := card_pos.mpr e
      rcases eq_empty_or_nonempty (L S) with el|nl
      · rw [el,card_empty,zero_add] at hs
        obtain ⟨q,hq⟩ := ih a.right (card_pos.mp (ne.trans_eq hs))
        refine ⟨q,hq.size.trans hs.symm,hq.depth.trans (Nat.le_succ _),
          hq.turns.trans (Nat.le_succ _),?_⟩
        intro u
        rw [sumCostR a el]
        exact u.pruneR (hq.bound u)
      obtain ⟨p,hp⟩ := ih a.left nl
      rcases eq_empty_or_nonempty (R S) with er|nr
      · rw [er,card_empty,add_zero] at hs
        refine ⟨p,hp.size.trans hs.symm,hp.depth.trans (Nat.le_succ _),hp.turns,?_⟩
        intro u
        rw [sumCostL a er]
        exact u.pruneL (hp.bound u)
      obtain ⟨q,hq⟩ := ih a.right nr
      refine ⟨.fork p q,?_,?_,?_,?_⟩
      · rw [Shape.size,hp.size,hq.size,← hs]
      · exact Nat.succ_le_succ (max_le hp.depth hq.depth)
      · exact max_le hp.turns (Nat.succ_le_succ hq.turns)
      · intro u
        rw [sumCostSplit a]
        exact u.retain (hp.bound _) (hq.bound _)

end Book

end Ten.Passage
end

/-!
## Radius and error bounds from an arbitrary finite family of runs
-/

open Ten.TreeWeights Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Passage

variable {x y z w : Four} {g c : ℝ}

namespace Book

variable {S T : Finset (List ℕ)} {h k m : ℕ} {v : List ℕ}

theorem Fits.rad {p} (a : Fits p S k h) (hg : 1 ≤ g) :
    (p.rw g).t ≤ ∑ j ∈ S, weight f g j := by
  have e := (a.bound (Test4.rad _ hg)).t
  simpa only [Test4.radCost,sumCost,total,Test4.radPath] using e

theorem Fits.errors {p} (a : Fits p S k h) :
    p.ew.t ≤ 2 * ∑ j ∈ S, weight bErr 1 j := by
  have e := (a.bound Test4.err).t
  simpa only [Test4.errCost,sumCost,total,Test4.errPath,mul_sum] using e

theorem chooseTree {A B : ℝ} (a : Allowed S k h) (hg : 1 ≤ g)
    (count : m ≤ S.card) (pos : 0 < m)
    (rad : ∀ j ∈ S, weight f g j ≤ A)
    (err : ∀ j ∈ S, weight bErr 1 j ≤ B) :
    ∃ p : Shape, p.size = m ∧ p.turns ≤ k ∧ p.depth ≤ h ∧
      (p.rw g).t ≤ m*A ∧ p.ew.t ≤ 2*(m*B) := by
  obtain ⟨T,sub,size⟩ := le_card_iff_exists_subset_card.mp count
  have ok : Allowed T k h :=
    ⟨fun j h => a.levels j (sub h),fun j h => a.length j (sub h)⟩
  obtain ⟨p,hp⟩ := build ok (card_pos.mp (size.symm ▸ pos))
  refine ⟨p,hp.size.trans size,hp.turns,hp.depth,(hp.rad hg).trans ?_,hp.errors.trans ?_⟩
  · refine (sum_le_sum (s:=T) fun j hj => rad j (sub hj)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,size]
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (sum_le_sum (s:=T) fun j hj => err j (sub hj)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,size]

end Book

end Ten.Passage
end

#print axioms Ten.Passage.Book.justNil
#print axioms Ten.Passage.Book.nilFits
#print axioms Ten.Passage.Book.spanPos
#print axioms Ten.Passage.Book.build
#print axioms Ten.Passage.Book.Fits.rad
#print axioms Ten.Passage.Book.Fits.errors
#print axioms Ten.Passage.Book.chooseTree
end
