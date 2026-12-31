import Ten.RoutingTree
import Ten.TraceMono
import Ten.ConjugationCost
import Ten.TraceOrCycles
import Ten.RetainedCollisions
import Ten.Multiscale

section
/-!
# The volume conclusion directly from a collection of sufficiently cheap strings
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

structure Supply (q : Scale) (ℓ : ℕ) (W D : ℝ) : Prop where
  rate : 1 ≤ q.rate
  count : 0 < q.count
  family : ∃ S : Finset (List ℕ), Book.Allowed S ℓ q.steps ∧ q.count ≤ S.card ∧
    (∀ j ∈ S, weight f q.rate j ≤ W) ∧ (∀ j ∈ S, weight bErr 1 j ≤ D)

theorem Supply.tree (a : Supply q ℓ W D) :
    ∃ p : Shape, p.size = q.count ∧ p.turns ≤ ℓ ∧ p.depth ≤ q.steps ∧
      (p.rw q.rate).t ≤ q.count*W ∧ p.ew.t ≤ 2*(q.count*D) := by
  obtain ⟨S,s,h,l,r⟩ := a.family
  exact Book.chooseTree s a.rate h a.count l r

theorem Ladder.book (h : Ladder (Fin t) ρ ξ q A ℓ R)
    (a : Supply q ℓ W D)
    (hn : 0 < n) (fits : t ≤ q.slots q.count) (space : t ≤ (A 0).card)
    (e : 4*q.steps*q.loss*q.count*D ≤ m)
    (w : 8*(R*q.count*W)^2 ≤ C)
    (enough : K*(2^t*n^m) ≤ ((A 0).card+1-t)^t) :
    ∃ B : Finset H, K ≤ B.card ∧ ∀ g ∈ B, (ρ.gauge ξ).dist g ^ 2 ≤ C := by
  obtain ⟨p,sz,tr,dp,rd,er⟩ := a.tree
  refine h.many hn sz.le dp tr (sz.symm ▸ fits) space ?_ ?_ enough
  · have ep : 0 ≤ p.ew.t := (Nat.cast_nonneg _).trans p.errorFloor.t
    have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr dp) q.loss0
    have r := mul_le_mul d er ep (mul_nonneg (Nat.cast_nonneg _) q.loss0)
    linarith only [r,e]
  · have s := (p.radiusPos q.rate0).t
    have rr := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h.radius
    have r := pow_le_pow_left₀ (mul_nonneg rr s) (mul_le_mul_of_nonneg_left rd rr) 2
    linarith only [r,w]

end Ten.Passage
end

#print axioms Ten.Passage.Supply.tree
#print axioms Ten.Passage.Ladder.book
end

section
/-!
# Independent symbols and real additive statistics on a finite alphabet
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Twist Real
open scoped Classical
noncomputable section
namespace Ten.Passage

namespace Sample

variable {X : Type*} [Fintype X] {p : Law X} {k m n : ℕ} {u v w : X → ℝ}
    {C D F a b c δ : ℝ}

def iid (p : Law X) (k : ℕ) : Law (Fin k → X) :=
  ⟨wordWeight p.w k,word_nonneg _ p.nn k,word_sum _ p.total k⟩

def prepend (i : X) (x : Fin k → X) : Fin (k+1) → X :=
  Fin.cons (α := fun _ => X) i x

def acc (u : X → ℝ) (x : Fin k → X) := ∑ i, u (x i)

omit [Fintype X] in
theorem consAcc (u : X → ℝ) (i : X) (x : Fin k → X) :
    acc u (prepend i x) = u i + acc u x := by
  simp [acc,Fin.sum_univ_succ,prepend]

theorem step (p : Law X) (G : (Fin (k+1) → X) → ℝ) :
    mean (iid p (k+1)) G = mean p (fun i => mean (iid p k) fun x => G (prepend i x)) := by
  let e : X × (Fin k → X) ≃ (Fin (k+1) → X) := Fin.consEquiv (fun _ => X)
  have h (i : X) (x : Fin k → X) :
      (iid p (k+1)).w (e (i,x)) = p.w i * (iid p k).w x := by
    simp [iid,wordWeight,Fin.prod_univ_succ,e,Fin.consEquiv_apply]
  unfold mean
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [h,mul_sum,mul_assoc]
  rfl

theorem avgAcc (p : Law X) (u : X → ℝ) (k) :
    mean (iid p k) (acc u) = k * mean p u := by
  induction k with
  | zero => simp [mean,acc]
  | succ k ih =>
    rw [step]
    simp only [consAcc,meanAdd,Markers.meanConst,ih]
    push_cast
    ring

def dev (p : Law X) (u : X → ℝ) (x : Fin k → X) :=
  acc u x - k*mean p u

def variance (p : Law X) (u : X → ℝ) := mean p fun i => (u i - mean p u)^2

theorem zero (p : Law X) (u : X → ℝ) (k) :
    mean (iid p k) (dev p u) = 0 := by
  have e : mean (iid p k) (dev p u) =
      mean (iid p k) (acc u) - mean (iid p k) (fun _ => k*mean p u) := by
    simp only [dev,mean,mul_sub,sum_sub_distrib]
  rw [e,avgAcc,Markers.meanConst,sub_self]

theorem devEq (p : Law X) (u : X → ℝ) (i : X) (x : Fin k → X) :
    dev p u (prepend i x) = (u i - mean p u) + dev p u x := by
  unfold dev
  rw [consAcc]
  push_cast
  ring

end Sample

end Ten.Passage
end

/-!
## One second moment estimate for three simultaneous tests
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Twist Real
open scoped Classical
noncomputable section
namespace Ten.Passage

namespace Sample

variable {X : Type*} [Fintype X] {p : Law X} {k m n : ℕ} {u v w : X → ℝ}
    {C D F a b c δ : ℝ}

theorem condSq (p : Law X) (u : X → ℝ) (i : X) (k) :
    mean (iid p k) (fun x => dev p u (prepend i x) ^ 2) =
    (u i - mean p u)^2 + mean (iid p k) (fun x => dev p u x ^ 2) := by
  simp only [devEq,add_sq,meanAdd,Markers.meanConst,Markers.meanScale,zero,mul_zero,add_zero]

theorem varAcc (p : Law X) (u : X → ℝ) (k) :
    mean (iid p k) (fun x => dev p u x ^ 2) = k*variance p u := by
  induction k with
  | zero => simp [mean,dev,acc]
  | succ k ih =>
    rw [step]
    simp only [condSq,ih,meanAdd,Markers.meanConst]
    unfold variance
    push_cast
    ring

def penalty (p : Law X) (u v w : X → ℝ) (x : Fin k → X) :=
  dev p u x ^ 2 + dev p v x ^ 2 + dev p w x ^ 2

theorem penaltyPos (p : Law X) (u v w : X → ℝ) (x : Fin k → X) :
    0 ≤ penalty p u v w x := by unfold penalty; positivity

theorem penaltyAvg (p : Law X) (u v w : X → ℝ) (k) :
    mean (iid p k) (penalty p u v w) = k*(variance p u + variance p v + variance p w) := by
  unfold penalty
  simp only [meanAdd,varAcc,mul_add]

theorem side (h : 0 ≤ δ) {x : Fin k → X} (e : dev p u x ^ 2 ≤ (k*δ)^2) :
    acc u x ≤ k*(mean p u + δ) := by
  have a : 0 ≤ (k:ℝ)*δ := by positivity
  unfold dev at e
  nlinarith only [a,e]

theorem within (d : 0 ≤ δ) {x : Fin k → X} (h : penalty p u v w x ≤ (k*δ)^2) :
    acc u x ≤ k*(mean p u+δ) ∧ acc v x ≤ k*(mean p v+δ) ∧ acc w x ≤ k*(mean p w+δ) := by
  unfold penalty at h
  refine ⟨side d ?_,side d ?_,side d ?_⟩ <;>
    linarith only [h,sq_nonneg (dev p u x),sq_nonneg (dev p v x),sq_nonneg (dev p w x)]

end Sample

end Ten.Passage
end

/-!
## A counting estimate from a mass lower bound and an atom upper bound
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Twist Real
open scoped Classical
noncomputable section
namespace Ten.Passage

namespace Sample

variable {X : Type*} [Fintype X] {p : Law X} {k m n : ℕ} {u v w : X → ℝ}
    {C D F a b c δ : ℝ}

theorem mass (nn : ∀ i, 0 ≤ u i) (pos : 0 < C) (e : 2*mean p u ≤ C) :
    1/2 ≤ prob p (fun i => u i ≤ C) := by
  have h : C ≤ mean p (fun i => u i + C * chance (u i ≤ C)) := by
    apply meanLower
    intro i
    by_cases a : u i ≤ C
    · simp [chance,a,nn i]
    · simp [chance,a,le_of_not_ge a]
  rw [meanAdd,Markers.meanScale] at h
  unfold prob
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,e]

theorem cardFromMass {A : X → Prop} [DecidablePred A]
    (m : 1/2 ≤ prob p A) (e : ∀ i, A i → p.w i ≤ D) :
    1/2 ≤ ((univ.filter A).card:ℝ)*D := by
  rw [← sum_boole,sum_mul]
  refine m.trans (sum_le_sum fun i _ => ?_)
  by_cases h : A i
  · simpa [chance,h] using e i h
  · simp [chance,h]

def information (p : Law X) := fun i => log (p.w i)

theorem atom (h : ∀ i, 0 < p.w i) (x : Fin k → X) :
    (iid p k).w x = exp (acc (information p) x) := by
  simp only [acc,information,exp_sum,exp_log (h _)]
  rfl

theorem enough {A : X → Prop} [DecidablePred A]
    (m₀ : 1/2 ≤ prob p A) (e : ∀ i, A i → p.w i ≤ exp (-C))
    (h : 2*(m:ℝ) ≤ exp C) : m ≤ (univ.filter A).card := by
  have le := cardFromMass m₀ e
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at le
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only [h,le])

end Sample

end Ten.Passage
end

/-!
## Finding many strings with both additive costs controlled
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Twist Real
open scoped Classical
noncomputable section
namespace Ten.Passage

namespace Sample

variable {X : Type*} [Fintype X] {p : Law X} {k m n : ℕ} {u v w : X → ℝ}
    {C D F a b c δ : ℝ}

def fluctuation (p : Law X) (u v : X → ℝ) :=
  variance p u + variance p v + variance p (information p)

def entropy (p : Law X) := -mean p (information p)

theorem words (h : ∀ i, 0 < p.w i) (δ₀ : 0 < δ) (hk : 0 < k)
    (var : 2*fluctuation p u v ≤ k*δ^2)
    (size : 2*(m:ℝ) ≤ exp (k*(entropy p-δ))) :
    ∃ T : Finset (Fin k → X), m ≤ T.card ∧
      ∀ x ∈ T, acc u x ≤ k*(mean p u + δ) ∧ acc v x ≤ k*(mean p v + δ) := by
  let A := fun x : Fin k → X => penalty p u v (information p) x ≤ (k*δ)^2
  have bd : 1/2 ≤ prob (iid p k) A := by
    refine mass (penaltyPos p u v (information p)) (C:=(k*δ)^2) (by positivity) ?_
    rw [penaltyAvg]
    unfold fluctuation at var
    linarith only [mul_le_mul_of_nonneg_left var (Nat.cast_nonneg (α:=ℝ) k)]
  have price (x) (e : A x) : (iid p k).w x ≤ exp (-(k*(entropy p-δ))) := by
    rw [atom h,exp_le_exp]
    unfold entropy
    linarith only [(within δ₀.le e).2.2]
  refine ⟨univ.filter A,enough bd price size,?_⟩
  intro x hx
  have g := within δ₀.le (show A x from (mem_filter.mp hx).2)
  exact ⟨g.1,g.2.1⟩

end Sample

end Ten.Passage
end

/-!
## Run lengths as letters of a fixed alphabet
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Twist Real
open scoped Classical
noncomputable section
namespace Ten.Passage

namespace Sample

variable {X : Type*} [Fintype X] {p : Law X} {k m n : ℕ} {u v w : X → ℝ}
    {C D F a b c δ : ℝ}

variable {J : ℕ} {g : ℝ} {z : ℕ → ℝ}

def code (x : Fin k → Fin (J+1)) : List ℕ := List.ofFn fun i => (x i).val

theorem injective : Function.Injective (code (k:=k) (J:=J)) := by
  intro x y e
  have h := List.ofFn_injective e
  exact funext fun i => Fin.ext (congrFun h i)

theorem levels (x : Fin k → Fin (J+1)) : (code x).length = k := by simp [code]

theorem codeStep (x : Fin (k+1) → Fin (J+1)) :
    code x = (x 0).val :: code (fun i : Fin k => x i.succ) := by
  simp only [code,List.ofFn_succ]

theorem spanBound (x : Fin k → Fin (J+1)) : Book.span (code x) ≤ (J+1)*k := by
  induction k with
  | zero => simp [code,Book.span]
  | succ k ih =>
    rw [codeStep,Book.span,Nat.mul_succ,add_comm]
    exact Nat.add_le_add (ih _) (x 0).isLt

def logCost (J : ℕ) (z : ℕ → ℝ) (g : ℝ) (i : Fin (J+1)) := log (z i.val*g)

theorem weightEq (pos : ∀ j, 0 < z j) (hg : 0 < g) (x : Fin k → Fin (J+1)) :
    weight z g (code x) = exp (acc (logCost J z g) x) := by
  induction k with
  | zero => simp [code,weight,acc]
  | succ k ih =>
    rw [codeStep,weight,ih]
    unfold acc
    rw [Fin.sum_univ_succ,exp_add]
    have e : exp (logCost J z g (x 0)) = z (x 0).val*g :=
      exp_log (mul_pos (pos _) hg)
    rw [e]

theorem collection (T : Finset (Fin k → Fin (J+1))) (h : (J+1)*k ≤ n) :
    Book.Allowed (T.image code) k n := by
  constructor
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact levels x
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact (spanBound _).trans h

end Sample

end Ten.Passage
end

/-!
## A finite entropy criterion for the existence of the routing tree
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Twist Real
open scoped Classical
noncomputable section
namespace Ten.Passage

namespace Sample

variable {X : Type*} [Fintype X] {p : Law X} {k m n : ℕ} {u v w : X → ℝ}
    {C D F a b c δ : ℝ}

variable {J : ℕ} {g : ℝ} {z : ℕ → ℝ}

def radius (p : Law (Fin (J+1))) (g : ℝ) := mean p (logCost J f g)
def errors (p : Law (Fin (J+1))) := mean p (logCost J bErr 1)

def variation (p : Law (Fin (J+1))) (g : ℝ) :=
  fluctuation p (logCost J f g) (logCost J bErr 1)

theorem supply {q : Scale} {p : Law (Fin (J+1))}
    (h : ∀ i, 0 < p.w i) (rate : 1 ≤ q.rate) (pos : 0 < q.count)
    (steps : (J+1)*k ≤ q.steps) (d : 0 < δ) (hk : 0 < k)
    (var : 2*variation p q.rate ≤ k*δ^2)
    (size : 2*(q.count:ℝ) ≤ exp (k*(entropy p-δ)))
    (rad : exp (k*(radius p q.rate+δ)) ≤ C)
    (err : exp (k*(errors p+δ)) ≤ D) :
    Supply q k C D := by
  obtain ⟨T,sz,avg⟩ := words (u:=logCost J f q.rate) (v:=logCost J bErr 1) h d hk var size
  refine ⟨rate,pos,T.image code,collection T steps,?_,?_,?_⟩
  · rw [card_image_of_injective _ injective]
    exact sz
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    rw [weightEq (fun i => lt_of_lt_of_le zero_lt_one (f_ge i))
      (lt_of_lt_of_le zero_lt_one rate)]
    exact (exp_le_exp.mpr (avg x hx).1).trans rad
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    rw [weightEq (fun i => by unfold bErr; positivity) zero_lt_one]
    exact (exp_le_exp.mpr (avg x hx).2).trans err

end Sample

end Ten.Passage
end

#print axioms Ten.Passage.Sample.step
#print axioms Ten.Passage.Sample.avgAcc
#print axioms Ten.Passage.Sample.zero
#print axioms Ten.Passage.Sample.devEq
#print axioms Ten.Passage.Sample.condSq
#print axioms Ten.Passage.Sample.varAcc
#print axioms Ten.Passage.Sample.penaltyAvg
#print axioms Ten.Passage.Sample.within
#print axioms Ten.Passage.Sample.mass
#print axioms Ten.Passage.Sample.cardFromMass
#print axioms Ten.Passage.Sample.atom
#print axioms Ten.Passage.Sample.enough
#print axioms Ten.Passage.Sample.words
#print axioms Ten.Passage.Sample.injective
#print axioms Ten.Passage.Sample.levels
#print axioms Ten.Passage.Sample.spanBound
#print axioms Ten.Passage.Sample.weightEq
#print axioms Ten.Passage.Sample.collection
#print axioms Ten.Passage.Sample.supply
end

section
/-!
# Elementary criteria for controlling the total growth of the cap
-/

open Ten.Inspection Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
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

open Real Filter

variable {δ η ε : ℝ} {N k Z : ℕ} {w : H × H}
    {a b : H} {h : Perm (Fin n)} {u : ℕ → Bool}

theorem stepPolynomial (e : 0 ≤ δ) (j : ℕ) :
    (1+δ)^j*(1-j*δ) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity : 0 ≤ 1+δ) j)).trans ih
    push_cast
    nlinarith only [mul_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℝ) j) zero_le_one)
      (sq_nonneg δ)]

theorem twiceCap {d : ℕ} (e : 0 ≤ δ) (t : 2*d*δ ≤ 1) :
    (1+δ)^d ≤ 2 := by
  have l : (1:ℝ)/2 ≤ 1-d*δ := by linarith
  linarith only [(mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (1+δ)^d)).trans
    (stepPolynomial e d)]

def regularScale (r m steps : ℕ) (C miss δ g : ℝ)
    (hc : 0 ≤ C) (hm : 0 ≤ miss) (hd : 0 ≤ δ) (hg : 0 ≤ g)
    (t : 2*steps*δ ≤ 1)
    (rare : 2*C*(miss*(1+(steps:ℝ)^2)+steps*r*m) ≤ δ) : Scale where
  width := r
  steps := steps
  count := m
  cap := C
  limit := 2*C
  missing := miss
  drop := δ
  rate := g
  cap0 := hc
  limit0 := by positivity
  missing0 := hm
  drop0 := hd
  rate0 := hg
  stable := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (twiceCap hd t) hc
  rare := by linarith only [rare]

theorem Leaf.more (e : Leaf I ρ ξ U r R C) (nn : 0 ≤ R)
    (larger : R ≤ W) (cap : C ≤ γ) : Leaf I ρ ξ U r W γ := by
  intro S x y len ax ay
  obtain ⟨p,h,k⟩ := e S x y len ax ay
  exact ⟨p,⟨h.moves,h.support,h.entry.raise cap,
    h.radius.trans (pow_le_pow_left₀ nn larger _)⟩,k⟩

theorem widenShort (s : ShortWide (ρ.gauge ξ) R) (e : R ≤ γ) :
    ShortWide (ρ.gauge ξ) γ := by
  obtain ⟨g,a,b,d⟩ := s
  exact ⟨g,a,b.trans e,d⟩

end Ten.Passage
end

/-!
## Using a single leaf threshold for every finite set of positions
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

def names (t : ℕ) : Fin t ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

def extendNames (a : Fin n) (x : Fin t → Fin n) : ℕ → Fin n :=
  fun i => if h : i < t then x ⟨i,h⟩ else a

theorem readName (a : Fin n) (x : Fin t → Fin n) (i : Fin t) :
    extendNames a x (names t i) = x i := by
  simp [extendNames,names]

theorem Slots.extended {x : Fin t → Fin n} {S : Finset (Fin t)} (e : Slots U S x) (a : Fin n) :
    Slots U (S.map (names t)) (extendNames a x) := by
  constructor
  · intro j h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    rw [readName]
    exact e.inside _ hi
  · intro j hj k hk v
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hk
    rw [readName,readName] at v
    exact congrArg _ (e.inj hi hl v)

theorem Leaf.finiteNames (e : Leaf ℕ ρ ξ U r R C) (hn : 0 < n) (t) :
    Leaf (Fin t) ρ ξ U r R C := by
  intro S x y l ax ay
  let a : Fin n := ⟨0,hn⟩
  obtain ⟨p,d,w⟩ := e (S.map (names t)) _ _ (by rwa [card_map]) (ax.extended a) (ay.extended a)
  refine ⟨p,⟨?_,d.support,?_,d.radius⟩,fun h => w (congrArg (extendNames a) h)⟩
  · intro g h i f
    simpa only [readName] using d.moves g h (names t i) (mem_map.mpr ⟨i,f,rfl⟩)
  · intro v hv
    apply d.entry v
    refine ⟨hv.1,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    rw [readName]
    exact hv.2 j hj

theorem Ladder.finiteNames (e : Ladder ℕ ρ ξ q A ℓ R) (hn : 0 < n) (t) :
    Ladder (Fin t) ρ ξ q A ℓ R :=
  ⟨e.radius,fun i h => (e.leaf i h).finiteNames hn t,e.nested,e.room,e.few⟩

end Ten.Passage
end

/-!
## Uniform costs for every level of the ladder
-/

open Ten.Inspection Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R C γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

variable {q : Scale} {ℓ i j : ℕ} {A : ℕ → Finset (Fin n)} {p : Shape}

open Real Filter

variable {δ η ε : ℝ} {N k D W Z : ℕ} {w : H × H}
    {a b : H} {h : Perm (Fin n)} {u : ℕ → Bool}

theorem leafPrice0 (n m k t D N R) : 0 ≤ leafPrice n m k t D N R := by
  unfold leafPrice Inspection.allowance
  positivity

theorem leafPriceScale (n m k t D N R c) :
    leafPrice n m k t D N (R*c) = leafPrice n m k t D N R * c^2 := by
  unfold leafPrice Inspection.allowance
  ring

theorem leafPriceMax (e : m ≤ n) (k t D N R) :
    leafPrice n m k t D N R ≤ leafPrice n n k t D N R := by
  unfold leafPrice Inspection.allowance
  have l : digits m*t ≤ digits n*t :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_mono_right e))
  have h : ((↑(digits m*t):ℝ)) ≤ ↑(digits n*t) := Nat.cast_le.mpr l
  rw [mul_pow _ (_+_) 2,mul_pow _ (_+_) 2]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
      (sq_nonneg _)) (by norm_num))) (Nat.cast_nonneg _)

def baseLeaf (n k t D N : ℕ) (R ε : ℝ) :=
  96*√(leafPrice n n k t D N R*(n:ℝ)^ε)

theorem baseLeaf0 (n k t D N R ε) : 0 ≤ baseLeaf n k t D N R ε := by
  unfold baseLeaf
  positivity

theorem leafBound (e : m ≤ n) (c : ℝ) (e' : 0 ≤ c) :
    96*√(leafPrice n m k t D N (R*c)*(n:ℝ)^ε) ≤ baseLeaf n k t D N R ε*c := by
  unfold baseLeaf
  rw [leafPriceScale,mul_right_comm _ (c^2),
    Real.sqrt_mul (mul_nonneg (leafPrice0 ..) (rpow_nonneg (by positivity) _)),
    Real.sqrt_sq e',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (leafPriceMax e ..) (rpow_nonneg (by positivity) _)))
    (by norm_num)) e'

theorem shortBound (e : m ≤ n) (one : 1 ≤ γ) (l : j ≤ ℓ) :
    2*√(leafPrice n m k t D N (R*γ^j)) ≤ 2*√(leafPrice n n k t D N R)*γ^ℓ := by
  have gn := zero_le_one.trans one
  rw [leafPriceScale,Real.sqrt_mul (leafPrice0 ..),Real.sqrt_sq (pow_nonneg gn _),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (leafPriceMax e ..)) (by norm_num))
    (pow_le_pow_right₀ one l) (by positivity) (by positivity)

end Ten.Passage
end

/-!
## Conditions on the ambient degree sufficient for every level of the ladder
-/

open Ten.Inspection Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R C γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

variable {q : Scale} {ℓ i j : ℕ} {A : ℕ → Finset (Fin n)} {p : Shape}

open Real Filter

variable {δ η ε : ℝ} {N k D W Z : ℕ} {w : H × H}
    {a b : H} {h : Perm (Fin n)} {u : ℕ → Bool}

structure DrawRoom (q : Scale) (N k K W t D : ℕ)
    (h : Perm (Fin n)) (δ η : ℝ) : Prop where
  frac : η ≤ 1/100
  one : 1 ≤ K
  start : (1000*log n)^2 ≤ t
  pos : 1 ≤ t
  td : t ≤ D
  small : 2000*D ≤ n
  few : 4*D^2 ≤ n
  fit : (t:ℝ)^2*((W:ℝ)/N+δ) ≤ 1/16
  levels : 100*(2*q.width+1) ≤ D
  stores : 2*((capacity K+1)*q.width) ≤ n
  rate : 1 ≤ q.rate
  cap : leafCap K n ≤ q.cap
  slots : (q.slots q.count:ℝ) ≤ guarantee h
  missing : n*η ≤ q.missing

theorem DrawRoom.localBounds (e : DrawRoom q N k K W t D h δ η)
    (m₀ : 99*n ≤ 100*m) (mn : m ≤ n) :
    (1000*log m)^2 ≤ t ∧ 1000*D ≤ m ∧ 2*D^2 ≤ m ∧ (capacity K+1)*q.width ≤ m := by
  have hs := e.small
  have hf := e.few
  have hr := e.stores
  have a := e.pos.trans e.td
  have b : 1 ≤ m := by omega
  refine ⟨le_trans ?_ e.start,by omega,by omega,by omega⟩
  have c : (1:ℝ) ≤ m := by exact_mod_cast b
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg c))
    (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le c) (Nat.cast_le.mpr mn))
      (by norm_num)) 2

theorem shortDifference (ok : GoodStage N k K W t D w h u (j+1) δ η) :
    ((places w h u K j \ places w h u K (j+1)).card:ℝ) ≤ n*η := by
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans ok.few
  intro x hx
  have e := (mem_sdiff.mp hx).2
  change x ∉ (minors w h u (j+1) K)ᶜ at e
  exact not_not.mp (fun a => e (mem_compl.mpr a))

def NestedCost (ρ : Acting H E) (ξ : E) (w : H × H) (h : Perm (Fin n))
    (u : ℕ → Bool) (ℓ : ℕ) (R γ : ℝ) :=
  0 ≤ R ∧ ∀ j ≤ ℓ, ∃ a b : H, a.val = jump colours true h w ∧ b.val = nested colours h u w j ∧
    (ρ.gauge ξ).dist a ≤ R*γ^j ∧ (ρ.gauge ξ).dist b ≤ R*γ^j

def AllStages (N k K W t D : ℕ) (w : H × H) (h : Perm (Fin n)) (u : ℕ → Bool)
    (ℓ : ℕ) (δ η : ℝ) := ∀ j ≤ ℓ, GoodStage N k K W t D w h u j δ η

end Ten.Passage
end

#print axioms Ten.Passage.stepPolynomial
#print axioms Ten.Passage.twiceCap
#print axioms Ten.Passage.Leaf.more
#print axioms Ten.Passage.widenShort
#print axioms Ten.Passage.readName
#print axioms Ten.Passage.Slots.extended
#print axioms Ten.Passage.Leaf.finiteNames
#print axioms Ten.Passage.Ladder.finiteNames
#print axioms Ten.Passage.leafPriceScale
#print axioms Ten.Passage.leafPriceMax
#print axioms Ten.Passage.leafBound
#print axioms Ten.Passage.shortBound
#print axioms Ten.Passage.DrawRoom.localBounds
#print axioms Ten.Passage.shortDifference
end

section
/-!
# From successful draws to the entire ladder with a uniform ambient threshold
-/

open Ten.Inspection Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R C γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

variable {q : Scale} {ℓ i j : ℕ} {A : ℕ → Finset (Fin n)} {p : Shape}

open Real Filter

variable {δ η ε : ℝ} {N k D W Z : ℕ} {w : H × H}
    {a b : H} {h : Perm (Fin n)} {u : ℕ → Bool}

universe v

theorem drawToLadder (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (ρ : Acting H E) (ξ : E) {q : Scale} {N k K W t D ℓ : ℕ} [NeZero N]
      {w : H × H} {h : Perm (Fin n)} {u : ℕ → Bool} {R δ η : ℝ},
      DrawRoom q N k K W t D h δ η → AllStages N k K W t D w h u ℓ δ η →
      NestedCost ρ ξ w h u ℓ R q.rate →
      ShortWide (ρ.gauge ξ) (2*√(leafPrice n n k t D N R)*q.rate^ℓ) ∨
        Ladder ℕ ρ ξ q (places w h u K) ℓ (baseLeaf n k t D N R ε) := by
  obtain ⟨b,go⟩ := eventually_atTop.mp (drawToLeaf.{v} ℕ he)
  apply (eventually_ge_atTop (2*b)).mono
  intro n bn H E hE hI ρ ξ q N k K W t D ℓ hN w h u R δ η room ok cost
  by_cases alt : ShortWide (ρ.gauge ξ) (2*√(leafPrice n n k t D N R)*q.rate^ℓ)
  · exact Or.inl alt
  right
  refine ⟨baseLeaf0 ..,?_,fun j _ => nextPlaces ..,
    fun j hj => available (ok j hj.le) room.one room.slots,
    fun j hj => (shortDifference (ok (j+1) hj)).trans room.missing⟩
  intro j hj
  have sz := placesSize (ok j hj) room.frac
  have top : (places w h u K j).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨start,small,few,stores⟩ := room.localBounds sz top
  obtain ⟨a,c,ha,hc,da,dc⟩ := cost.2 j hj
  have r0 := mul_nonneg cost.1 (pow_nonneg q.rate0 j)
  have leaves := go (places w h u K j).card (by omega) ρ ξ (ok j hj) rfl
    room.frac start room.pos room.td small few ha hc r0 da dc room.fit room.levels stores
  rcases leaves with s|l
  · exact False.elim (alt (widenShort s (shortBound top room.rate hj)))
  · exact l.more (by positivity) (leafBound top _ (pow_nonneg q.rate0 _)) room.cap

end Ten.Passage
end

/-!
## The short-support alternative or the required number of distinct elements
-/

open Ten.Inspection Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R C γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

variable {q : Scale} {ℓ i j : ℕ} {A : ℕ → Finset (Fin n)} {p : Shape}

open Real Filter

variable {δ η ε : ℝ} {N k D W Z : ℕ} {w : H × H}
    {a b : H} {h : Perm (Fin n)} {u : ℕ → Bool}

universe v

theorem drawToBall (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (ρ : Acting H E) (ξ : E) {q : Scale} {N k K W t D ℓ : ℕ} [NeZero N]
      {w : H × H} {h : Perm (Fin n)} {u : ℕ → Bool} {R δ η : ℝ}
      {X Y : ℝ} {s m Z : ℕ},
      DrawRoom q N k K W t D h δ η → Supply q ℓ X Y →
      s ≤ q.slots q.count → 2*s ≤ n → 4*q.steps*q.loss*q.count*Y ≤ m →
      Z*(2^s*n^m) ≤ (n/3)^s →
      AllStages N k K W t D w h u ℓ δ η → NestedCost ρ ξ w h u ℓ R q.rate →
      ShortWide (ρ.gauge ξ) (2*√(leafPrice n n k t D N R)*q.rate^ℓ) ∨
      ∃ L : Finset H, Z ≤ L.card ∧ ∀ g ∈ L,
        (ρ.gauge ξ).dist g ^ 2 ≤ 8*(baseLeaf n k t D N R ε*q.count*X)^2 := by
  apply (drawToLadder.{v} he).mono
  intro n go H E hE hI ρ ξ q N k K W t D ℓ hN w h u R δ η X Y s m Z
    room supply fits half err many ok price
  rcases go ρ ξ room ok price with stop|all
  · exact .inl stop
  right
  have hn : 0 < n := by
    have x := room.pos.trans room.td
    have y := room.small
    omega
  have z := placesSize (ok 0 (Nat.zero_le _)) room.frac
  refine (all.finiteNames hn s).book supply hn fits (by omega) err le_rfl (many.trans ?_)
  exact Nat.pow_le_pow_left (by omega) _

end Ten.Passage
end

#print axioms Ten.Passage.drawToLadder
#print axioms Ten.Passage.drawToBall
end

section
/-!
# RMS bounds for families of words with a common set of outcomes
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Real
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I E : Type*} [Fintype I] {n j ℓ : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law I} {F G : I → H} {R S γ : ℝ}


def WordCost (ρ : Acting H E) (ξ : E) (p : Law I) (F : I → H) (R : ℝ) :=
  Price p (fun i => (ρ.gauge ξ).dist (F i)) R

theorem WordCost.raise (e : WordCost ρ ξ p F R) (l : R ≤ S) : WordCost ρ ξ p F S :=
  ⟨e.1.trans l,e.2.trans (pow_le_pow_left₀ e.1 l _)⟩

theorem WordCost.mul (a : WordCost ρ ξ p F R) (b : WordCost ρ ξ p G S) :
    WordCost ρ ξ p (fun i => F i * G i) (R+S) :=
  (Price.add a b).less (fun _ => distNN ..) (fun _ _ => (ρ.gauge ξ).triangle ..)

theorem WordCost.inv (a : WordCost ρ ξ p F R) :
    WordCost ρ ξ p (fun i => (F i)⁻¹) R := by
  simpa only [WordCost,Law.Gauge.rev] using a

theorem WordCost.conjugate (a : WordCost ρ ξ p F R) (b : WordCost ρ ξ p G S) :
    WordCost ρ ξ p (fun i => (G i)⁻¹ * F i * G i) (2*S+R) :=
  ((b.inv.mul a).mul b).raise (le_of_eq (by ring))

theorem WordCost.power (a : WordCost ρ ξ p F R) (d : Bool) :
    WordCost ρ ξ p (fun i => Inspection.choose (F i) d) (2*R) := by
  cases d
  · exact a.raise (by linarith only [a.1])
  · exact (a.mul a).raise (le_of_eq (by ring))

theorem powerPair (ρ : Acting H E) (g : H) (x : E) :
    2*(ρ.gauge x).dist g^2 + (ρ.gauge x).dist (g*g)^2 ≤ 9*‖x‖^2 := by
  have t := Routing.triangle_id (ρ.act g (ρ.act g x)) (ρ.act g x) x
  rw [← map_sub,ρ.norm,ρ.norm,ρ.norm] at t
  change 2*‖ρ.act g x-x‖^2 + ‖ρ.act (g*g) x-x‖^2 ≤ _
  rw [ρ.prod,mul_apply_eq_comp]
  linarith only [t,sq_nonneg ‖ρ.act g (ρ.act g x) + ρ.act g x + x‖]

end Ten.Passage
end

/-!
## One deterministic power chosen by its average over the conjugators
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Real
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I E : Type*} [Fintype I] {n j ℓ : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law I} {F G : I → H} {R S γ : ℝ}


def differenceCost (ρ : Acting H E) (ξ : E) (F G : I → H) (b : Bool) (i : I) :=
  (ρ.gauge (ρ.act (G i) ξ - ξ)).dist (Inspection.choose (F i) b)

theorem WordCost.best (F : I → H) (e : WordCost ρ ξ p G S) :
    ∃ b, Price p (differenceCost ρ ξ F G b) (√3*S) := by
  let D := differenceCost ρ ξ F G
  have z : mean p (fun i => 2*D false i ^ 2 + D true i ^ 2) ≤
      mean p (fun i => 9*(ρ.gauge ξ).dist (G i) ^ 2) :=
    meanLe p fun i => powerPair ρ (F i) (ρ.act (G i) ξ-ξ)
  rw [meanAdd,Markers.meanScale,Markers.meanScale] at z
  have h := z.trans (mul_le_mul_of_nonneg_left e.2 (by norm_num))
  have h0 := mul_nonneg (Real.sqrt_nonneg 3) e.1
  by_cases a : mean p (fun i => D false i ^ 2) ≤ 3*S^2
  · refine ⟨false,h0,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact a
  · refine ⟨true,h0,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    change mean p (fun i => D true i ^ 2) ≤ _
    linarith only [a,h]

theorem WordCost.advance (a : WordCost ρ ξ p F R) (e : WordCost ρ ξ p G S) :
    ∃ b, WordCost ρ ξ p (fun i => Inspection.choose ((G i)⁻¹ * F i * G i) b)
      (√3*S + 2*R) := by
  obtain ⟨b,hb⟩ := e.best F
  refine ⟨b,(hb.add (a.power b)).less (fun _ => distNN ..) ?_⟩
  intro i _
  dsimp only
  rw [chooseConj,atShift]
  exact twoVectors ρ _ ξ _

theorem rootThree : (5:ℝ)/3 ≤ √3 := by
  nlinarith only [Real.sqrt_nonneg (3:ℝ),Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem rootThreeOne : 1 ≤ √3 := le_trans (by norm_num) rootThree

def charged (R : ℝ) (j : ℕ) := (4*(√3)^j-3)*R

theorem chargedStep (j : ℕ) (nn : 0 ≤ R) :
    √3 * charged R j + 2*R ≤ charged R (j+1) := by
  unfold charged
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right rootThree nn]

theorem chargedActual (j : ℕ) (nn : 0 ≤ R) :
    2 * charged R j + R ≤ 8*R*(√3)^(j+1) := by
  have a : 0 ≤ (√3)^j*R := by positivity
  unfold charged
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right rootThreeOne a,nn]

end Ten.Passage
end

/-!
## Keeping the cost of every conjugate under one fixed sequence of powers
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Real
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I E : Type*} [Fintype I] {n j ℓ : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law I} {F G : I → H} {R S γ : ℝ}


def cascade (F G : I → H) (u : ℕ → Bool) : ℕ → I → H
  | 0 => G
  | j+1 => fun i =>
    let v := Inspection.choose (cascade F G u j i) (u j)
    v⁻¹ * F i * v

def selected (F G : I → H) (u : ℕ → Bool) (j : ℕ) :=
  fun i => Inspection.choose (cascade F G u j i) (u j)

omit [Fintype I] in
theorem cascadeEq {u v : ℕ → Bool} (e : ∀ i < j, u i = v i) :
    cascade F G u j = cascade F G v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [cascade,cascade,ih (fun i hi => e i (by omega)),e j (by omega)]

omit [Fintype I] in
theorem selectedEq {u v : ℕ → Bool} (e : ∀ i ≤ j, u i = v i) :
    selected F G u j = selected F G v j := by
  unfold selected
  rw [cascadeEq (fun i h => e i h.le),e j le_rfl]

theorem selectPowers (a : WordCost ρ ξ p F R) (b : WordCost ρ ξ p G R) (ℓ : ℕ) :
    ∃ u, ∀ j ≤ ℓ, WordCost ρ ξ p (selected F G u j) (charged R j) := by
  induction ℓ with
  | zero =>
    refine ⟨fun _ => false,fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj]
    exact b.raise (le_of_eq (by unfold charged; ring))
  | succ ℓ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨d,hd⟩ := a.advance (hu ℓ le_rfl)
    let v := fun j => if j = ℓ+1 then d else u j
    have prev (i : ℕ) (e : i ≤ ℓ) : v i = u i := by simp [v,show i ≠ ℓ+1 by omega]
    refine ⟨v,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|l
    · unfold selected
      rw [cascadeEq (fun i h => prev i (Nat.le_of_lt_succ h)),show v (ℓ+1) = d by simp [v]]
      exact hd.raise (chargedStep _ a.1)
    · rw [selectedEq (fun i h => prev i (by omega))]
      exact hu j (by omega)

theorem costSequence (a : WordCost ρ ξ p F R) (b : WordCost ρ ξ p G R) (ℓ : ℕ) :
    ∃ u, ∀ j ≤ ℓ, WordCost ρ ξ p (cascade F G u j) (8*R*(√3)^j) := by
  obtain ⟨u,hu⟩ := selectPowers a b ℓ
  refine ⟨u,?_⟩
  intro j hj
  cases j with
  | zero => exact b.raise (by rw [pow_zero];linarith only [a.1])
  | succ j => exact (a.conjugate (hu j (by omega))).raise (chargedActual j a.1)

end Ten.Passage
end

/-!
## Discarding expensive outcomes including at zero radius
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Real
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I E : Type*} [Fintype I] {n j ℓ : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law I} {F G : I → H} {R S γ : ℝ}


def factor (ℓ : ℕ) := 4*((ℓ:ℝ)+1)
def risk (ℓ : ℕ) := 1 / factor ℓ

theorem factorLarge (ℓ) : 1 ≤ factor ℓ := by
  unfold factor
  linarith only [Nat.cast_nonneg (α:=ℝ) ℓ]

theorem factor0 (ℓ) : 0 < factor ℓ := zero_lt_one.trans_le (factorLarge ℓ)

theorem WordCost.meanLe (a : WordCost ρ ξ p F R) :
    mean p (fun i => (ρ.gauge ξ).dist (F i)) ≤ R := by
  let d := fun i => (ρ.gauge ξ).dist (F i)
  have le := weightedCS p d (fun _ => 1)
  simp only [mul_one,one_pow,Markers.meanConst] at le
  change mean p d ≤ R
  exact le_of_sq_le_sq (le.trans a.2) a.1

theorem WordCost.tail (a : WordCost ρ ξ p F R) (ℓ) :
    prob p (fun i => factor ℓ*R < (ρ.gauge ξ).dist (F i)) ≤ risk ℓ := by
  let f := fun i => (ρ.gauge ξ).dist (F i)
  have nn (i) : 0 ≤ f i := distNN .. 
  have hf := a.meanLe
  have h := factor0 ℓ
  rcases a.1.eq_or_lt with e|r
  · have v : prob p (fun i => factor ℓ*R < f i) ≤ 0 := by
      refine boundOn p ?_
      intro i hi
      have b : f i ≤ 0 := zeroSample (p:=p) nn (hf.trans e.ge) hi
      have no : ¬factor ℓ*R < f i := not_lt.mpr (b.trans (mul_nonneg h.le a.1))
      simp [chance,no]
    exact v.trans (by unfold risk; positivity)
  have b : mean p (fun i => factor ℓ*R * chance (factor ℓ*R < f i)) ≤ R := by
    refine le_trans (Ten.Three.meanLe p ?_) hf
    intro i
    by_cases e : factor ℓ*R < f i
    · simpa [chance,e] using e.le
    · simpa [chance,e] using nn i
  rw [Markers.meanScale] at b
  exact le_of_mul_le_mul_left (b.trans_eq (show R = factor ℓ*R*risk ℓ by
    unfold risk;field_simp)) (mul_pos h r)

end Ten.Passage
end

/-!
## Simultaneous control of all stages without a union over the sequences of powers
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Real
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I E : Type*} [Fintype I] {n j ℓ : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law I} {F G : I → H} {R S γ : ℝ}


theorem riskTotal (ℓ : ℕ) : ((ℓ+1:ℕ):ℝ)*(risk ℓ + (risk ℓ + risk ℓ)) < 1 := by
  unfold risk factor
  push_cast
  have h : 0 < (ℓ:ℝ)+1 := by positivity
  field_simp
  linarith

theorem goodOutcome {B : ℕ → I → Prop}
    (cost : ∀ j ≤ ℓ, prob p (B j) ≤ risk ℓ + (risk ℓ + risk ℓ)) :
    ∃ i, ∀ j ≤ ℓ, ¬B j i := by
  by_contra! e
  have r := probCount p (A:=fun _ => True) (B:=B) (range (ℓ+1)) (fun i _ => by
    obtain ⟨j,h,w⟩ := e i
    exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le h),w⟩)
    (fun j h => cost _ (Nat.le_of_lt_succ (mem_range.mp h)))
  rw [card_range] at r
  have t : prob p (fun _ => True) = 1 := by simp [prob,chance,Markers.meanConst]
  rw [t] at r
  exact (riskTotal ℓ).not_ge r

theorem selectOutcome {V : ℕ → I → H} {A : ℕ → I → Prop}
    (a : WordCost ρ ξ p F R)
    (stage : ∀ j ≤ ℓ, prob p (fun i => ¬ A j i) ≤ risk ℓ)
    (raw : ∀ j ≤ ℓ, WordCost ρ ξ p (V j) (8*R*(√3)^j)) :
    ∃ i, ∀ j ≤ ℓ, A j i ∧
      (ρ.gauge ξ).dist (F i) ≤ factor ℓ*(8*R)*(√3)^j ∧
      (ρ.gauge ξ).dist (V j i) ≤ factor ℓ*(8*R)*(√3)^j := by
  let B := fun j i => factor ℓ*(8*R*(√3)^j) < (ρ.gauge ξ).dist (F i)
  let C := fun j i => factor ℓ*(8*R*(√3)^j) < (ρ.gauge ξ).dist (V j i)
  let fail := fun j i => ¬ A j i ∨ B j i ∨ C j i
  have pay (j) (h : j ≤ ℓ) : prob p (fail j) ≤ risk ℓ + (risk ℓ + risk ℓ) := by
    have le : R ≤ 8*R*(√3)^j := by
      have w := one_le_pow₀ rootThreeOne (n:=j)
      linarith only [a.1,mul_le_mul_of_nonneg_left w a.1]
    have cheap : prob p (fun i => B j i ∨ C j i) ≤ risk ℓ + risk ℓ :=
      (probUnion p fun _ h => h).trans (add_le_add ((a.raise le).tail ℓ) ((raw j h).tail ℓ))
    exact (probUnion p fun _ e => e).trans (add_le_add (stage j h) cheap)
  obtain ⟨i,w⟩ := goodOutcome pay
  refine ⟨i,?_⟩
  intro j hj
  rw [mul_assoc (factor ℓ)]
  have d := w j hj
  exact ⟨not_not.mp (fun e => d (.inl e)),not_lt.mp (fun e => d (.inr (.inl e))),
    not_lt.mp (fun e => d (.inr (.inr e)))⟩

end Ten.Passage
end

/-!
## Realizing the permutation recursion in the ambient subgroup
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Real
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I E : Type*} [Fintype I] {n j ℓ : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law I} {F G : I → H} {R S γ : ℝ}


variable {h : H} {p q : Law H} {u : ℕ → Bool}
    {N k K W t D : ℕ} {δ η : ℝ}

def anchor (h : H) (w : H × H) := w.1⁻¹*h*w.1
def startMove (h : H) (w : H × H) := w.2⁻¹*h*w.2

theorem anchorVal (h : H) (w : H × H) :
    (anchor h w).val = jump colours true h.val w := rfl

theorem chosenVal (a : H) (b : Bool) :
    (Inspection.choose a b).val = Inspection.choose a.val b := by cases b <;> rfl

theorem cascadeVal (h : H) (u : ℕ → Bool) (w : H × H) (j) :
    (cascade (anchor h) (startMove h) u j w).val = nested colours h.val u w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nestedStep,cascade]
    dsimp only [Subgroup.coe_mul,Subgroup.coe_inv]
    rw [chosenVal,ih,anchorVal]

theorem anchorCosts (a : (ρ.gauge ξ).dist h ≤ R)
    (b : ρ.rmsSq ξ p ≤ S^2) (c : ρ.rmsSq ξ q ≤ S^2) (s : 0 ≤ S) :
    WordCost ρ ξ (pair p q) (anchor h) (2*S+R) ∧
    WordCost ρ ξ (pair p q) (startMove h) (2*S+R) := by
  have x : WordCost ρ ξ (pair p q) (fun _ => h) R := by
    refine ⟨(distNN ..).trans a,?_⟩
    rw [Markers.meanConst]
    exact pow_le_pow_left₀ (distNN ..) a _
  have y : WordCost ρ ξ (pair p q) Prod.fst S := by
    refine ⟨s,?_⟩
    rw [meanPair]
    simp only [Markers.meanConst]
    exact b
  have z : WordCost ρ ξ (pair p q) Prod.snd S := by
    refine ⟨s,?_⟩
    rw [meanPair]
    simp only [Markers.meanConst]
    exact c
  exact ⟨x.conjugate y,x.conjugate z⟩

def adjusted (ℓ : ℕ) (S R : ℝ) := factor ℓ*(8*(2*S+R))

theorem chooseStages (a : (ρ.gauge ξ).dist h ≤ R)
    (b : ρ.rmsSq ξ p ≤ S^2) (c : ρ.rmsSq ξ q ≤ S^2) (s : 0 ≤ S)
    (loss : ∀ u : ℕ → Bool, ∀ j ≤ ℓ,
      prob (pair p q) (fun w => ¬GoodStage N k K W t D w h.val u j δ η) ≤ risk ℓ) :
    ∃ u w, AllStages N k K W t D w h.val u ℓ δ η ∧
      NestedCost ρ ξ w h.val u ℓ (adjusted ℓ S R) (√3) := by
  obtain ⟨e,f⟩ := anchorCosts a b c s
  obtain ⟨u,hu⟩ := costSequence e f ℓ
  obtain ⟨w,hw⟩ := selectOutcome (A:=fun j w => GoodStage N k K W t D w h.val u j δ η)
    e (loss u) hu
  refine ⟨u,w,fun j hj => (hw j hj).1,mul_nonneg (factor0 _).le (mul_nonneg (by norm_num) e.1),
    fun j hj => ?_⟩
  exact ⟨_,_,anchorVal h w,cascadeVal h u w j,(hw j hj).2⟩

end Ten.Passage
end

#print axioms Ten.Passage.WordCost.conjugate
#print axioms Ten.Passage.WordCost.power
#print axioms Ten.Passage.powerPair
#print axioms Ten.Passage.WordCost.best
#print axioms Ten.Passage.WordCost.advance
#print axioms Ten.Passage.chargedStep
#print axioms Ten.Passage.chargedActual
#print axioms Ten.Passage.cascadeEq
#print axioms Ten.Passage.selectedEq
#print axioms Ten.Passage.selectPowers
#print axioms Ten.Passage.costSequence
#print axioms Ten.Passage.WordCost.meanLe
#print axioms Ten.Passage.WordCost.tail
#print axioms Ten.Passage.riskTotal
#print axioms Ten.Passage.goodOutcome
#print axioms Ten.Passage.selectOutcome
#print axioms Ten.Passage.cascadeVal
#print axioms Ten.Passage.anchorCosts
#print axioms Ten.Passage.chooseStages
end

section
/-!
# Finite hypotheses for obtaining a ladder from one precise law
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


/-- The two inspection limits are T for the tuple and word tests and S
for the short paths. The parameters j and c belong to the escape test. -/
structure Parameters where
  N : ℕ
  k : ℕ
  K : ℕ
  W : ℕ
  t : ℕ
  D : ℕ
  ℓ : ℕ
  T : ℕ
  S : ℕ
  J : ℕ
  j : ℕ
  c : ℕ
  δ : ℝ
  η : ℝ

structure Eligible (a : Parameters) (q : Scale) (h : Perm (Fin n)) : Prop where
  room : DrawRoom q a.N a.k a.K a.W a.t a.D h a.δ a.η
  nz : 0 < a.N
  rate : q.rate = √3
  ht : a.T+1 < n
  nontrivial : h ≠ 1
  square : Single a.J (h*h)
  space : ∀ i ≤ a.ℓ, 4*expanded i a.k*a.t ≤ a.T
  longer : ∀ i ≤ a.ℓ, 4*expanded i (depth n a.D)*(depth n a.D) ≤ a.T
  cap : 2*a.t*(a.T+1) ≤ n
  length : a.t*digits n ≤ a.k
  small : a.S ≤ a.T
  windows : ∀ i ≤ a.ℓ, 4*(a.N*expanded i a.k) ≤ a.S
  size : 12*(3*a.j+2) ≤ a.K
  budget : 1+2*(3*a.j+2) ≤ a.W
  blocks : a.c*(a.K+1) ≤ a.k
  hp : 0 < a.δ
  he : 0 < a.η
  fit : ∀ i ≤ a.ℓ, 3+2*pinLengthAt i+2*tourSize i a.K ≤ a.S
  price : ∀ i ≤ a.ℓ, 5+4*pinLengthAt i ≤ a.S
  nn : 0 ≤ lowerFixed h (exposedCap n a.S)
  limit : ∀ i ≤ a.ℓ, missed a.J a.S (pinLengthAt i) (exposedCap n a.S) ≤ 1
  fixed : 0 < (stalls h).card
  loss : ∀ i ≤ a.ℓ, stageCost h a.t a.T a.J a.D a.S a.N a.k i a.j a.c a.K a.δ a.η ≤ risk a.ℓ

variable {a : Parameters}

theorem Eligible.realize (e : Eligible a q h.val) (acc : Precise p A a.T) (ha : 2 ≤ A)
    (d : (ρ.gauge ξ).dist h ≤ R) (w : ρ.rmsSq ξ p ≤ S^2) (b : 0 ≤ S) :
    ∃ u z, AllStages a.N a.k a.K a.W a.t a.D z h.val u a.ℓ a.δ a.η ∧
      NestedCost ρ ξ z h.val u a.ℓ (adjusted a.ℓ S R) q.rate := by
  rw [e.rate]
  apply chooseStages d w w b
  intro u i hi
  exact (stageLoss acc acc e.ht ha e.nontrivial e.square u i (e.space _ hi)
    (e.longer _ hi) e.cap e.room.pos e.length e.small (e.windows _ hi)
    e.size e.budget e.blocks e.hp e.he (e.fit _ hi) (e.price _ hi)
    e.nn (e.limit _ hi) e.fixed).trans (e.loss i hi)

end Ten.Passage
end

/-!
## The finite routing conclusion for one precise law and a template
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


open Ten.Interval
variable {a : Parameters} {T V : ℝ}


def Volume (ρ : Acting H E) (ξ : E) (Z : ℕ) (T V : ℝ) :=
  ShortWide (ρ.gauge ξ) T ∨
  ∃ L : Finset H, Z ≤ L.card ∧ ∀ g ∈ L, (ρ.gauge ξ).dist g ^ 2 ≤ V

def Parameters.exitPrice (a : Parameters) (n : ℕ) (S R : ℝ) :=
  2*√(leafPrice n n a.k a.t a.D a.N (adjusted a.ℓ S R)) * (√3)^a.ℓ

def Parameters.ballPrice (a : Parameters) (n : ℕ) (S R ε : ℝ) (q : Scale) (X : ℝ) :=
  8*(baseLeaf n a.k a.t a.D a.N (adjusted a.ℓ S R) ε*q.count*X)^2

theorem Volume.raise {P W : ℝ} (e : Volume ρ ξ Z T V) (et : T ≤ P) (ev : V ≤ W) :
    Volume ρ ξ Z P W := by
  rcases e with e|⟨L,l,c⟩
  · exact .inl (widenShort e et)
  exact .inr ⟨L,l,fun g f => (c g f).trans ev⟩

universe v

theorem routePrecise (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting H E} {ξ : E} {a : Parameters} {q : Scale} {h : H}
      {R S X Y : ℝ} {s m Z : ℕ},
      Eligible a q h.val → Supply q a.ℓ X Y →
      s ≤ q.slots q.count → 2*s ≤ n → 4*q.steps*q.loss*q.count*Y ≤ m →
      Z*(2^s*n^m) ≤ (n/3)^s →
      ∀ {p : Law H} {A : ℕ}, Precise p A a.T → 2 ≤ A → (ρ.gauge ξ).dist h ≤ R →
      ρ.rmsSq ξ p ≤ S^2 → 0 ≤ S →
      Volume ρ ξ Z (a.exitPrice n S R) (a.ballPrice n S R ε q X) := by
  apply (drawToBall.{v} he).mono
  intro n go H E hE hI ρ ξ a q h R S X Y s m Z e supply slots half err num p A acc two d w b
  let _ : NeZero a.N := ⟨e.nz.ne'⟩
  obtain ⟨u,z,ok,price⟩ := e.realize acc two d w b
  have done := go ρ ξ e.room supply slots half err num ok price
  rw [e.rate] at done
  exact done

theorem routeHeight (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting H E} {ξ : E} {a : Parameters} {q : Scale} {h : H}
      {R S X Y : ℝ} {s m Z : ℕ},
      Eligible a q h.val → Supply q a.ℓ X Y →
      s ≤ q.slots q.count → 2*s ≤ n → 4*q.steps*q.loss*q.count*Y ≤ m →
      Z*(2^s*n^m) ≤ (n/3)^s →
      ∀ {V T : ℝ}, Reached ρ ξ V T → 100*(a.T:ℝ) ≤ (n:ℝ)^V → 200*a.T ≤ n →
      (ρ.gauge ξ).dist h ≤ R → 2*runs n 2*T ≤ S^2 → 0 ≤ S →
      Volume ρ ξ Z (a.exitPrice n S R) (a.ballPrice n S R ε q X) := by
  apply (routePrecise.{v} he).mono
  intro n go H E hE hI ρ ξ a q h R S X Y s m Z e supply slots half err num V T
    start ht small d w b
  have hn : 0 < n := Nat.zero_lt_of_lt e.ht
  obtain ⟨p,_,acc,cost⟩ := fromHeight start hn ht small 2
  exact go e supply slots half err num acc le_rfl d (cost.trans w) b

end Ten.Passage
end

/-!
## Turning a short element supported on at most 46 percent into short three-cycles
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


open Ten.Interval
variable {a : Parameters} {T V : ℝ}


open Ten.Start Ten.Shrink
universe v

theorem wideFinish (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Acting H E) (ξ : E)
      {p : Law H} {R W T : ℝ}, H ≤ alternatingGroup (Fin n) →
      Ready p (ρ.gauge ξ) R → R^2 ≤ W → T^2 ≤ W →
      ShortWide (ρ.gauge ξ) T → Cycles (ρ.gauge ξ) (W*(n:ℝ)^ε) := by
  filter_upwards [Start.tests,widerCycles (half_pos (half_pos he)),largePower (half_pos he) 64]
    with n test go fac
  intro H E _ _ ρ ξ p R W T even e hr ht small v hv
  obtain ⟨g,ne,cost,width⟩ := small
  have hw := (sq_nonneg _).trans hr
  have price : T ≤ √W := (le_abs_self _).trans
    ((sqrt_sq_eq_abs T).ge.trans (sqrt_le_sqrt ht))
  have b := e.enlarge ((le_abs_self _).trans
    ((sqrt_sq_eq_abs R).ge.trans (sqrt_le_sqrt hr)))
  obtain ⟨four',tr,_,_⟩ := test b
  have c := go even four' b.1 b.2.1 (sqrt_nonneg _) tr (cost.trans price) ne width v hv
  refine (pow_le_pow_left₀ (norm_nonneg _) c 2).trans ?_
  rw [mul_pow,mul_pow,sq_sqrt hw,← rpow_mul_natCast (Nat.cast_nonneg _)]
  have h : (n:ℝ)^(ε/2/2*(↑(2:ℕ):ℝ)) = (n:ℝ)^(ε/2) := by
    congr 1
    push_cast
    ring
  have j : (n:ℝ)^ε = ((n:ℝ)^(ε/2))^2 := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h,j]
  linarith only [mul_le_mul_of_nonneg_right fac
    (mul_nonneg hw (rpow_nonneg (Nat.cast_nonneg n) (ε/2)))]

end Ten.Passage
end

/-!
## Converting a volume alternative into a new height or all short three-cycles
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


open Ten.Interval
variable {a : Parameters} {T V : ℝ}


open Ten.Start Ten.Shrink
universe v

theorem useVolume (top : Y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Acting H E) (ξ : E)
      {p : Law H} {U W T V x y : ℝ} {Z t : ℕ}, H ≤ alternatingGroup (Fin n) →
      Ready p (ρ.gauge ξ) U → U^2 ≤ W → x ≤ y → 0 ≤ y → y ≤ Y →
      (1000*log (n:ℝ))^2 ≤ t → (n:ℝ)^x ≤ t → t ≤ n → AtTrace ρ ξ t W →
      T^2 ≤ W → V ≤ W → (n:ℝ)^(6*(n:ℝ)^y) ≤ Z → Volume ρ ξ Z T V →
      Outcome ρ ξ y (W*(n:ℝ)^(y-x+ε)) := by
  filter_upwards [wideFinish.{v} he,Start.step.{v} top he,eventually_ge_atTop 1] with n done go hn
  intro H E _ _ ρ ξ p U W T V x y Z t even e hw up lo hi base len tn tr hs hv large vol
  have w := (sq_nonneg _).trans hw
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rcases vol with small|⟨L,big,short⟩
  · refine Or.inl ?_
    intro g hg
    exact (done ρ ξ even e hw hs small g hg).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le np (by linarith only [up])) w)
  · have ok : (√W)^2 ≤ W := (sq_sqrt w).le
    refine go ρ ξ even e hw up lo hi base len tn tr ok L ?_
      (large.trans (Nat.cast_le.mpr big))
    intro g hg
    exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).ge.trans
      (sqrt_le_sqrt ((short _ hg).trans hv)))

theorem useHeight {x₀ : ℝ} (pos : 0 < x₀) (top : Y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Acting H E) (ξ : E)
      {p : Law H} {U W T V x y : ℝ} {Z : ℕ}, H ≤ alternatingGroup (Fin n) →
      Ready p (ρ.gauge ξ) U → U^2 ≤ W → x₀ ≤ x → x ≤ y → 0 ≤ y → y ≤ Y →
      Reached ρ ξ x W → T^2 ≤ W → V ≤ W → (n:ℝ)^(6*(n:ℝ)^y) ≤ Z → Volume ρ ξ Z T V →
      Outcome ρ ξ y (W*(n:ℝ)^(y-x+ε)) := by
  filter_upwards [useVolume.{v} top he,initialLevel pos,eventually_ge_atTop 1] with n go lg hn
  intro H E _ _ ρ ξ p U W T V x y Z even e hw xp up lo hi tr hs hv large vol
  obtain ⟨t,len,tn,cost⟩ := tr
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact go ρ ξ even e hw up lo hi (lg.trans ((rpow_le_rpow_of_exponent_le np xp).trans len))
    len tn cost hs hv large vol

end Ten.Passage
end

/-!
## One complete height step from the finite estimates
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


open Ten.Interval
variable {a : Parameters} {T V : ℝ}


open Ten.Start Ten.Shrink
universe v

structure StepBudget (q : Scale) (a : Parameters) (n Z : ℕ) (x y R S X Y ε W : ℝ) : Prop where
  paths : Supply q a.ℓ X Y
  size : ∃ s m : ℕ, s ≤ q.slots q.count ∧ 2*s ≤ n ∧ 4*q.steps*q.loss*q.count*Y ≤ m ∧
    Z*(2^s*n^m) ≤ (n/3)^s
  many : (n:ℝ)^(6*(n:ℝ)^y) ≤ Z
  reach : 100*(a.T:ℝ) ≤ (n:ℝ)^x
  small : 200*a.T ≤ n
  cost : (a.exitPrice n S R)^2 ≤ W
  volume : a.ballPrice n S R ε q X ≤ W

theorem routeStep {x₀ y₀ : ℝ} (pos : 0 < x₀) (top : y₀ < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting H E} {ξ : E} {a : Parameters} {q : Scale} {h : H}
      {R S X Y W U T x y : ℝ} {Z : ℕ} {p : Law H}, H ≤ alternatingGroup (Fin n) →
      Ready p (ρ.gauge ξ) U → U^2 ≤ W → x₀ ≤ x → x ≤ y → y ≤ y₀ →
      Reached ρ ξ x T → T ≤ W → (ρ.gauge ξ).dist h ≤ R →
      2*runs n 2*T ≤ S^2 → 0 ≤ S → Eligible a q h.val →
      StepBudget q a n Z x y R S X Y ε W → Outcome ρ ξ y (W*(n:ℝ)^(y-x+ε)) := by
  filter_upwards [routeHeight.{v} he,useHeight.{v} pos top he] with n route use
  intro H E _ _ ρ ξ a q h R S X Y W U T x y Z p even e bw xp up hi tr ht d cost nn ok z
  obtain ⟨s,m,slots,half,err,num⟩ := z.size
  have ball := route ok z.paths slots half err num tr z.reach z.small d cost nn
  exact use ρ ξ even e bw xp up (pos.le.trans (xp.trans up)) hi (tr.weaken ht)
    z.cost z.volume z.many ball

end Ten.Passage
end

#print axioms Ten.Passage.Eligible.realize
#print axioms Ten.Passage.Volume.raise
#print axioms Ten.Passage.routePrecise
#print axioms Ten.Passage.routeHeight
#print axioms Ten.Passage.wideFinish
#print axioms Ten.Passage.useVolume
#print axioms Ten.Passage.useHeight
#print axioms Ten.Passage.routeStep
end

section
/-!
# A fixed trace and a template used for every intermediate volume construction
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


open Ten.Interval
variable {a : Parameters} {T V : ℝ}


open Ten.Start Ten.Shrink
universe v

variable {u y x z β P M Q : ℝ}

structure Template (h : Perm (Fin n)) (β P : ℝ) : Prop where
  nontrivial : h ≠ 1
  many : (n:ℝ)^β ≤ (stalls h).card
  square : ((stalls (h*h)).card:ℝ) ≤ (n:ℝ)^(1-P)

structure Source (ρ : Acting H E) (ξ : E) (p : Law H) (h : H) (R u β P : ℝ) : Prop where
  even : H ≤ alternatingGroup (Fin n)
  ready : Ready p (ρ.gauge ξ) R
  positive : 0 ≤ R
  trace : Reached ρ ξ u (R^2)
  template : Template h.val β P
  short : (ρ.gauge ξ).dist h ≤ R

def purse (n : ℕ) (R B : ℝ) := R^2*(n:ℝ)^(2*B)

theorem purseMono (hn : 1 ≤ (n:ℝ)) (R) (le : M ≤ Q) : purse n R M ≤ purse n R Q :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn
    (mul_le_mul_of_nonneg_left le (by norm_num))) (sq_nonneg _)

theorem purseBase (hn : 1 ≤ (n:ℝ)) (R) (le : 0 ≤ Q) : R^2 ≤ purse n R Q := by
  simpa [purse] using purseMono hn R le

def RichAt (ρ : Acting H E) (ξ : E) (z W : ℝ) :=
  ∃ Z : ℕ, (n:ℝ)^(6*(n:ℝ)^z) ≤ Z ∧ Volume ρ ξ Z (√W) W

theorem RichAt.raise (h : RichAt ρ ξ z M) (l : M ≤ Q) : RichAt ρ ξ z Q := by
  obtain ⟨n,b,v⟩ := h
  exact ⟨n,b,v.raise (sqrt_le_sqrt l) l⟩

def Future (u β P z B : ℝ) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {R : ℝ},
      Source ρ ξ p h R u β P → Outcome ρ ξ z (purse n R (B+ε))

def Produce (u β P z B : ℝ) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {R : ℝ},
      Source ρ ξ p h R u β P → RichAt ρ ξ z (purse n R (B+ε))

theorem Future.weak (e : Future.{v} u β P z M) (le : M ≤ Q) : Future.{v} u β P z Q := by
  intro ε h
  filter_upwards [e ε h,eventually_ge_atTop 1] with n a hn
  intro H E _ _ ρ ξ p g R s
  exact (a s).weaken (purseMono (by exact_mod_cast hn) R (add_le_add le le_rfl))

theorem sourceStart (u β P : ℝ) : Future.{v} u β P u 0 := by
  intro ε h
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro H E _ _ ρ ξ p g R s
  exact .inr (s.trace.weaken (purseBase (by exact_mod_cast hn) R (by linarith)))

end Ten.Passage
end

/-!
## Reusing the original law to pay the last height increment only once
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


open Ten.Interval
variable {a : Parameters} {T V : ℝ}


open Ten.Start Ten.Shrink
universe v

variable {u y x z β P M Q : ℝ}

theorem Future.step (e : Future.{v} u β P x M) (f : Produce.{v} u β P z Q)
    (lo : 0 < x) (up : x ≤ z) (top : z < 1/2) (nonneg : 0 ≤ Q) :
    Future.{v} u β P z (max M Q + (z-x)/2) := by
  intro ε he
  filter_upwards [e _ (half_pos he),f _ (half_pos he),useHeight.{v} lo top he,
    eventually_ge_atTop 1] with n a b go hn
  intro H E _ _ ρ ξ p g R s
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  let c := max M Q + ε/2
  have mn : 0 ≤ c := add_nonneg (nonneg.trans (le_max_right ..)) (half_pos he).le
  have old := (a s).weaken (purseMono np R (add_le_add (le_max_left M Q) le_rfl))
  rcases old with cy|tr
  · refine .inl (fun v h => (cy v h).trans (purseMono np R ?_))
    linarith only [up,he]
  obtain ⟨Z,hz,vol⟩ := (b s).raise (purseMono np R (add_le_add (le_max_right M Q) le_rfl))
  have pr : R^2 ≤ purse n R c := purseBase np R mn
  have result := go ρ ξ s.even s.ready pr le_rfl up (lo.le.trans up) le_rfl tr
    (sq_sqrt ((sq_nonneg R).trans pr)).le le_rfl hz vol
  refine result.weaken (le_of_eq ?_)
  unfold purse c
  rw [mul_assoc,← Real.rpow_add pn]
  congr 2
  ring

theorem futureFromVolumes (lo : 0 < u) (top : y < 1/2) (up : u ≤ y)
    {cost : ℝ → ℝ} (p₀ : 0 ≤ cost u) (β P : ℝ)
    (slope : ∀ x z, u ≤ x → x ≤ z → z ≤ y → cost x + (z-x)/2 ≤ cost z)
    (vol : ∀ z, u < z → z ≤ y → Produce.{v} u β P z (cost z))
    (ε₀ : 0 < ε) : Future.{v} u β P y (cost y + ε) := by
  apply Multiscale.arbitrary_slack (Future.{v} u β P) cost
    (fun _ _ _ h f => f.weak h) _ slope up ((sourceStart _ _ _).weak p₀) ε₀
  intro x z _ hx h hz f
  have uz := hx.trans_lt h
  have nonneg : 0 ≤ cost z := by linarith only [p₀,uz,slope u z le_rfl uz.le hz]
  exact f.step (vol _ uz hz) (lo.trans_le hx) h.le (hz.trans_lt top) nonneg

theorem allVolumes (lo : 0 < u) (top : y < 1/2) (up : u ≤ y)
    {cost : ℝ → ℝ} (p₀ : 0 ≤ cost u) (β P : ℝ)
    (slope : ∀ x z, u ≤ x → x ≤ z → z ≤ y → cost x + (z-x)/2 ≤ cost z)
    (vol : ∀ z, u < z → z ≤ y → Produce.{v} u β P z (cost z)) :
    Future.{v} u β P y (cost y) := by
  intro ε he
  have ok := futureFromVolumes lo top up p₀ β P slope vol (half_pos he)
  have a := ok _ (half_pos he)
  rwa [show cost y + ε / 2 + ε / 2 = cost y + ε by ring] at a

end Ten.Passage
end

/-!
## A normalized numerical budget suffices at every radius
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Retained Real Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {E : Type*} {n i A s m Z : ℕ}
    {H : Subgroup (Perm (Fin n))} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S X Y ε : ℝ}


open Ten.Interval
variable {a : Parameters} {T V : ℝ}


open Ten.Start Ten.Shrink
universe v

variable {u y x z β P M Q : ℝ}

theorem adjustedScale (ℓ : ℕ) (S R) : adjusted ℓ (S*R) R = adjusted ℓ S 1 * R := by
  unfold adjusted
  ring

theorem Parameters.exitScale (a : Parameters) (n : ℕ) (S R : ℝ) :
    (a.exitPrice n (S*R) R)^2 = R^2*(a.exitPrice n S 1)^2 := by
  unfold Parameters.exitPrice
  rw [adjustedScale,leafPriceScale,mul_pow,mul_pow,sq_sqrt
    (mul_nonneg (leafPrice0 ..) (sq_nonneg _)),mul_pow (2*√_) _,mul_pow 2,
    sq_sqrt (leafPrice0 ..)]
  ring

theorem Parameters.ballScale (a : Parameters) (n : ℕ) (S R ε : ℝ) (q : Scale) (X : ℝ) :
    a.ballPrice n (S*R) R ε q X = R^2*a.ballPrice n S 1 ε q X := by
  unfold Parameters.ballPrice baseLeaf
  rw [adjustedScale,leafPriceScale]
  simp only [mul_pow,sq_sqrt (mul_nonneg (leafPrice0 ..) (rpow_nonneg (Nat.cast_nonneg n) ε)),
    sq_sqrt (mul_nonneg (mul_nonneg (leafPrice0 ..) (sq_nonneg _)) (rpow_nonneg (Nat.cast_nonneg n) ε))]
  ring

def Possible (h : Perm (Fin n)) (u z M ε : ℝ) :=
  ∃ (a : Parameters) (q : Scale) (Z : ℕ) (S X Y : ℝ), Eligible a q h ∧
    0 ≤ S ∧ 2*(runs n 2:ℝ) ≤ S^2 ∧ StepBudget q a n Z u z 1 S X Y ε ((n:ℝ)^(2*M))

theorem feasible (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {R u β P z M : ℝ},
      Source ρ ξ p h R u β P → Possible h.val u z M ε →
      RichAt ρ ξ z (purse n R M) := by
  apply (routeHeight.{v} he).mono
  rintro n go H E _ _ ρ ξ p h R u β P z M src ⟨a,q,Z,S,X,Y,e,nn,paid,b⟩
  obtain ⟨s,m,len,small,err,num⟩ := b.size
  have cost : 2*runs n 2*R^2 ≤ (S*R)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right paid (sq_nonneg _)
  have r := go e b.paths len small err num src.trace b.reach b.small src.short cost
    (mul_nonneg nn src.positive)
  refine ⟨Z,b.many,r.raise ?_ ?_⟩
  · apply (le_abs_self _).trans
    rw [← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    rw [Parameters.exitScale]
    exact mul_le_mul_of_nonneg_left b.cost (sq_nonneg _)
  · rw [Parameters.ballScale]
    exact mul_le_mul_of_nonneg_left b.volume (sq_nonneg _)

theorem produce (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), Template g β P → Possible g u z (M+ε) δ) :
    Produce.{v} u β P z M := by
  intro ε he
  obtain ⟨δ,d,b⟩ := h ε he
  filter_upwards [feasible.{v} d,b] with n go ok
  intro H E _ _ ρ ξ p g R s
  exact go s (ok _ s.template)

end Ten.Passage
end

#print axioms Ten.Passage.purseMono
#print axioms Ten.Passage.RichAt.raise
#print axioms Ten.Passage.Future.weak
#print axioms Ten.Passage.sourceStart
#print axioms Ten.Passage.Future.step
#print axioms Ten.Passage.futureFromVolumes
#print axioms Ten.Passage.allVolumes
#print axioms Ten.Passage.Parameters.exitScale
#print axioms Ten.Passage.Parameters.ballScale
#print axioms Ten.Passage.feasible
#print axioms Ten.Passage.produce
end
