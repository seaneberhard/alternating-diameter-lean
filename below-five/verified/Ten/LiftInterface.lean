import Ten.OpeningFromSeed

section
/-!
# Fibre counts for restricting injective tuples
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

open Ten.SquaresOfRows
variable {j : ℕ}
def continuations (e : Fin j ↪ Fin k) (x : Fin j ↪ Fin n) :=
  univ.filter fun y : Fin k ↪ Fin n => e.trans y = x

theorem countContinuous (e : Fin j ↪ Fin k) (x y : Fin j ↪ Fin n) :
    (continuations e x).card ≤ (continuations e y).card := by
  let σ := selectMove x y
  apply card_le_card_of_injOn (fun z => z.trans σ.toEmbedding)
  · intro z hz
    have a := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (e.trans z).trans σ.toEmbedding = y
    rw [a]
    exact Function.Embedding.ext (selectAt x y)
  intro z _ z' _ h
  exact Function.Embedding.ext fun i => σ.injective (congrArg (fun z : Fin k ↪ Fin n => z i) h)

theorem countContinuation (e : Fin j ↪ Fin k) (x : Fin j ↪ Fin n) :
    n.descFactorial j * (continuations e x).card = n.descFactorial k := by
  have u : (univ : Finset (Fin k ↪ Fin n)).card = ∑ y, (continuations e y).card :=
    card_eq_sum_card_fiberwise (f:=fun z => e.trans z) (fun _ _ => mem_univ _)
  have a (y : Fin j ↪ Fin n) : (continuations e y).card = (continuations e x).card :=
    le_antisymm (countContinuous e y x) (countContinuous e x y)
  simp_rw [a] at u
  rw [sum_const,smul_eq_mul,card_univ,card_univ,Fintype.card_embedding_eq,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at u
  exact u.symm

theorem extendInput (e : Fin j ↪ Fin k) (x : Fin j ↪ Fin n) (h : k ≤ n) :
    ∃ y : Fin k ↪ Fin n, e.trans y = x := by
  have pos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr h
  rw [← countContinuation e x] at pos
  obtain ⟨y,t⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  exact ⟨y,(mem_filter.mp t).2⟩

end Chain

end Ten.Passage
end

/-!
## Descending from one uniform tuple level to all smaller ones
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

variable {j : ℕ}
theorem sumContinuation (p : Law L) (e : Fin j ↪ Fin k) (x : Fin j ↪ Fin n)
    (y : Fin k ↪ Fin n) :
    ∑ z ∈ continuations e x, p.op k z y = p.op j x (e.trans y) := by
  simp only [Law.op,Twist.matrix,Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  have a (z : Fin k ↪ Fin n) : (∀ i, z i = g.val (y i)) ↔ z = y.trans g.val.toEmbedding :=
    ⟨fun h => Function.Embedding.ext h,fun h i => congrArg (fun z => z i) h⟩
  have b : (∀ i, x i = g.val ((e.trans y) i)) ↔ e.trans (y.trans g.val.toEmbedding) = x :=
    ⟨fun h => Function.Embedding.ext (fun i => (h i).symm),
      fun h i => (congrArg (fun z => z i) h).symm⟩
  simp only [a,b,sum_ite_eq',continuations,mem_filter,mem_univ,true_and]

theorem ratioContinuation (e : Fin j ↪ Fin k) (x : Fin j ↪ Fin n) (h : k ≤ n)
    (r : ℝ) : ((continuations e x).card:ℝ)*(r/(n.descFactorial k:ℝ)) = r/n.descFactorial j := by
  have a : 0 < (n.descFactorial k:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h)
  have b : (n.descFactorial j:ℝ)*(continuations e x).card = n.descFactorial k :=
    by exact_mod_cast countContinuation e x
  have m : 0 < (n.descFactorial j:ℝ) := pos_of_mul_pos_left (b.symm ▸ a) (Nat.cast_nonneg _)
  rw [← mul_div_assoc,div_eq_div_iff a.ne' m.ne',← b]
  ring

theorem fineSmaller (fine : FineAt p k δ) (h : k ≤ n) (le : j ≤ k) : FineAt p j δ := by
  intro x y
  let e := Fin.castLEEmb le
  obtain ⟨z,rfl⟩ := extendInput e y h
  rw [← sumContinuation]
  have l := sum_le_sum (s:=continuations e x) (fun i _ => (fine i z).1)
  have u := sum_le_sum (s:=continuations e x) (fun i _ => (fine i z).2)
  rw [sum_const,nsmul_eq_mul,ratioContinuation e x h] at l u
  exact ⟨l,u⟩

theorem accurateOfFine (fine : FineAt p k 0.0001) (h : k ≤ n) : Accurate p k := by
  intro j hj x y
  have b := fineSmaller fine h hj x y
  norm_num at b ⊢
  exact b

end Chain

end Ten.Passage
end

/-!
## A common interface for the tuple levels
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def Tuned (D : Law.Gauge L) (R : ℝ) (k : ℕ) :=
  ∃ p : Law L, p.inside D R ∧ FineAt p k (((n:ℝ)^(10*k))⁻¹)

theorem Tuned.raise (h : Tuned D R k) (e : R ≤ S) : Tuned D S k := by
  obtain ⟨p,t,f⟩ := h
  exact ⟨p,later t e,f⟩

theorem Tuned.lower (h : Tuned D R k) (np : 1 ≤ (n:ℝ)) (kn : k ≤ n) (le : t ≤ k) :
    Tuned D R t := by
  obtain ⟨p,c,f⟩ := h
  refine ⟨p,c,fineWeaken (fineSmaller f kn le) ?_⟩
  have pos := zero_lt_one.trans_le np
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_right₀ np (Nat.mul_le_mul_left 10 le)

theorem fineReverse (h : FineAt p k δ) : FineAt p.rev k δ := by
  intro x y
  rw [Law.op_rev,Matrix.conjTranspose_apply,star_trivial]
  exact h _ _

theorem Tuned.initial (h : Tuned D R (Start.first n)) (hn : 10000 ≤ n)
    (hn' : 1 ≤ Start.first n) (kn : Start.first n ≤ n) :
    ∃ p : Law L, Ready p D (R+R) := by
  obtain ⟨p,c,f⟩ := h
  have np : 10000 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have weak : FineAt p (Start.first n) 0.0001 := by
    refine fineWeaken f ?_
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have a : (n:ℝ) ≤ (n:ℝ)^(10*Start.first n) := le_self_pow₀ (by linarith) (by omega)
    linarith
  refine ⟨p.gram,p.gramSym,Law.inside_prod _ _ _ (Law.inside_rev _ _ c) c,?_⟩
  exact accurateOfFine (fineWeaken (fineProd (fineReverse weak) weak) (by norm_num)) kn

theorem PrecisePair.tuned (h : PrecisePair D R 60) (np : 1 ≤ (n:ℝ)) : Tuned D R 2 := by
  obtain ⟨p,_,c,f⟩ := h
  have pos := zero_lt_one.trans_le np
  refine ⟨p,c,fineWeaken f ?_⟩
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_right₀ np (by decide)

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.countContinuous
#print axioms Ten.Passage.Chain.countContinuation
#print axioms Ten.Passage.Chain.extendInput
#print axioms Ten.Passage.Chain.sumContinuation
#print axioms Ten.Passage.Chain.ratioContinuation
#print axioms Ten.Passage.Chain.fineSmaller
#print axioms Ten.Passage.Chain.accurateOfFine
#print axioms Ten.Passage.Chain.Tuned.raise
#print axioms Ten.Passage.Chain.Tuned.lower
#print axioms Ten.Passage.Chain.fineReverse
#print axioms Ten.Passage.Chain.Tuned.initial
#print axioms Ten.Passage.Chain.PrecisePair.tuned
end

section
/-!
# Small volume gives uniformity on any transportable tuple level
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def HoldsMany (D : Law.Gauge L) (S H : ℝ) :=
  ∃ Z : Finset L, H ≤ log (Z.card:ℝ) ∧ ∀ g ∈ Z, D.dist g ≤ S

theorem HoldsMany.raise (f : HoldsMany D R W) (e : R ≤ S) (v : V ≤ W) :
    HoldsMany D S V := by
  obtain ⟨Z,l,c⟩ := f
  exact ⟨Z,v.trans l,fun g h => (c g h).trans e⟩

def waitTime (H : ℝ) : ℕ := ⌈H/log 1.00001⌉₊
def buffer (H : ℝ) := 2*(waitTime H:ℝ)+1

theorem bufferOne (H : ℝ) : 1 ≤ buffer H := by
  unfold buffer
  exact le_add_of_nonneg_left (by positivity)

theorem slowBefore (A : ℕ → ℝ) (big : 1 ≤ A 0)
    (small : A (waitTime W) < (1.00001:ℝ)^waitTime W) :
    ∃ i < waitTime W, A (i+1) ≤ 1.00001*A i := by
  by_contra! miss
  have a (i : ℕ) (le : i ≤ waitTime W) : (1.00001:ℝ)^i ≤ A i := by
    induction i with
    | zero => simpa using big
    | succ i ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0:ℝ) ≤ 1.00001)).trans
        (miss i le).le
  exact small.not_ge (a _ le_rfl)

theorem smoothFromSmall (tr : Transport (ρ.gauge ξ) R k) (h : 0 ≤ R)
    (fit : buffer W*R ≤ S) (few : ¬ HoldsMany (ρ.gauge ξ) S W) :
    ∃ p : Law L, p.inside (ρ.gauge ξ) (buffer W*R) ∧ FineAt p k 0.0001 := by
  let A (m : ℕ) := level ρ ξ (2*m*R)
  have init : 1 ≤ A 0 := by
    have p := card_pos.mpr (ballMembers ρ ξ (le_refl (0:ℝ)))
    simp only [A,level,Nat.cast_zero,mul_zero,zero_mul]
    exact_mod_cast p
  have small : A (waitTime W) < (1.00001:ℝ)^waitTime W := by
    by_contra! ge
    apply few
    refine ⟨Centres.zone ρ ξ (2*(waitTime W:ℝ)*R),?_,fun g hg => (mem_filter.mp hg).2.trans ?_⟩
    · refine le_trans ?_ (log_le_log (by positivity) ge)
      rw [log_pow]
      exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<1.00001))).mp (Nat.le_ceil _)
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h) fit
  obtain ⟨m,le,slow⟩ := slowBefore A init small
  have e : level ρ ξ (R+(R+2*m*R)) ≤ 1.00001*level ρ ξ (2*m*R) := by
    unfold A at slow
    rw [Nat.cast_add,Nat.cast_one,show 2*((m:ℝ)+1)*R = R+(R+2*m*R) by ring] at slow
    exact slow
  obtain ⟨p,_,inside,fine⟩ := flatFine tr h (by positivity) e
  refine ⟨p,later inside ?_,fine⟩
  rw [show R+2*m*R = (2*(m:ℝ)+1)*R by ring]
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr le.le) (by norm_num)) le_rfl) h

end Chain

end Ten.Passage
end

/-!
## Uniform cost of precise marginals when transport costs are known
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def bill (n : ℕ) (k : ℕ) (W : ℝ) := ((reps n (10*k)+1:ℕ):ℝ)*buffer W

theorem billLower (n k : ℕ) (W : ℝ) : 1 ≤ bill n k W := by
  exact one_le_mul_of_one_le_of_one_le (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (reps n (10*k))])
    (bufferOne W)

theorem tune (tr : Transport (ρ.gauge ξ) R k) (h : 0 ≤ R) (hn : 0 < n)
    (fit : bill n k W*R ≤ S) (few : ¬ HoldsMany (ρ.gauge ξ) S W) :
    Tuned (ρ.gauge ξ) (bill n k W*R) k := by
  have a : 1 ≤ ((reps n (10*k)+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have b : buffer W*R ≤ S := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (zero_le_one.trans (bufferOne W)) a) h).trans fit
  obtain ⟨p,c,f⟩ := smoothFromSmall tr h b few
  rw [bill,mul_assoc]
  exact ⟨_,Law.inside_power _ _ c _,fineWeaken (finePower f _) (smallError hn _)⟩

theorem bufferBound (h : 1 ≤ W) : buffer W ≤ (2/log 1.00001+3)*W := by
  have b := Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans h)
    (log_pos (by norm_num : (1:ℝ)<1.00001)).le)
  unfold buffer waitTime
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith

theorem repsStart (h : 1 ≤ log (n:ℝ)) (le : k ≤ Start.first n) :
    ((reps n (10*k)+1:ℕ):ℝ) ≤ 20000000*log (n:ℝ)^3 := by
  have a : (k:ℝ) ≤ (1000*log (n:ℝ))^2+1 := (Nat.cast_le.mpr le).trans
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have b := Nat.ceil_lt_add_one (show 0 ≤ ((10*k:ℕ):ℝ)*log n from
    mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  unfold reps
  push_cast at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_right a (log_natCast_nonneg n),
    h,le_self_pow₀ h (by decide : (3:ℕ) ≠ 0)]

end Chain

end Ten.Passage
end

/-!
## A subpower scale for grouping consecutive tuple levels
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def sqrtLog (n : ℕ) := √(log (n:ℝ))
def scaleExp (n : ℕ) (C : ℝ) := exp (C*sqrtLog n)

theorem sqrtLog_nn (n : ℕ) : 0 ≤ sqrtLog n := sqrt_nonneg _
theorem sqrtLog_sq (n : ℕ) : sqrtLog n ^ 2 = log (n:ℝ) := sq_sqrt (log_natCast_nonneg n)

theorem sqrtLog_eventually (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ sqrtLog n := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (C^2))] with n q
  nlinarith only [q,sqrtLog_sq n,sqrtLog_nn n]

theorem scaleExp_pos (n : ℕ) (u : ℝ) : 0 < scaleExp n u := exp_pos _
theorem scaleExp_one (n : ℕ) (hu : 0 ≤ u) : 1 ≤ scaleExp n u :=
  one_le_exp (mul_nonneg hu (sqrtLog_nn n))
theorem scaleExp_mono (n : ℕ) (le : u ≤ s) : scaleExp n u ≤ scaleExp n s :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right le (sqrtLog_nn n))

theorem scaleExp_mul (n : ℕ) (x y : ℝ) :
    scaleExp n x * scaleExp n y = scaleExp n (x+y) := by
  rw [scaleExp,scaleExp,scaleExp,← exp_add,add_mul]

theorem scaleExp_power (n : ℕ) (x : ℝ) (k : ℕ) :
    scaleExp n x ^ k = scaleExp n (k*x) := by
  rw [scaleExp,scaleExp,← exp_nat_mul,mul_assoc]

theorem scaledBelow (hn : 0 < n) (h : x ≤ ε*sqrtLog n) :
    scaleExp n x ≤ (n:ℝ)^ε := by
  rw [scaleExp,rpow_def_of_pos (by positivity),exp_le_exp,← sqrtLog_sq]
  nlinarith only [mul_le_mul_of_nonneg_right h (sqrtLog_nn n)]

theorem scaleExp_small (x : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, scaleExp n x ≤ (n:ℝ)^ε := by
  filter_upwards [sqrtLog_eventually (x/ε),eventually_gt_atTop 0] with n h hn
  exact scaledBelow hn ((div_le_iff₀' he).mp h)

theorem scaleExp_constant (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ scaleExp n 1 := by
  filter_upwards [sqrtLog_eventually C] with n h
  rw [scaleExp,one_mul]
  exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem log_scale (n : ℕ) : log (n:ℝ) ≤ scaleExp n 2 := by
  have a : sqrtLog n ≤ exp (sqrtLog n) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [← sqrtLog_sq,scaleExp,two_mul,exp_add,← sq]
  exact pow_le_pow_left₀ (sqrtLog_nn n) a _

end Chain

end Ten.Passage
end

/-!
## A bound for all smoothing costs up to the starting height
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

theorem billCapped :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W : ℝ}, k ≤ Start.first n → 1 ≤ W →
      bill n k W ≤ scaleExp n 7*W := by
  filter_upwards [scaleExp_constant (20000000*(2/log 1.00001+3)),spaceFits] with n fit logn
  intro k W small w
  have h := repsStart logn.1 small
  have b : 0 ≤ buffer W := zero_le_one.trans (bufferOne W)
  have u : 0 ≤ 20000000*log (n:ℝ)^3 := by have := logn.1; positivity
  refine (mul_le_mul h (bufferBound w) b u).trans ?_
  rw [show 20000000*log (n:ℝ)^3*((2/log 1.00001+3)*W) =
    20000000*(2/log 1.00001+3)*log (n:ℝ)^3*W by ring]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans w)
  have t := mul_le_mul fit (pow_le_pow_left₀ (log_natCast_nonneg n) (log_scale n) 3)
    (pow_nonneg (log_natCast_nonneg n) 3) (scaleExp_pos n 1).le
  rw [scaleExp_power,scaleExp_mul] at t
  norm_num at t ⊢
  exact t

def CanSmooth (n : ℕ) : Prop := ∀ {k : ℕ} {W : ℝ}, k ≤ Start.first n → 1 ≤ W →
    bill n k W ≤ scaleExp n 7*W

theorem tuneBounded (tr : Transport (ρ.gauge ξ) R k) (h : 0 ≤ R) (hn : 0 < n)
    (sm : CanSmooth n) (small : k ≤ Start.first n) (large : 1 ≤ W)
    (fit : scaleExp n 7*W*R ≤ S) (few : ¬ HoldsMany (ρ.gauge ξ) S W) :
    Tuned (ρ.gauge ξ) (scaleExp n 7*W*R) k := by
  have le := mul_le_mul_of_nonneg_right (sm small large) h
  exact (tune tr h hn (le.trans fit) few).raise le

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.HoldsMany.raise
#print axioms Ten.Passage.Chain.bufferOne
#print axioms Ten.Passage.Chain.slowBefore
#print axioms Ten.Passage.Chain.smoothFromSmall
#print axioms Ten.Passage.Chain.billLower
#print axioms Ten.Passage.Chain.tune
#print axioms Ten.Passage.Chain.bufferBound
#print axioms Ten.Passage.Chain.repsStart
#print axioms Ten.Passage.Chain.sqrtLog_eventually
#print axioms Ten.Passage.Chain.scaleExp_mul
#print axioms Ten.Passage.Chain.scaleExp_power
#print axioms Ten.Passage.Chain.scaledBelow
#print axioms Ten.Passage.Chain.scaleExp_small
#print axioms Ten.Passage.Chain.scaleExp_constant
#print axioms Ten.Passage.Chain.log_scale
#print axioms Ten.Passage.Chain.billCapped
#print axioms Ten.Passage.Chain.tuneBounded
end

section
/-!
# One-point and two-point estimates at a common precision
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

theorem oneLetter (fine : FineAt p 2 0.0001) (hn : 2 ≤ n) (x y : Fin n) :
    0.999/(n:ℝ) ≤ prob p (fun g => g.val x = y) := by
  obtain ⟨a,h⟩ : ∃ a : Fin n, a ≠ x := by
    let := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega :
      1 < Fintype.card (Fin n))
    exact exists_ne x
  have b := splitEnter fine h {y}
  refine le_trans (le_trans ?_ b) (probMono p fun _ e => mem_singleton.mp e.2)
  have np : 1 < (n:ℝ) := by exact_mod_cast hn
  have m : 0 < (n:ℝ)-1 := by linarith
  rw [card_singleton,Nat.cast_one,show n.descFactorial 2 = (n-1)*n by
    simp [Nat.descFactorial_succ],Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  field_simp
  norm_num

theorem oneHit (fine : FineAt p 2 0.0001) (hn : 2 ≤ n) (x : Fin n)
    (U : Finset (Fin n)) :
    0.999*U.card/n ≤ prob p (fun g => g.val x ∈ U) := by
  have e : prob p (fun g => g.val x ∈ U) = ∑ y ∈ U, prob p (fun g => g.val x = y) := by
    rw [← Markers.probSum]
    exact congrArg (mean p) (funext fun _ => (singleSum _ _).symm)
  rw [e]
  refine le_trans ?_ (sum_le_sum (s:=U) fun y _ => oneLetter fine hn x y)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem twoHit (fine : FineAt p 2 0.0001) (hn : 2000 ≤ n)
    (ab : a₀ ≠ b₀) (U : Finset (Fin n)) :
    prob p (enters a₀ b₀ U U) ≤ 1.001*(U.card:ℝ)^2/(n:ℝ)^2 := by
  have np : 2000 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have m : 0 < (n:ℝ)-1 := by linarith
  refine (bothEnter fine ab U).trans ?_
  rw [show n.descFactorial 2 = (n-1)*n by simp [Nat.descFactorial_succ],
    Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,mul_comm (1.001:ℝ),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  field_simp
  linarith

end Chain

end Ten.Passage
end

/-!
## Concentration of the intersection on macroscopic sets
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def sizeMean (U : Finset (Fin n)) := (U.card:ℝ)^2/n
def kept (U : Finset (Fin n)) (g : L) := ((U.filter fun x => g.val x ∈ U).card:ℝ)

theorem keptLower (fine : FineAt p 2 0.0001) (hn : 2 ≤ n) (U : Finset (Fin n)) :
    0.999*sizeMean U ≤ mean p (kept U) := by
  have b := meanCountGe p U (fun x g => g.val x ∈ U) (fun x _ => oneHit fine hn x U)
  convert b using 1
  · unfold sizeMean
    ring
  · congr 1
    funext u
    unfold kept
    congr 2
    ext x
    simp only [mem_filter]

theorem keptPairs (fine : FineAt p 2 0.0001) (hn : 2000 ≤ n)
    (x : Fin n) (U : Finset (Fin n)) :
    ∑ y ∈ U, prob p (fun g => g.val x ∈ U ∧ g.val y ∈ U) ≤
      1+U.card*(1.001*(U.card:ℝ)^2/(n:ℝ)^2) := by
  have b (y : Fin n) : prob p (fun g => g.val x ∈ U ∧ g.val y ∈ U) ≤
      (if y=x then 1 else 0)+1.001*(U.card:ℝ)^2/(n:ℝ)^2 := by
    by_cases e : y=x
    · rw [ite_eq_left e]
      exact (meanUpper p fun _ => chanceLe _).trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right e,zero_add]
    exact twoHit fine hn (Ne.symm e) U
  refine (sum_le_sum (s:=U) (fun y _ => b y)).trans ?_
  rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
  split <;> linarith

theorem keptUpper (fine : FineAt p 2 0.0001) (hn : 2000 ≤ n) (U : Finset (Fin n)) :
    mean p (fun g => kept U g ^ 2) ≤ U.card+1.001*sizeMean U^2 := by
  have b := pairedSquares (σ:=p) (U:=U) (fun g => U.filter fun x => g.val x ∈ U)
    (fun x g => g.val x ∈ U) (fun _ _ => mem_filter) (fun x _ => keptPairs fine hn x U)
  refine le_trans ?_ (b.trans_eq (show _ = (U.card:ℝ)+1.001*sizeMean U^2 by unfold sizeMean;ring))
  exact le_rfl

theorem keptError (fine : FineAt p 2 0.0001) (hn : 2000 ≤ n) (U : Finset (Fin n)) :
    mean p (fun u => (kept U u - sizeMean U)^2) ≤ U.card+0.003*sizeMean U^2 := by
  have e (u : L) : (kept U u - sizeMean U)^2 =
      kept U u^2+(-2*sizeMean U)*kept U u+sizeMean U^2 := by ring
  simp_rw [e]
  rw [meanAdd,meanConst,meanAdd,meanScale]
  have a : 0 ≤ sizeMean U := by unfold sizeMean;positivity
  nlinarith only [keptUpper fine hn U,
    mul_le_mul_of_nonneg_left (keptLower fine (by omega) U) a]

end Chain

end Ten.Passage
end

/-!
## A short conjugator crossing a prescribed edge at density one quarter
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

theorem enoughMean {U : Finset (Fin n)} (hn : 10000000 ≤ (n:ℝ))
    (lo : 0.15*n ≤ (U.card:ℝ)) : 0 < sizeMean U ∧ (U.card:ℝ) ≤ 0.001*sizeMean U^2 := by
  have np : 0 < (n:ℝ) := by linarith
  have mp : 0 < (U.card:ℝ) := by linarith
  have m : 0.15*U.card ≤ sizeMean U := by
    unfold sizeMean
    rw [le_div_iff₀ np]
    nlinarith only [mul_le_mul_of_nonneg_left lo mp.le]
  constructor
  · linarith
  have w := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 0.15*U.card) m 2
  have u : 1000000 ≤ (U.card:ℝ) := by linarith
  linarith only [w,mul_le_mul_of_nonneg_left u mp.le,mp]

theorem crossMass (fine : FineAt p 2 0.0001) (hn : 2 ≤ n) (ab : a₀ ≠ b₀)
    (lo : 0.15*n ≤ (U.card:ℝ)) (hi : (U.card:ℝ) ≤ 0.25*n) :
    0.1 ≤ prob p (enters a₀ b₀ Uᶜ U) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have dp : 0 < (n.descFactorial 2:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have cap : (n.descFactorial 2:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.descFactorial_le_pow n 2
  have l : 0.75*n ≤ (n:ℝ)-U.card := by linarith
  refine le_trans ?_ (splitEnter fine ab U)
  rw [← mul_div_assoc,le_div_iff₀ dp]
  linarith only [mul_le_mul l lo (by positivity) (by linarith),cap,sq_nonneg (n:ℝ)]

theorem catchEdge (fine : FineAt p 2 0.0001) (hn : 10000000 ≤ n) (ab : a₀ ≠ b₀)
    (lo : 0.15*n ≤ (U.card:ℝ)) (hi : (U.card:ℝ) ≤ 0.25*n) :
    ∃ g : L, p.w g ≠ 0 ∧ enters a₀ b₀ Uᶜ U g ∧ kept U g ≤ 1.24*sizeMean U := by
  obtain ⟨pos,cheap⟩ := enoughMean (by exact_mod_cast hn) lo
  let F : L → Prop := enters a₀ b₀ Uᶜ U
  by_contra! miss
  have w : (0.24*sizeMean U)^2 * prob p F ≤
      mean p (fun g => (kept U g-sizeMean U)^2) := by
    rw [prob,← meanScale]
    apply meanOn
    intro g hg
    by_cases a : F g
    · rw [show chance (F g) = 1 by simp [chance,a],mul_one]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [miss g hg a]) _
    rw [show chance (F g) = 0 by simp [chance,a],mul_zero]
    exact sq_nonneg _
  have m := mul_le_mul_of_nonneg_left (crossMass fine (by omega) ab lo hi)
    (sq_nonneg (0.24*sizeMean U))
  linarith only [m.trans (w.trans (keptError fine (by omega) U)),cheap,sq_pos_of_pos pos]

end Chain

end Ten.Passage
end

/-!
## A quarter of the points must move in a hard instance
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

theorem pickQuarter (fine : FineAt p 2 0.0001) (hn : 10000000 ≤ n)
    (z : Perm (Fin n)) (ne : z ≠ 1) (lo : 0.15*n ≤ (z.support.card:ℝ))
    (hi : (z.support.card:ℝ) ≤ 0.25*n) :
    ∃ u : L, p.w u ≠ 0 ∧ compareAt z u.val ≠ 1 ∧
      ((compareAt z u.val).support.card:ℝ) ≤ 0.95*z.support.card := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (Perm.two_le_card_support_of_ne_one ne))
  obtain ⟨u,h,off,t⟩ := catchEdge fine hn (Ne.symm (Perm.mem_support.mp ha)) lo hi
  refine ⟨u,h,notOne (mem_compl.mp off.1) off.2,?_⟩
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have avg : sizeMean z.support ≤ 0.25*z.support.card := by
    rw [sizeMean,div_le_iff₀ pn]
    nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg z.support.card)]
  have u3 : ((compareAt z u.val).support.card:ℝ) ≤ 3*kept z.support u := by
    unfold kept
    exact_mod_cast tripleSize z u.val
  linarith only [u3,avg,t,Nat.cast_nonneg (α:=ℝ) z.support.card]

theorem quarterRule (fine : SmoothPair D R) (hn : 10000000 ≤ n) :
    Rule D (0.25*n) (100/97) R := by
  have small := pairRule (M:=0.15*n) (C:=100/97) fine (by norm_num)
    (by have : 10000000 ≤ (n:ℝ) := by exact_mod_cast hn
        linarith) le_rfl (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  obtain ⟨p,_,inside,f⟩ := fine
  intro g W d ne r m
  rcases le_total (g.val.support.card:ℝ) (0.15*n) with lo|hi
  · exact small g W d ne r lo
  obtain ⟨y,e,c,w⟩ := shortStep d (later inside r)
    (pickQuarter f hn _ (fun t => ne (Subtype.ext t)) hi m)
  exact ⟨y,e,c,.inr (by linarith only [w,Nat.cast_nonneg (α:=ℝ) y.val.support.card])⟩

def Quarter (D : Law.Gauge L) :=
  ∀ g : L, g ≠ 1 → D.dist g ≤ (n:ℝ)^(3.1:ℝ) → (n:ℝ) < 4*g.val.support.card

theorem Quarter.mobile (q : Quarter D) : Mobile D := by
  intro g e l
  linarith only [q g e l,Nat.cast_nonneg (α:=ℝ) n]

theorem quarterRequired :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E},
      Generated (ρ.gauge ξ) → Hard ρ ξ → Quarter (ρ.gauge ξ) := by
  obtain ⟨k,fit⟩ := pow_unbounded_of_one_lt (2:ℝ) (by norm_num : (1:ℝ)<100/97)
  filter_upwards [enterPairs.{v},reachFromPair (by norm_num : (0:ℝ)<0.3819),
    largePower (by norm_num : (0:ℝ)<0.1) (8^k),eventually_ge_atTop 10000000] with n start finish pay hn
  intro E _ _ ρ ξ gen hard g ne cheap
  by_contra! few
  obtain ⟨pair,trip⟩ := start gen
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have big : 10000000 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨z,off,e,t⟩ := repeatRule (by norm_num) (by positivity) (quarterRule pair hn)
    cheap ne (by linarith) k
  have sm : (z.val.support.card:ℝ) ≤ 0.15*n := by
    rcases t with j|j
    · have a : (z.val.support.card:ℝ) ≤ 3 := by exact_mod_cast j
      linarith only [big,a]
    linarith only [mul_le_mul_of_nonneg_right fit.le (Nat.cast_nonneg z.val.support.card),few,j,pn]
  have up : (n:ℝ)^(3.1:ℝ) ≤ (n:ℝ)^(3.2:ℝ) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have price : (ρ.gauge ξ).dist z ≤ (n:ℝ)^(3.2:ℝ) := by
    rw [show (3.2:ℝ)=0.1+3.1 by norm_num,rpow_add pn]
    exact e.trans (mul_le_mul_of_nonneg_right pay (by positivity))
  have a := finish (by positivity) (pair.raise up) (show Triples (ρ.gauge ξ) ((n:ℝ)^(3.2:ℝ)) by
    intro i j h k₁ k₂ k₃ src dst
    obtain ⟨g,c,b⟩ := trip i j h k₁ k₂ k₃ src dst
    exact ⟨g,c.trans up,b⟩) off price sm
  apply hard.bad
  left
  intro y hy
  rw [capAdd pn,show (4.0819:ℝ)+ -(1/2) = 0.3819+3.2 by norm_num,cap,rpow_add pn]
  exact pow_le_pow_left₀ (norm_nonneg _) (a y hy) _

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.oneLetter
#print axioms Ten.Passage.Chain.oneHit
#print axioms Ten.Passage.Chain.twoHit
#print axioms Ten.Passage.Chain.keptLower
#print axioms Ten.Passage.Chain.keptPairs
#print axioms Ten.Passage.Chain.keptUpper
#print axioms Ten.Passage.Chain.keptError
#print axioms Ten.Passage.Chain.enoughMean
#print axioms Ten.Passage.Chain.crossMass
#print axioms Ten.Passage.Chain.catchEdge
#print axioms Ten.Passage.Chain.pickQuarter
#print axioms Ten.Passage.Chain.quarterRule
#print axioms Ten.Passage.Chain.Quarter.mobile
#print axioms Ten.Passage.Chain.quarterRequired
end

section
/-!
# A sufficient pair-to-tuple estimate under the quarter bound
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def FullLift (D : Law.Gauge L) : Prop :=
  ∀ s : ℝ, 1 ≤ s → s ≤ 3.02 → Tuned D ((n:ℝ)^s) 2 →
    Tuned D ((n:ℝ)^(s+0.00000018)) (Start.first n)

theorem fullEnough :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L},
      FullLift D → LiftPrecise D := by
  filter_upwards [largePower (by norm_num : (0:ℝ)<0.00000002) 2,
    firstSize,eventually_ge_atTop 10000] with n cap k hn
  intro L D h s lo hi pair
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have pos := zero_lt_one.trans_le np
  obtain ⟨p,c⟩ := (h s lo hi (pair.tuned np)).initial hn (by have := k.1; omega) k.2.1
  refine ⟨p,c.enlarge ?_⟩
  rw [← two_mul,show s+0.0000002=0.00000002+(s+0.00000018) by ring,rpow_add pos 0.00000002 (s+0.00000018)]
  exact mul_le_mul_of_nonneg_right cap (by positivity)

def LiftOnHard : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ →
    Quarter (ρ.gauge ξ) → RichSeed (ρ.gauge ξ) → FullLift (ρ.gauge ξ)

theorem fromQuarter (growth : WordGrowth) (lift : LiftOnHard.{v}) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ →
      Quarter (ρ.gauge ξ) ∧ Opened ρ ξ := by
  filter_upwards [richFromWords.{v} growth,quarterRequired.{v},growthEnough,lift,
    fullEnough,liftCoarse,inputWithGrowth.{v},opening.{v},remaining.{v}]
    with n get move enough up full cheap give start next
  intro E _ _ ρ ξ gen hard
  have size := get rfl gen hard
  have q := move gen hard
  have h := give gen hard (enough size) (cheap (full (up gen hard q size)))
  obtain ⟨quiet,base⟩ := start h hard
  exact ⟨q,q.mobile,size,h,quiet,base,fun _ => next h hard⟩

def AfterOpening : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ →
    Quarter (ρ.gauge ξ) → Opened ρ ξ → False

theorem conditionalTest (growth : WordGrowth) (lift : LiftOnHard.{v}) (close : AfterOpening.{v}) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Goal ρ ξ 4.0819 := by
  filter_upwards [fromQuarter growth lift,close] with n run done
  intro E _ _ ρ ξ gen
  by_contra h
  have hard : Hard ρ ξ := ⟨le_rfl,h⟩
  exact (run gen hard).elim (done gen hard)

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.fullEnough
#print axioms Ten.Passage.Chain.fromQuarter
#print axioms Ten.Passage.Chain.conditionalTest
end
