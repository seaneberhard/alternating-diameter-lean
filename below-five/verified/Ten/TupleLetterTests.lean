import Ten.LiftInterface

section
/-!
# How many local transports are needed in the small-volume case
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

def blockH (n : ℕ) := ⌊sqrtLog n/10⌋₊
def repetitionsH (n : ℕ) := ⌊sqrtLog n/10^16⌋₊
def targetH (n : ℕ) :=
  max (4+blockH n) (⌈1000*log (n:ℝ)/log (log n)⌉₊+1)

theorem largeSecondLog (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ log (log (n:ℝ)) := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact t.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop C))

theorem blockSizes (hn : 10^20 ≤ sqrtLog n) :
    4 ≤ blockH n ∧ 2 ≤ repetitionsH n ∧ sqrtLog n ≤ 20*blockH n ∧
    sqrtLog n ≤ 2*10^16*repetitionsH n ∧ (blockH n:ℝ) ≤ sqrtLog n/10 ∧
    (repetitionsH n:ℝ) ≤ sqrtLog n/10^16 := by
  have a : sqrtLog n/10 < (blockH n:ℝ)+1 := Nat.lt_floor_add_one _
  have b : sqrtLog n/10^16 < (repetitionsH n:ℝ)+1 := Nat.lt_floor_add_one _
  have c : 4 ≤ (blockH n:ℝ) := by linarith
  have d : 2 ≤ (repetitionsH n:ℝ) := by linarith
  have pos := sqrtLog_nn n
  exact ⟨by exact_mod_cast c,by exact_mod_cast d,by linarith,by linarith,
    Nat.floor_le (by positivity),Nat.floor_le (by positivity)⟩

theorem enoughBlocks (hn : 10^20 ≤ sqrtLog n) (big : 10^24 ≤ log (log (n:ℝ))) :
    targetH n ≤ repetitionsH n * blockH n := by
  obtain ⟨a,b,h,j,_,_⟩ := blockSizes hn
  apply max_le
  · exact le_trans (by omega : 4+blockH n ≤ 2*blockH n) (Nat.mul_le_mul_right _ b)
  have z := mul_le_mul j h (sqrtLog_nn n) ((sqrtLog_nn n).trans j)
  rw [← sq,sqrtLog_sq] at z
  have c : 0 < log (log (n:ℝ)) := by linarith
  have cost : 1000*log (n:ℝ)/log (log n) ≤ ((repetitionsH n:ℝ)*blockH n)/2 := by
    rw [div_le_iff₀ c]
    linarith only [z,mul_le_mul_of_nonneg_left big
      (show 0 ≤ (repetitionsH n:ℝ)*blockH n by positivity),log_natCast_nonneg n]
  have round := Nat.ceil_lt_add_one (show 0 ≤ 1000*log (n:ℝ)/log (log n) from
    div_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg _)) c.le)
  have low : (2:ℝ)*4 ≤ (repetitionsH n:ℝ)*blockH n := by exact_mod_cast Nat.mul_le_mul b a
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  linarith only [round,cost,low]

theorem targetStart (hn : 10^20 ≤ sqrtLog n) (big : 10^24 ≤ log (log (n:ℝ))) :
    targetH n ≤ Start.first n := by
  refine (enoughBlocks hn big).trans ?_
  obtain ⟨_,_,_,_,a,b⟩ := blockSizes hn
  have p := sqrtLog_nn n
  have u : (repetitionsH n:ℝ)*blockH n ≤ log n := by
    rw [← sqrtLog_sq]
    exact (mul_le_mul (by linarith : (repetitionsH n:ℝ) ≤ sqrtLog n)
      (by linarith : (blockH n:ℝ) ≤ sqrtLog n) (Nat.cast_nonneg _) p).trans_eq (sq _).symm
  have one : 1 ≤ log (n:ℝ) := by rw [← sqrtLog_sq];nlinarith
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact le_trans (u.trans (by nlinarith : log (n:ℝ) ≤ (1000*log (n:ℝ))^2)) (Nat.le_ceil _)

end Chain

end Ten.Passage
end

/-!
## The two volume thresholds and the budget for lifting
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

def allowance (n : ℕ) := (n:ℝ)^(0.00000001:ℝ)
def pathCost (n : ℕ) := scaleExp n 1000000
def middleSize (n : ℕ) := scaleExp n 10000
def blockCost (n : ℕ) := scaleExp n 2000000

def indexed (n i : ℕ) (R : ℝ) := allowance n ^ i * R

theorem allowance_ge (hn : 1 ≤ (n:ℝ)) : 1 ≤ allowance n := one_le_rpow hn (by norm_num)
theorem path_ge (n : ℕ) : 1 ≤ pathCost n := scaleExp_one _ (by norm_num)
theorem middle_ge (n : ℕ) : 1 ≤ middleSize n := scaleExp_one _ (by norm_num)
theorem block_ge (n : ℕ) : 1 ≤ blockCost n := scaleExp_one _ (by norm_num)

theorem allBlocksCost (hn : 10^20 ≤ sqrtLog n) (pos : 0 < n) :
    blockCost n ^ repetitionsH n ≤ allowance n := by
  rw [blockCost,scaleExp_power]
  apply scaledBelow pos
  linarith only [(blockSizes hn).2.2.2.2.2,sqrtLog_nn n]

theorem index_mono (hn : 1 ≤ (n:ℝ)) (r : 0 ≤ R) (le : k ≤ t) :
    indexed n k R ≤ indexed n t R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (allowance_ge hn) le) r

theorem index_start (hn : 1 ≤ (n:ℝ)) (r : 0 ≤ R) (k : ℕ) : R ≤ indexed n k R :=
  le_mul_of_one_le_left r (one_le_pow₀ (allowance_ge hn))

theorem index_inc (n k : ℕ) (R : ℝ) : allowance n*indexed n k R = indexed n (k+1) R := by
  rw [indexed,indexed,pow_succ',mul_assoc]

theorem index_power (hn : 0 < (n:ℝ)) (k : ℕ) (s : ℝ) :
    indexed n k ((n:ℝ)^s) = (n:ℝ)^(s+k*0.00000001) := by
  rw [indexed,allowance,← rpow_mul_natCast hn.le,← rpow_add hn,
    mul_comm (0.00000001:ℝ),add_comm]

theorem earlyFee (q : blockCost n ≤ allowance n) (h : 0 ≤ R) :
    scaleExp n 7*allowance n*(pathCost n*R) ≤ indexed n 2 R := by
  have e : scaleExp n 7*pathCost n ≤ allowance n := by
    rw [pathCost,scaleExp_mul]
    exact le_trans (scaleExp_mono n (by norm_num : (7:ℝ)+1000000 ≤ 2000000)) q
  rw [indexed,sq,show scaleExp n 7*allowance n*(pathCost n*R) =
    (scaleExp n 7*pathCost n)*allowance n*R by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
    (zero_le_one.trans ((block_ge n).trans q))) h

theorem laterFee (n : ℕ) (h : 0 ≤ R) :
    scaleExp n 7*middleSize n*(pathCost n*R) ≤ blockCost n*R := by
  rw [← mul_assoc,middleSize,pathCost,blockCost,scaleExp_mul,scaleExp_mul]
  exact mul_le_mul_of_nonneg_right (scaleExp_mono _ (by norm_num)) h

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.largeSecondLog
#print axioms Ten.Passage.Chain.blockSizes
#print axioms Ten.Passage.Chain.enoughBlocks
#print axioms Ten.Passage.Chain.targetStart
#print axioms Ten.Passage.Chain.allBlocksCost
#print axioms Ten.Passage.Chain.index_mono
#print axioms Ten.Passage.Chain.index_start
#print axioms Ten.Passage.Chain.index_inc
#print axioms Ten.Passage.Chain.index_power
#print axioms Ten.Passage.Chain.earlyFee
#print axioms Ten.Passage.Chain.laterFee
end

section
/-!
# The four estimates used in the tuple lift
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

structure LiftRoom (n : ℕ) : Prop where
  large : 1 ≤ (n:ℝ)
  width : 4 ≤ blockH n
  endFits : targetH n ≤ Start.first n
  last : Start.first n ≤ n
  steps : targetH n ≤ repetitionsH n * blockH n
  price : blockCost n ≤ allowance n
  total : blockCost n ^ repetitionsH n ≤ allowance n
  smooth : CanSmooth n

theorem roomForLift : ∀ᶠ n : ℕ in atTop, LiftRoom n := by
  filter_upwards [eventually_ge_atTop 1,sqrtLog_eventually (10^20),
    largeSecondLog (10^24),firstSize,scaleExp_small 2000000 (by norm_num : (0:ℝ)<0.00000001),
    billCapped] with n hn h l f e b
  exact ⟨by exact_mod_cast hn,(blockSizes h).1,targetStart h l,f.2.1,enoughBlocks h l,e,
    allBlocksCost h hn,b⟩

def localLevels (n k t : ℕ) : Prop :=
  (k=2 ∧ t=3) ∨ (k=3 ∧ t=4) ∨
  (4 ≤ k ∧ k ≤ t ∧ t ≤ k+blockH n ∧ t ≤ targetH n)

def LocalRoute (D : Law.Gauge L) :=
  ∀ {k t : ℕ} {R : ℝ}, (n:ℝ)^(1.00000005:ℝ) ≤ R → R ≤ (n:ℝ)^(3.03:ℝ) →
    localLevels n k t → Tuned D R k → Transport D (pathCost n*R) t

def ManyToLevel (D : Law.Gauge L) (H : ℝ) (k : ℕ) :=
  ∀ {R : ℝ}, (n:ℝ)^(1.00000005:ℝ) ≤ R → R ≤ (n:ℝ)^(3.03:ℝ) → HoldsMany D R H → Tuned D R k →
    Tuned D (allowance n*R) (Start.first n)

structure Lifting (D : Law.Gauge L) : Prop where
  walk : LocalRoute D
  high : ManyToLevel D (allowance n) 2
  medium : ManyToLevel D (middleSize n) (4+blockH n)
  last : ManyToLevel D (log (n:ℝ)^(3.5:ℝ)) (targetH n)

theorem lowToWidth : 4+blockH n ≤ targetH n := le_max_left _ _

theorem localEnd (route : localLevels n k t) : t ≤ targetH n := by
  have a := lowToWidth (n:=n)
  rcases route with h|h|h <;> omega

theorem liftOne (m : LiftRoom n) (route : LocalRoute (ρ.gauge ξ))
    (lo : (n:ℝ)^(1.00000005:ℝ) ≤ R) (hi : R ≤ (n:ℝ)^(3.03:ℝ)) (h : localLevels n k t)
    (p : Tuned (ρ.gauge ξ) R k) (large : 1 ≤ W)
    (cost : scaleExp n 7*W*(pathCost n*R) ≤ V) (v : V ≤ S)
    (few : ¬ HoldsMany (ρ.gauge ξ) S W) : Tuned (ρ.gauge ξ) V t := by
  have np : 0 < n := by exact_mod_cast (show 1 ≤ (n:ℝ) from m.large)
  have a : 0 ≤ pathCost n*R := mul_nonneg (zero_le_one.trans (path_ge _)) ((rpow_nonneg (Nat.cast_nonneg _) _).trans lo)
  exact (tuneBounded (route lo hi h p) a np m.smooth ((localEnd h).trans m.endFits)
    large (cost.trans v) few).raise cost

end Chain

end Ten.Passage
end

/-!
## Three stages to the first growing block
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

theorem index_combine (n i j : ℕ) (R : ℝ) :
    indexed n i (indexed n j R) = indexed n (i+j) R := by
  rw [indexed,indexed,indexed,pow_add,mul_assoc]

theorem firstAdvance {i : ℕ} (m : LiftRoom n) (route : LocalRoute (ρ.gauge ξ))
    (lo : (n:ℝ)^(1.00000005:ℝ) ≤ R) (hi : S ≤ (n:ℝ)^(3.03:ℝ)) (h : localLevels n k t)
    (p : Tuned (ρ.gauge ξ) (indexed n i R) k) (cap : indexed n (2+i) R ≤ S)
    (few : ¬ HoldsMany (ρ.gauge ξ) S (allowance n)) :
    Tuned (ρ.gauge ξ) (indexed n (2+i) R) t := by
  have a := (rpow_nonneg (Nat.cast_nonneg _) _).trans lo
  have b := index_start m.large a i
  have c := (index_mono m.large a (by omega : i ≤ 2+i)).trans cap
  exact liftOne m route (lo.trans b) (c.trans hi) h p (allowance_ge m.large)
    ((earlyFee m.price (a.trans b)).trans_eq (index_combine _ _ _ _)) cap few

theorem firstThree (m : LiftRoom n) (route : LocalRoute (ρ.gauge ξ))
    (lo : (n:ℝ)^(1.00000005:ℝ) ≤ R) (hi : S ≤ (n:ℝ)^(3.03:ℝ))
    (p : Tuned (ρ.gauge ξ) R 2) (cap : indexed n 6 R ≤ S)
    (few : ¬ HoldsMany (ρ.gauge ξ) S (allowance n)) :
    Tuned (ρ.gauge ξ) (indexed n 6 R) (4+blockH n) := by
  have a := (rpow_nonneg (Nat.cast_nonneg _) _).trans lo
  have c (j : ℕ) (h : j ≤ 6) := (index_mono m.large a h).trans cap
  have zero : Tuned (ρ.gauge ξ) (indexed n 0 R) 2 := by simpa [indexed] using p
  have one := firstAdvance (t:=3) m route lo hi (.inl ⟨rfl,rfl⟩) zero (c _ (by decide)) few
  have two := firstAdvance (t:=4) m route lo hi (.inr (.inl ⟨rfl,rfl⟩)) one (c _ (by decide)) few
  exact firstAdvance m route lo hi (.inr (.inr ⟨le_rfl,Nat.le_add_right _ _,le_rfl,
    lowToWidth⟩)) two cap few

end Chain

end Ten.Passage
end

/-!
## Iteration with a fixed radius cap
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

def reachedH (n j : ℕ) := min (4+blockH n+j*blockH n) (targetH n)

theorem localNext (n j : ℕ) : localLevels n (reachedH n j) (reachedH n (j+1)) := by
  right
  right
  have q := lowToWidth (n:=n)
  unfold reachedH
  rw [Nat.succ_mul]
  omega

theorem allAdvances (m : LiftRoom n) (route : LocalRoute (ρ.gauge ξ))
    (lo : (n:ℝ)^(1.00000005:ℝ) ≤ R) (hi : S ≤ (n:ℝ)^(3.03:ℝ))
    (p : Tuned (ρ.gauge ξ) R (4+blockH n)) (cap : allowance n*R ≤ S)
    (few : ¬ HoldsMany (ρ.gauge ξ) S (middleSize n)) :
    Tuned (ρ.gauge ξ) S (targetH n) := by
  have a := (rpow_nonneg (Nat.cast_nonneg _) _).trans lo
  have u (j : ℕ) (h : j ≤ repetitionsH n) : blockCost n^j*R ≤ S :=
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (block_ge _) h).trans m.total) a).trans cap
  have e (j : ℕ) (h : j ≤ repetitionsH n) :
      Tuned (ρ.gauge ξ) (blockCost n ^ j*R) (reachedH n j) := by
    induction j with
    | zero =>
      rw [reachedH,zero_mul,add_zero,min_eq_left lowToWidth,pow_zero,one_mul]
      exact p
    | succ j ih =>
      have grow := le_mul_of_one_le_left a (one_le_pow₀ (block_ge n) (n:=j))
      apply liftOne m route (lo.trans grow) ((u j (by omega)).trans hi)
        (localNext n j) (ih (by omega)) (middle_ge n) _ (u _ h) few
      rw [pow_succ',mul_assoc (blockCost n)]
      exact laterFee n (a.trans grow)
  have f := (e _ le_rfl).raise (u _ le_rfl)
  rw [reachedH,min_eq_right (by have := m.steps;omega)] at f
  exact f

end Chain

end Ten.Passage
end

/-!
## Combining the three volume ranges without losing a fixed exponent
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

theorem RichSeed.holds (seed : RichSeed D) (hn : 1 ≤ (n:ℝ)) (e : (n:ℝ) ≤ S) :
    HoldsMany D S (log (n:ℝ)^(3.5:ℝ)) := by
  obtain ⟨z,c,h⟩ := seed
  have u : seedRadius n ≤ (n:ℝ) :=
    rpow_le_self_of_one_le hn (by norm_num)
  exact ⟨z,c,fun g hg => (h g hg).trans (u.trans e)⟩

theorem allRanges (m : LiftRoom n) (lift : Lifting (ρ.gauge ξ)) (seed : RichSeed (ρ.gauge ξ))
    (lo : (n:ℝ)^(1.00000005:ℝ) ≤ R) (hi : S ≤ (n:ℝ)^(3.03:ℝ)) (cap : indexed n 7 R ≤ S)
    (pair : Tuned (ρ.gauge ξ) R 2) : Tuned (ρ.gauge ξ) (allowance n*S) (Start.first n) := by
  have pos := (rpow_nonneg (Nat.cast_nonneg _) _).trans lo
  have rs := (index_start m.large pos 7).trans cap
  have lt := lo.trans rs
  by_cases large : HoldsMany (ρ.gauge ξ) S (allowance n)
  · exact lift.high lt hi large (pair.raise rs)
  have d := (index_mono m.large pos (by decide : 6 ≤ 7)).trans cap
  have width := firstThree m lift.walk lo hi pair d large
  by_cases mid : HoldsMany (ρ.gauge ξ) S (middleSize n)
  · exact lift.medium lt hi mid (width.raise d)
  refine lift.last lt hi (seed.holds m.large ((self_le_rpow_of_one_le m.large (by norm_num)).trans lt))
    (allAdvances m lift.walk (lo.trans (index_start m.large pos 6)) hi width ?_ mid)
  rw [index_inc]
  exact cap

theorem Lifting.full (m : LiftRoom n) (lift : Lifting (ρ.gauge ξ)) (seed : RichSeed (ρ.gauge ξ)) :
    FullLift (ρ.gauge ξ) := by
  intro s lo hi pair
  have hn := m.large
  have pos := zero_lt_one.trans_le hn
  have cap : indexed n 7 ((n:ℝ)^(s+0.00000005)) ≤ (n:ℝ)^(3.03:ℝ) := by
    rw [index_power pos]
    exact rpow_le_rpow_of_exponent_le hn (by push_cast;linarith)
  have t := allRanges m lift seed
    (rpow_le_rpow_of_exponent_le hn (by linarith : (1.00000005:ℝ) ≤ s+0.00000005)) cap le_rfl
    (pair.raise (rpow_le_rpow_of_exponent_le hn (by linarith)))
  rw [index_inc,index_power pos] at t
  exact t.raise (rpow_le_rpow_of_exponent_le hn (by push_cast;linarith))

def LocalEstimates : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ →
    Quarter (ρ.gauge ξ) → RichSeed (ρ.gauge ξ) → Lifting (ρ.gauge ξ)

theorem liftFromEstimates (tests : LocalEstimates.{v}) : LiftOnHard.{v} := by
  filter_upwards [roomForLift,tests] with n m t
  intro E _ _ ρ ξ gen h q v
  exact (t gen h q v).full m v

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.roomForLift
#print axioms Ten.Passage.Chain.lowToWidth
#print axioms Ten.Passage.Chain.localEnd
#print axioms Ten.Passage.Chain.liftOne
#print axioms Ten.Passage.Chain.index_combine
#print axioms Ten.Passage.Chain.firstAdvance
#print axioms Ten.Passage.Chain.firstThree
#print axioms Ten.Passage.Chain.localNext
#print axioms Ten.Passage.Chain.allAdvances
#print axioms Ten.Passage.Chain.RichSeed.holds
#print axioms Ten.Passage.Chain.allRanges
#print axioms Ten.Passage.Chain.Lifting.full
#print axioms Ten.Passage.Chain.liftFromEstimates
end

section
/-!
# A choice of comparison degree for the weighted gap estimate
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

def JumpAt (n k t : ℕ) (H : ℝ) : Prop :=
  2 ≤ k ∧ k < t ∧ ∃ (m : ℕ) (η : ℝ), t < m ∧ 3*m ≤ n ∧
    (n:ℝ)^m * exp (-H) ≤ 1/6 ∧ 20 ≤ ((k:ℝ)-1)*η ∧ (t:ℝ)/m ≤ (n:ℝ)^(-η)

theorem jumpOfSize (hn : 1 ≤ (n:ℝ)) (hl : 1 ≤ log (n:ℝ)) (hk : 2 ≤ k)
    (kt : k < t) (he : 0 ≤ ε) (fee : 20 ≤ ((k:ℝ)-1)*ε)
    (paid : 16*(t:ℝ)*log (n:ℝ)*(n:ℝ)^ε ≤ W) (enough : W ≤ n) : JumpAt n k t W := by
  let m := ⌈(t:ℝ)*(n:ℝ)^ε⌉₊+1
  have h : 1 ≤ (n:ℝ)^ε := one_le_rpow hn he
  have q := le_mul_of_one_le_right (Nat.cast_nonneg t (α:=ℝ)) h
  have j : t < m := Nat.lt_succ_of_le (Nat.cast_le (α:=ℝ) |>.mp (q.trans (Nat.le_ceil _)))
  have pp := zero_lt_one.trans_le hn
  have low : 1 ≤ (t:ℝ)*(n:ℝ)^ε := le_trans (by exact_mod_cast (show 1 ≤ t by omega)) q
  have big : (t:ℝ)*(n:ℝ)^ε ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have top : (m:ℝ) ≤ 3*((t:ℝ)*(n:ℝ)^ε) := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans low),low]
  have a := le_mul_of_one_le_right (zero_le_one.trans low) hl
  refine ⟨hk,kt,m,ε,j,?_,?_,fee,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [top,a,paid,enough,low]
  · have six : log 6 ≤ 5 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
    rw [← exp_log (show 0 < (n:ℝ)^m by positivity),← exp_add,log_pow,
      one_div,← exp_log (by norm_num : (0:ℝ)<6),← exp_neg,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right top (zero_le_one.trans hl),a,paid,low,six]
  have mp : 0 < (m:ℝ) := zero_lt_one.trans_le (low.trans big)
  rw [rpow_neg pp.le,div_le_iff₀ mp,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact big

theorem firstLengths (hn : 1 ≤ log (n:ℝ)) :
    1000000*(log (n:ℝ))^2 ≤ (Start.first n:ℝ) ∧
    (Start.first n:ℝ) ≤ 2000000*(log (n:ℝ))^2 := by
  unfold Start.first
  constructor
  · exact le_trans (by apply le_of_eq;ring : 1000000*log (n:ℝ)^2 ≤ (1000*log (n:ℝ))^2)
      (Nat.le_ceil _)
  nlinarith only [hn,Nat.ceil_lt_add_one (sq_nonneg (1000*log (n:ℝ)))]

end Chain

end Ten.Passage
end

/-!
## Three choices of the entropy threshold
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

def fixedK : ℕ := 10000000000

theorem targetBelow :
    ∀ᶠ n : ℕ in atTop, targetH n < Start.first n ∧ fixedK < Start.first n := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sqrtLog_eventually (10^20),largeSecondLog (10^24),
    t.eventually (eventually_ge_atTop 10000)] with n hn h l
  have f := (firstLengths (show 1 ≤ log (n:ℝ) by linarith)).1
  constructor
  · obtain ⟨_,_,_,_,a,b⟩ := blockSizes hn
    refine lt_of_le_of_lt (enoughBlocks hn h) ?_
    have p := sqrtLog_nn n
    have u : (repetitionsH n:ℝ)*blockH n ≤ log n := by
      rw [← sqrtLog_sq]
      exact (mul_le_mul (by linarith : (repetitionsH n:ℝ) ≤ sqrtLog n)
        (by linarith : (blockH n:ℝ) ≤ sqrtLog n) (Nat.cast_nonneg _) p).trans_eq (sq _).symm
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    nlinarith only [u,l,f]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  unfold fixedK
  push_cast
  nlinarith only [l,f]

theorem jumpOfLog (hn : 1 ≤ (n:ℝ)) (hl : 1 ≤ log (n:ℝ)) (hk : 2 ≤ k)
    (kt : k < Start.first n) (he : 0 ≤ ε) (fee : 20 ≤ ((k:ℝ)-1)*ε)
    (paid : 32000000*log (n:ℝ)^3*(n:ℝ)^ε ≤ W) (enough : W ≤ n) :
    JumpAt n k (Start.first n) W := by
  apply jumpOfSize hn hl hk kt he fee _ enough
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) paid
  linarith only [mul_le_mul_of_nonneg_right (firstLengths hl).2 (zero_le_one.trans hl)]

theorem jumpHigh :
    ∀ᶠ n : ℕ in atTop, JumpAt n fixedK (Start.first n) (allowance n) := by
  filter_upwards [polylog (by norm_num : (0:ℝ)<0.000000006) 32000000 3,targetBelow,
    eventually_ge_atTop 4] with n b t hn
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply jumpOfLog l (highLog hn) (by decide) t.2
    (by norm_num : (0:ℝ) ≤ 0.000000004) (by norm_num [fixedK]) _
    (rpow_le_self_of_one_le l (by norm_num))
  exact le_trans (mul_le_mul_of_nonneg_right b (by positivity))
    (by rw [← rpow_add (zero_lt_one.trans_le l)];norm_num [allowance])

theorem jumpMiddle :
    ∀ᶠ n : ℕ in atTop, JumpAt n (4+blockH n) (Start.first n) (middleSize n) := by
  filter_upwards [targetBelow,sqrtLog_eventually (10^20),scaleExp_constant 32000000,
    scaleExp_small 10000 (by norm_num : (0:ℝ)<1),eventually_ge_atTop 4] with n t h c cap hn
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have p : 0 < sqrtLog n := by linarith
  rw [rpow_one] at cap
  apply jumpOfLog l (highLog hn) (by omega) (lowToWidth.trans_lt t.1)
    (show 0 ≤ 1000/sqrtLog n by positivity) _ _ cap
  · rw [← mul_div_assoc,le_div_iff₀ p]
    push_cast
    linarith only [(blockSizes h).2.2.1,sqrtLog_nn n]
  have e : (n:ℝ)^(1000/sqrtLog n) = scaleExp n 1000 := by
    rw [rpow_def_of_pos (zero_lt_one.trans_le l),← sqrtLog_sq,scaleExp]
    congr 1
    field_simp
  have d := mul_le_mul c (pow_le_pow_left₀ (log_natCast_nonneg n) (log_scale n) 3)
    (pow_nonneg (log_natCast_nonneg n) 3) (scaleExp_pos n 1).le
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_right d (scaleExp_pos _ _).le) ?_
  rw [scaleExp_power,scaleExp_mul,scaleExp_mul]
  exact scaleExp_mono _ (by norm_num)

end Chain

end Ten.Passage
end

/-!
## The last jump from order log n / log log n and the full range of parameters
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

theorem jumpLast :
    ∀ᶠ n : ℕ in atTop, JumpAt n (targetH n) (Start.first n) (log (n:ℝ)^(3.5:ℝ)) := by
  filter_upwards [targetBelow,largeSecondLog 1,eventually_ge_atTop 4,
    logBudget 32000000 (by norm_num : (3.25:ℝ)<3.5),
    polylog (by norm_num : (0:ℝ)<1) 1 4] with n t h hn c enough
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have p := highLog hn
  have y := zero_lt_one.trans_le p
  have q := zero_lt_one.trans_le h
  have b : 2 ≤ targetH n := by have := lowToWidth (n:=n);omega
  apply jumpOfLog l p b t.1 (show 0 ≤ log (log (n:ℝ))/(4*log (n:ℝ)) by positivity)
  · have e : ⌈1000*log (n:ℝ)/log (log n)⌉₊+1 ≤ targetH n := le_max_right _ _
    have u := Nat.cast_le (α:=ℝ) |>.mpr e
    rw [Nat.cast_add,Nat.cast_one] at u
    have a := (div_le_iff₀ q).mp ((Nat.le_ceil _).trans (le_sub_iff_add_le.mpr u))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [a,y]
  · have e : (n:ℝ)^(log (log (n:ℝ))/(4*log (n:ℝ))) = log (n:ℝ)^(0.25:ℝ) := by
      rw [rpow_def_of_pos (zero_lt_one.trans_le l),rpow_def_of_pos y]
      congr 1
      field_simp
      ring
    rw [e,mul_assoc,← rpow_ofNat _ 3,← rpow_add y,show (3:ℝ)+0.25=3.25 by norm_num]
    exact c
  rw [one_mul,rpow_one] at enough
  exact le_trans (rpow_le_rpow_of_exponent_le p (by norm_num : (3.5:ℝ) ≤ 4))
    (by rw [rpow_ofNat];exact enough)

structure Comparisons (n : ℕ) : Prop where
  fixed : JumpAt n fixedK (Start.first n) (allowance n)
  middle : JumpAt n (4+blockH n) (Start.first n) (middleSize n)
  final : JumpAt n (targetH n) (Start.first n) (log (n:ℝ)^(3.5:ℝ))

theorem comparisonParameters : ∀ᶠ n : ℕ in atTop, Comparisons n := by
  filter_upwards [jumpHigh,jumpMiddle,jumpLast] with n a b c
  exact ⟨a,b,c⟩

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.jumpOfSize
#print axioms Ten.Passage.Chain.firstLengths
#print axioms Ten.Passage.Chain.targetBelow
#print axioms Ten.Passage.Chain.jumpOfLog
#print axioms Ten.Passage.Chain.jumpHigh
#print axioms Ten.Passage.Chain.jumpMiddle
#print axioms Ten.Passage.Chain.jumpLast
#print axioms Ten.Passage.Chain.comparisonParameters
end

section
/-!
# Short lists with separated permutations from a volume bound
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

structure MovingSet (D : Law.Gauge L) (R H : ℝ) (Z : Finset L) : Prop where
  nonempty : Z.Nonempty
  short : ∀ g ∈ Z, D.dist g ≤ R
  atom : 1/(Z.card:ℝ) ≤ exp (-H)
  motion : ∀ g ∈ Z, ∀ h ∈ Z, g ≠ h → (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card:ℝ)

theorem MovingSet.raise (a : MovingSet D R W A) (h : R ≤ S) :
    MovingSet D S W A :=
  ⟨a.nonempty,fun g e => (a.short g e).trans h,a.atom,a.motion⟩

theorem separate (q : Quarter D) (e : 2*R ≤ (n:ℝ)^(3.1:ℝ))
    (h : 0 < W) (big : HoldsMany D R W) : ∃ Z, MovingSet D R W Z := by
  obtain ⟨Z,a,b⟩ := big
  have p : 0 < (Z.card:ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _),log_zero] at a
    exact h.not_ge a
  refine ⟨Z,card_pos.mp (Nat.cast_pos.mp p),b,?_,?_⟩
  · rw [one_div,← exp_log p,← exp_neg]
    exact exp_le_exp.mpr (neg_le_neg a)
  intro g hg x hx ne
  have neq : x⁻¹*g ≠ 1 := by
    intro u
    exact ne (inv_mul_eq_one.mp u).symm
  have cap := D.triangle x⁻¹ g
  rw [D.rev] at cap
  have s := q _ neq (cap.trans (by linarith only [e,b g hg,b x hx]))
  linarith only [s,Nat.cast_nonneg (α:=ℝ) n]

def listCost (n : ℕ) := scaleExp n 20

theorem listCost_one (n : ℕ) : 1 ≤ listCost n := scaleExp_one _ (by norm_num)

theorem feesSmall : ∀ᶠ n : ℕ in atTop, listCost n*listCost n ≤ allowance n ∧
    2*((n:ℝ)^(3.03:ℝ)) ≤ (n:ℝ)^(3.1:ℝ) := by
  filter_upwards [scaleExp_small (20+20) (by norm_num : (0:ℝ)<0.00000001),
    shiftPower (by norm_num : (3.03:ℝ)<3.1) 2] with n h b
  exact ⟨by rw [listCost,scaleExp_mul];exact h,b⟩

def FromPairs (D : Law.Gauge L) : Prop :=
  ∀ {R : ℝ} {Z : Finset L}, 0 ≤ R → MovingSet D R (allowance n) Z →
    Tuned D R 2 → Tuned D (listCost n*R) fixedK

def FromLists (D : Law.Gauge L) : Prop :=
  ∀ {k : ℕ} {R H : ℝ} {Z : Finset L}, 0 ≤ R → MovingSet D R H Z →
    JumpAt n k (Start.first n) H → Tuned D R k → Tuned D (listCost n*R) (Start.first n)

end Chain

end Ten.Passage
end

/-!
## Paying for at most two comparisons, even for the largest volume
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

theorem manyGrowing (q : Quarter D) (cost : listCost n*listCost n ≤ allowance n)
    (fit : 2*((n:ℝ)^(3.03:ℝ)) ≤ (n:ℝ)^(3.1:ℝ)) (jump : JumpAt n k (Start.first n) W)
    (w : 0 < W) (step : FromLists D) : ManyToLevel D W k := by
  intro R low hi many tuned
  have r := (rpow_nonneg (Nat.cast_nonneg _) _).trans low
  obtain ⟨Z,h⟩ := separate q (le_trans (by linarith only [hi]) fit) w many
  exact (step r h jump tuned).raise (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left (zero_le_one.trans (listCost_one _)) (listCost_one _)).trans cost) r)

theorem manyFixed (q : Quarter D) (cost : listCost n*listCost n ≤ allowance n)
    (fit : 2*((n:ℝ)^(3.03:ℝ)) ≤ (n:ℝ)^(3.1:ℝ))
    (jump : JumpAt n fixedK (Start.first n) (allowance n))
    (w : 0 < allowance n) (beginning : FromPairs D) (step : FromLists D) :
    ManyToLevel D (allowance n) 2 := by
  intro R low hi many tuned
  have r := (rpow_nonneg (Nat.cast_nonneg _) _).trans low
  obtain ⟨Z,h⟩ := separate q (le_trans (by linarith only [hi]) fit) w many
  have e := le_mul_of_one_le_left r (listCost_one n)
  refine (step (r.trans e) (h.raise e) jump (beginning r h tuned)).raise ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right cost r

theorem liftingTests :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L},
      Quarter D → LocalRoute D → FromPairs D → FromLists D → Lifting D := by
  filter_upwards [comparisonParameters,feesSmall,eventually_ge_atTop 4] with n p a hn
  intro L D q move f g
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have l := zero_lt_one.trans_le (highLog hn)
  exact ⟨move,manyFixed q a.1 a.2 p.fixed (by unfold allowance;positivity) f g,
    manyGrowing q a.1 a.2 p.middle (scaleExp_pos _ _) g,
    manyGrowing q a.1 a.2 p.final (by positivity) g⟩

def OnVolumes (n : ℕ) :=
  ∀ {D : Law.Gauge (alternatingGroup (Fin n))}, Quarter D → FromPairs D ∧ FromLists D

def OnTransports (n : ℕ) :=
  ∀ {D : Law.Gauge (alternatingGroup (Fin n))}, Generated D → Quarter D → RichSeed D → LocalRoute D

theorem pairReduction (lists : ∀ᶠ n : ℕ in atTop, OnVolumes n)
    (move : ∀ᶠ n : ℕ in atTop, OnTransports n) : LiftOnHard.{v} := by
  apply liftFromEstimates
  filter_upwards [liftingTests,lists,move] with n test a b
  intro E _ _ ρ ξ gen _ q seed
  exact test q (b gen q seed) (a q).1 (a q).2

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.MovingSet.raise
#print axioms Ten.Passage.Chain.separate
#print axioms Ten.Passage.Chain.feesSmall
#print axioms Ten.Passage.Chain.manyGrowing
#print axioms Ten.Passage.Chain.manyFixed
#print axioms Ten.Passage.Chain.liftingTests
#print axioms Ten.Passage.Chain.pairReduction
end

section
/-!
# Converting between entries and nonnegative tests for arbitrary weights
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

def uniformTests (p : Law L) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ f : (Fin k ↪ Fin n) → ℝ, (∀ x, 0 ≤ f x) → ∀ x,
    |(∑ g : L, p.w g*f (g • x)) - (Fintype.card (Fin k ↪ Fin n):ℝ)⁻¹*(∑ y, f y)| ≤
      δ*((Fintype.card (Fin k ↪ Fin n):ℝ)⁻¹*(∑ y, f y))

theorem evalColumn (p : Law L) (x : Fin k ↪ Fin n) (f : (Fin k ↪ Fin n) → ℝ) :
    ∑ g : L, p.w g*f (g • x) = ∑ y, p.op k y x*f y := by
  have e (g : L) (y : Fin k ↪ Fin n) : (∀ i, y i = g.val (x i)) ↔ y = g • x :=
    ⟨fun q => Function.Embedding.ext q,fun h i => congrArg (fun u : Fin k ↪ Fin n => u i) h⟩
  simp only [Law.op,Twist.matrix,Matrix.of_apply,sum_mul,e,ite_mul,zero_mul]
  rw [sum_comm (f:=fun y g => if y = g • x then p.w g*f y else 0)]
  simp

theorem testOnTuples (p : Law L) (k : ℕ) (δ : ℝ) :
    uniformTests p k δ ↔ FineAt p k δ := by
  unfold uniformTests
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  constructor
  · intro h y x
    let f := fun z : Fin k ↪ Fin n => if z = y then (1:ℝ) else 0
    have t := h f (fun z => by unfold f;split <;> norm_num) x
    rw [evalColumn] at t
    rw [fineIff,one_div,div_eq_mul_inv]
    simpa [f] using t
  intro h f hf x
  rw [evalColumn,mul_sum,← sum_sub_distrib,mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun y _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (hf y),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf y)
  simpa only [div_eq_mul_inv,one_mul] using (fineIff y x p δ).mp (h y x)

end Chain

end Ten.Passage
end

/-!
## Transport in the alphabet of all permutations of bounded displacement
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

def lettersAt (D : Law.Gauge L) (R : ℝ) := univ.filter fun g => D.dist g ≤ R

theorem letterMember (g : L) : g ∈ lettersAt D R ↔ D.dist g ≤ R := by simp [lettersAt]

theorem expandLetters (h : inWords A S g) (r : 0 ≤ R)
    (price : ∀ g ∈ A, D.dist g ≤ R) : D.dist g ≤ S*R := by
  obtain ⟨w,a,b,rfl⟩ := h
  apply le_trans _ (mul_le_mul_of_nonneg_right b r)
  clear b
  induction w with
  | nil => simp [D.unit]
  | cons g w ih =>
    rw [List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply (D.triangle _ _).trans (add_le_add _ (ih (fun j hj => a j (List.mem_cons_of_mem _ hj))))
    rcases a g (by simp) with u|u
    · exact price g u
    rw [← D.rev]
    exact price _ u

theorem asTransport (r : 0 ≤ R) (tr : MulAction.IsPretransitive L (Fin k ↪ Fin n))
    (reach : ∀ x : Fin k ↪ Fin n, ∀ g : L, ∃ h : L, inWords (lettersAt D R) S h ∧
      h • x = g • x) : Transport D (S*R) k := by
  intro x y
  obtain ⟨g,hg⟩ := tr.exists_smul_eq x y
  obtain ⟨a,e,f⟩ := reach x g
  exact ⟨a,expandLetters e r (fun g h => (letterMember g).mp h),f.trans hg⟩

theorem cheapSeed (h : RichSeed D) (l : 1 ≤ log (n:ℝ)) :
    (log (n:ℝ))^(2.57:ℝ) ≤ log ((lettersAt D (seedRadius n)).card:ℝ) := by
  obtain ⟨Z,h,e⟩ := h
  have m := card_le_card (show Z ⊆ lettersAt D (seedRadius n) from
    fun g hg => (letterMember g).mpr (e g hg))
  have p : 0 < (Z.card:ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _),log_zero] at h
    exact (rpow_pos_of_pos (zero_lt_one.trans_le l) _).not_ge h
  exact le_trans (rpow_le_rpow_of_exponent_le l (by norm_num : (2.57:ℝ) ≤ 3.5))
    (h.trans (log_le_log p (Nat.cast_le.mpr m)))

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.evalColumn
#print axioms Ten.Passage.Chain.testOnTuples
#print axioms Ten.Passage.Chain.letterMember
#print axioms Ten.Passage.Chain.expandLetters
#print axioms Ten.Passage.Chain.asTransport
#print axioms Ten.Passage.Chain.cheapSeed
end
