import Ten.UpperSchedule
import Ten.LiftInterface

/-!
# The starting volume forced by the periods

A concentration on any one period is useful even when it is too small
to finish the proof. It gives a trace before the first training step.
The trace forces an initial lower bound on the size of the ball.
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

theorem factorialExponential (kt : 12 ≤ t) (tn : t ≤ n) :
    exp t ≤ (1/10 : ℝ) * n.descFactorial t := by
  have h : 10*3^t ≤ t.factorial := by
    clear tn
    induction t, kt using Nat.le_induction with
    | base => decide
    | succ t le ih =>
      rw [pow_succ,Nat.factorial_succ,← mul_assoc,mul_comm (t+1)]
      exact Nat.mul_le_mul ih (by omega)
  have a := Nat.descFactorial_le t tn
  rw [Nat.descFactorial_self] at a
  have r : (10:ℝ)*3^t ≤ n.descFactorial t := by exact_mod_cast h.trans a
  have e : exp (t:ℝ) ≤ 3^t := by
    rw [← mul_one (t:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  linarith only [r,e]

/-- A trace at height x supplies at least n^x units of log-volume. -/
theorem entryCredit (np : 0 < (n:ℝ)) (large : 12 ≤ (n:ℝ)^x)
    (space : 6*(n:ℝ)^s ≤ R)
    (hit : Reached ρ ξ x (cap n s)) :
    (n:ℝ)^x ≤ log ((Centres.zone ρ ξ R).card:ℝ) := by
  obtain ⟨t,big,top,p,trace,rms⟩ := hit
  have bias := (ρ.firstBudget ξ p 1).bias
  rw [ρ.walkPow,pow_one] at bias
  have pay : Centres.bias ξ (ρ.walk p.gram ξ) ≤ 2*((n:ℝ)^s)^2 := by
    unfold cap at rms
    norm_num only [Nat.cast_one,mul_one] at bias
    linarith only [rms,bias]
  have wp := rpow_pos_of_pos np s
  have hz : ‖ξ-ξ‖^2 ≤ ((n:ℝ)^s)^2 := by simp [sq_nonneg]
  have vol := Centres.firstVolume ρ ξ (δ:=1/10) (s:=4) trace wp hz
    (by norm_num) (by norm_num) pay (by norm_num)
  have sub : Centres.ball ρ ξ ξ 4 ((n:ℝ)^s) ⊆ Centres.zone ρ ξ R := by
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h := Centres.smallBall ρ ξ (R:=2) (s:=4) wp (by norm_num) (by norm_num) hz a ha
    exact h.trans (by linarith only [space])
  have low : 12 ≤ t := by exact_mod_cast large.trans big
  have e := (exp_le_exp.mpr big).trans ((factorialExponential low top).trans
    (vol.trans (Nat.cast_le.mpr (card_le_card sub))))
  exact (le_log_iff_exp_le ((exp_pos _).trans_le e)).mpr e

/-- The upper bound on periods and the ball size are coupled.
The same real ω is used throughout the subsequent training. -/
def Reserve (ρ : Acting L E) (ξ : E) (g : L) :=
  ∃ ω : ℝ, 0.5 ≤ ω ∧ ω ≤ 0.50511 ∧ Bound g ω ∧
    (n:ℝ)^(2*ω-1-0.000002) ≤
      max 1 (log ((Centres.zone ρ ξ ((n:ℝ)^(1.57:ℝ))).card:ℝ))

def PeriodInput (ρ : Acting L E) (ξ : E) (p : Law L) (g : L) :=
  L ≤ alternatingGroup (Fin n) ∧ ¬Goal ρ ξ 4 ∧
  Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ)) ∧ n < orderOf g ∧
  (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.012:ℝ) ∧ Bound g 0.5051

theorem periodVolume (xp : 0 < x) (xt : x ≤ 0.0103) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
    PeriodInput ρ ξ p g → ¬ Sparse g (0.50000002+x/2) →
    (n:ℝ)^x ≤ log ((Centres.zone ρ ξ ((n:ℝ)^(1.57:ℝ))).card:ℝ) := by
  have pass : Pass.{v} 0 (0.50000002+x/2) 0 x (0+2.734494*x) :=
    Tables.zero xp (by linarith only [xt]) (by unfold Tables.target;linarith)
      (by linarith only [xt]) le_rfl
  filter_upwards [accept.{v} pass (show (0:ℝ)<0.001 by norm_num),
    largePower (by norm_num : (0:ℝ)<0.15) 2, largePower xp 12,
    largePower (by norm_num : (0:ℝ)<0.02) 6,eventually_ge_atTop 1]
    with n run price large slack hn
  intro L E _ _ ρ ξ p g data frequent
  obtain ⟨even,bad,ready,long,dist,thin⟩ := data
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le np
  have half : 2*(n:ℝ)^(0.85:ℝ) ≤ n := by
    apply (mul_le_mul_of_nonneg_right price (by positivity : (0:ℝ) ≤ (n:ℝ)^(0.85:ℝ))).trans
    rw [← rpow_add pos,show (0.15:ℝ)+0.85=1 by norm_num,rpow_one]
  have sig := periodSignal np half long
    (loadFactor (s:=1.52) np (by norm_num) dist) thin frequent
  have mid := run (W:=cap n 1.52) (p:=p) even
    (by rw [capRoot];exact priceRaise np ready (by norm_num))
    (capPos pos _).le (.inl rfl) (by rw [capRoot]; exact sig)
  have out : Outcome ρ ξ x (cap n 1.55) :=
    mid.weaken (costWithin np (by linarith only [xt]))
  rcases out with cy|hit
  · apply False.elim
    apply bad
    left
    rw [capAdd pos]
    exact fun v hv => (cy v hv).trans (capMono np (by norm_num))
  apply entryCredit pos large _ hit
  refine (mul_le_mul_of_nonneg_right slack (by positivity : 0 ≤ (n:ℝ)^(1.55:ℝ))).trans ?_
  rw [← rpow_add pos,show (0.02:ℝ)+1.55=1.57 by norm_num]

def depthOf (i : ℕ) := ((i:ℝ)+1)*0.000001
def periodAt (i : ℕ) := 0.50000002+depthOf i/2

/-- Induct over a fixed mesh before quantifying over the degree. This
order of the quantifiers preserves uniformity in the group and vector. -/
theorem gridReserve (i : ℕ) (top : i ≤ 10200) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
    PeriodInput ρ ξ p g → Bound g (periodAt i) → Reserve ρ ξ g := by
  induction i with
  | zero =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro L E _ _ ρ ξ p g _ thin
    have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    refine ⟨periodAt 0,by norm_num [periodAt,depthOf],by norm_num [periodAt,depthOf],
      thin,le_trans ?_ (le_max_left _ _)⟩
    exact rpow_le_one_of_one_le_of_nonpos np (by norm_num [periodAt,depthOf])
  | succ i ih =>
    have upto : (i:ℝ)+1 ≤ 10200 := by exact_mod_cast top
    have small : depthOf i ≤ 0.0103 := by unfold depthOf;linarith only [upto]
    filter_upwards [ih (by omega),periodVolume.{v} (x:=depthOf i)
      (by unfold depthOf;positivity) small,eventually_ge_atTop 1] with n previous gives hn
    intro L E _ _ ρ ξ p g data thin
    have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    by_cases h : Sparse g (periodAt i)
    · exact previous data h.bound
    refine ⟨periodAt (i+1),?_,?_,thin,le_trans ?_ ((gives data h).trans (le_max_right _ _))⟩
    · unfold periodAt depthOf
      linarith only [Nat.cast_nonneg (α:=ℝ) (i+1)]
    · unfold periodAt depthOf
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [upto]
    · apply rpow_le_rpow_of_exponent_le np
      unfold periodAt depthOf
      rw [Nat.cast_add,Nat.cast_one]
      linarith

theorem periodReserve :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
    PeriodInput ρ ξ p g → Reserve ρ ξ g := by
  filter_upwards [gridReserve.{v} 10200 le_rfl,eventually_ge_atTop 1] with n choose hn
  intro L E _ _ ρ ξ p g data
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact choose data fun i => (data.2.2.2.2.2 i).trans
    (rpow_le_rpow_of_exponent_le np (by norm_num [periodAt,depthOf]))

end Chain
end Ten.Passage
end

#print axioms Ten.Passage.Chain.factorialExponential
#print axioms Ten.Passage.Chain.entryCredit
#print axioms Ten.Passage.Chain.periodVolume
#print axioms Ten.Passage.Chain.gridReserve
#print axioms Ten.Passage.Chain.periodReserve

/-!
# Six more trace intervals down to height 0.0219
-/
open Finset Real
noncomputable section
namespace Ten.Passage
open Tables
namespace Check
universe v

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem s236 : Slot.{v} 23600000000 2834728527391 :=
  resolve ⟨23600000000, 24000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 31765600000, 32557763873, 1386294391120, 16807118327, 8655131457⟩
    7400000000 39500000000 range4800_4 m35800 s240 s268 s246 (by decide +kernel)

theorem s232 : Slot.{v} 23200000000 2843531616958 :=
  resolve ⟨23200000000, 23600000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 31227200000, 32557763873, 1386294391120, 17094433370, 8803089567⟩
    7400000000 39500000000 range4800_4 m35800 s236 s268 s242 (by decide +kernel)

theorem s228 : Slot.{v} 22800000000 2852487811387 :=
  resolve ⟨22800000000, 23200000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 30688800000, 32557763873, 1386294391120, 17391742722, 8956194429⟩
    7400000000 39500000000 range4800_4 m35800 s232 s268 s236 (by decide +kernel)

theorem s224 : Slot.{v} 22400000000 2861602530736 :=
  resolve ⟨22400000000, 22800000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 30150400000, 32557763873, 1386294391120, 17699577110, 9114719349⟩
    7400000000 39500000000 range4800_4 m35800 s228 s268 s232 (by decide +kernel)

theorem s220 : Slot.{v} 22000000000 2870881488070 :=
  resolve ⟨22000000000, 22400000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 29612000000, 32557763873, 1386294391120, 18018505513, 9278957334⟩
    7400000000 39500000000 range4800_4 m35800 s224 s268 s228 (by decide +kernel)

theorem s219 : Slot.{v} 21900000000 2873227588716 :=
  resolve ⟨21900000000, 22000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 29477400000, 32557763873, 1386294391120, 4555816546, 2346100646⟩
    7400000000 39500000000 range4800_4 m35800 s220 s268 s228 (by decide +kernel)

theorem high219 : Chain.Tail.{v} 0.024 0.0219 2.874 :=
  useSlot s219 (by norm_num [scaled,units]) (by norm_num [scaled,units])

theorem level2150 : Slot.{v} 21500000000 2882720358882 :=
  resolve ⟨21500000000, 21900000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 28939000000, 32557763873, 1386294391120, 18433701699, 9492770166⟩
    3000000000 45700000000 range4800_4 m35800 s219 s268 s220 (by decide +kernel)

theorem level2100 : Slot.{v} 21000000000 2894837816761 :=
  resolve ⟨21000000000, 21500000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 28266000000, 32557763873, 1386294391120, 23530497421, 12117457879⟩
    3000000000 45700000000 range4800_4 m35800 level2150 s268 s219 (by decide +kernel)

theorem level2050 : Slot.{v} 20500000000 2907247289504 :=
  resolve ⟨20500000000, 21000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 27593000000, 32557763873, 1386294391120, 24097551590, 12409472743⟩
    3000000000 45700000000 range4800_4 m35800 level2100 s268 level2150 (by decide +kernel)

theorem level2000 : Slot.{v} 20000000000 2919963199744 :=
  resolve ⟨20000000000, 20500000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 26920000000, 32557763873, 1386294391120, 24692612601, 12715910240⟩
    3000000000 45700000000 range4800_4 m35800 level2050 s268 level2100 (by decide +kernel)

theorem level1950 : Slot.{v} 19500000000 2933001065730 :=
  resolve ⟨19500000000, 20000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 26247000000, 32557763873, 1386294391120, 25317807995, 13037865986⟩
    3000000000 45700000000 range4800_4 m35800 level2000 s268 level2050 (by decide +kernel)

theorem level1900 : Slot.{v} 19000000000 2946377615187 :=
  resolve ⟨19000000000, 19500000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 25574000000, 32557763873, 1386294391120, 25975486414, 13376549457⟩
    3000000000 45700000000 range4800_4 m35800 level1950 s268 level2000 (by decide +kernel)

theorem level1850 : Slot.{v} 18500000000 2960110914363 :=
  resolve ⟨18500000000, 19000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 24901000000, 32557763873, 1386294391120, 26668247093, 13733299176⟩
    3000000000 45700000000 range4800_4 m35800 level1900 s268 level1950 (by decide +kernel)

theorem level1800 : Slot.{v} 18000000000 2974220514760 :=
  resolve ⟨18000000000, 18500000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 24228000000, 32557763873, 1386294391120, 27398974199, 14109600397⟩
    3000000000 45700000000 range4800_4 m35800 level1850 s268 level1900 (by decide +kernel)

theorem level1750 : Slot.{v} 17500000000 2988727620540 :=
  resolve ⟨17500000000, 18000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 23555000000, 32557763873, 1386294391120, 28170876977, 14507105780⟩
    3000000000 45700000000 range4800_4 m35800 level1800 s268 level1850 (by decide +kernel)

theorem level1700 : Slot.{v} 17000000000 3003655280202 :=
  resolve ⟨17000000000, 17500000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 22882000000, 32557763873, 1386294391120, 28987536884, 14927659662⟩
    3000000000 45700000000 range4800_4 m35800 level1750 s268 level1800 (by decide +kernel)

theorem level1650 : Slot.{v} 16500000000 3019028606874 :=
  resolve ⟨16500000000, 17000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 22209000000, 32557763873, 1386294391120, 29852963160, 15373326672⟩
    3000000000 45700000000 range4800_4 m35800 level1700 s268 level1750 (by decide +kernel)

theorem level1600 : Slot.{v} 16000000000 3034875032522 :=
  resolve ⟨16000000000, 16500000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 21536000000, 32557763873, 1386294391120, 30771658677, 15846425648⟩
    3000000000 45700000000 range4800_4 m35800 level1650 s268 level1700 (by decide +kernel)

theorem level1579 : Slot.{v} 15790000000 3041678737774 :=
  resolve ⟨15790000000, 16000000000, 513470000000, 1000000010000, 4800, 14400, 2, 125,
    delay387, 21253340000, 32557763873, 1386294391120, 13211893983, 6803705252⟩
    3000000000 45700000000 range4800_4 m35800 level1600 s268 level1650 (by decide +kernel)

theorem high1579 : Chain.Tail.{v} 0.024 0.01579 3.0417 :=
  useSlot level1579 (by norm_num [scaled,units]) (by norm_num [scaled,units])

end Check

end Ten.Passage
end

/-!
## Recovering a highly precise law without enlarging the starting radius substantially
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

theorem tuneReady :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {p : Law L} {D : Law.Gauge L}
      {s b : ℝ}, 1 ≤ s → s ≤ 3 → s + 0.000002 ≤ b →
      Ready p D ((n:ℝ)^s) → FullLift D → Tuned D ((n:ℝ)^b) (Start.first n) := by
  filter_upwards [amplify 60 (by norm_num : (0:ℝ) < 0.000001), firstSize,
    eventually_ge_atTop 1] with n amp sz hn
  intro L p D s b lo hi price ready lift
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have sm : SmoothPair D ((n:ℝ)^s) := by
    refine ⟨p,ready.1,ready.2.1,?_⟩
    intro X Y
    have z := ready.2.2 2 (by have := sz.1; omega) X Y
    norm_num at z ⊢
    exact z
  exact (lift (s+0.000001) (by linarith) (by linarith)
    ((amp sm).tuned np)).raise (rpow_le_rpow_of_exponent_le np (by linarith))

/-- Run the ordinary test at level 0.024 before choosing the first long-order element. -/
theorem firstTune :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L},
      L ≤ alternatingGroup (Fin n) → ¬Goal ρ ξ 5.1279 → PairInput ρ ξ →
      Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ)) → FullLift (ρ.gauge ξ) →
      Tuned (ρ.gauge ξ) ((n:ℝ)^(1.049:ℝ)) (Start.first n) := by
  have lg : log ((1:ℝ)/0.024) ≤ 3.73 := by
    refine le_trans (Check.logSound (u:=3730000000000) (a:=1000000) (b:=24000) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  have test : Direct.{v} 0 1.11 0.5121 0 5.1279 := by
    refine simpleDirect (y:=0.024) le_rfl (by norm_num) (by norm_num [Tables.target])
      (by norm_num) le_rfl ?_
    linarith only [lg]
  filter_upwards [test,shortBase.{v},firstOutcome.{v},tuneReady,eventually_ge_atTop 1]
    with n direct base volume tune h
  intro L E _ _ ρ ξ p even bad pairs ready lift
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have hard : Hard ρ ξ := ⟨even,fun z => bad (z.raise np (by norm_num))⟩
  have quiet : Quiet (ρ.gauge ξ) 0.5121 := by
    apply noTest (s:=1.11) _ np (by norm_num)
    exact fun sig => bad (direct even ready (.inl rfl) sig)
  obtain ⟨p',a,f,ub⟩ := base pairs hard (by norm_num) (by norm_num) quiet
  have small : a < 0.024 := by
    by_contra! big
    have out := volume even f (by norm_num) big
    apply bad
    apply finishAt (s:=2*0.5121+a+0.024/2+0.000002) (M:= -log 0.024) _ np
      (by linarith only [lg,ub])
    apply ordinaryEnd (M:=0) np (capPos (zero_lt_one.trans_le np) _).le _ le_rfl
      (by norm_num) (by norm_num) (by linarith)
    simpa [pay] using out
  exact tune (s:=1.0485) (by norm_num) (by norm_num) (by norm_num)
    (priceRaise np f.start (by unfold initialCost;linarith only [small])) lift

theorem startDirect : Direct.{v} 0 2.05 0.529 0 5.1279 := by
  have lg : log ((1:ℝ)/0.0579) ≤ 2.8491 := by
    refine le_trans (Check.logSound (u:=2849100000000) (a:=1000000) (b:=57900) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  refine simpleDirect (y:=0.0579) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) le_rfl ?_
  linarith only [lg]

theorem startAccel : Accelerate.{v} 0 1.578 0.51105 0 0.529 0.0711 5.1279 := by
  have lg : log ((0.0711:ℝ)/0.02209) ≤ 1.1690 := by
    refine le_trans (Check.logSound (u:=1169000000000) (a:=71100) (b:=22090) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  refine simpleAccel (y:=0.02209) Check.high711 (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

end Chain

end Ten.Passage
end

/-!
## A period estimate for a long order element available at radius 1.049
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

structure Preparation (ρ : Acting L E) (ξ : E) (p : Law L) : Prop where
  even : L ≤ alternatingGroup (Fin n)
  bad : ¬Goal ρ ξ 5.1279
  ready : Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ))
  closed : ¬Signal (ρ.gauge ξ) ((n:ℝ)^(2.05:ℝ)) 0.529 0

theorem prepare :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L},
      L ≤ (alternatingGroup (Fin n)) → ¬Goal ρ ξ 5.1279 → Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ)) →
      Preparation ρ ξ p := by
  filter_upwards [startDirect.{v},eventually_ge_atTop 1] with n test h
  intro L E _ _ ρ ξ p even bad ready
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  exact ⟨even,bad,ready,fun sig =>
    bad (test even (priceRaise np ready (by norm_num)) (.inl rfl) sig)⟩

theorem anotherAccel : Accelerate.{v} 0 1.561 0.5069 0 0.51105 0.024 5.1279 := by
  have lg : log ((0.024:ℝ)/0.01379) ≤ 0.5542 := by
    refine le_trans (Check.logSound (u:=554200000000) (a:=24000) (b:=13790) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  refine simpleAccel (y:=0.01379) Check.high240 (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem smallerAccel : Accelerate.{v} 0 1.556 0.5051 0 0.5069 0.01579 5.1279 := by
  have lg : log ((0.01579:ℝ)/0.01019) ≤ 0.438 := by
    refine le_trans (Check.logSound (u:=438000000000) (a:=15790) (b:=10190) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  refine simpleAccel (y:=0.01019) Check.high1579 (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith only [lg]

structure Regular (ρ : Acting L E) (ξ : E) (p : Law L) (g : L) : Prop
    extends Preparation ρ ξ p where
  short : (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.049:ℝ)
  thin : Bound g 0.5051

theorem regularize :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Preparation ρ ξ p → n^3 < orderOf g →
      (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.049:ℝ) → Regular ρ ξ p g := by
  filter_upwards [startAccel.{v}, anotherAccel.{v}, smallerAccel.{v}, largePower (by norm_num : (0:ℝ)<0.15) 2,
    eventually_ge_atTop 1] with n test refineMore lastPeriod price h
  intro L E _ _ ρ ξ p g pre ord dist
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have half : 2*(n:ℝ)^(0.85:ℝ) ≤ n := by
    apply (mul_le_mul_of_nonneg_right price (by positivity : (0:ℝ) ≤ (n:ℝ)^(0.85:ℝ))).trans
    rw [← rpow_add (zero_lt_one.trans_le np),show (0.15:ℝ)+0.85=1 by norm_num,rpow_one]
  have long : n < orderOf g := lt_of_le_of_lt (Nat.le_self_pow (by decide) n) ord
  have one : Sparse g 0.529 := by
    by_contra h
    exact pre.closed (periodSignal np half long (loadFactor np (by norm_num) dist) (full g) h)
  have le : 1.049+(0.529:ℝ) ≤ 1.578 := by norm_num
  have config : State ρ ξ p g 0.529 0.0711 (cap n 1.578) :=
    ⟨pre.even,by rw [capRoot];exact priceRaise np pre.ready (by norm_num),
      capPos (zero_lt_one.trans_le np) _,by norm_num,by norm_num,by norm_num,one.bound,
      by rw [capRoot];exact loadFactor np le dist⟩
  have two : Sparse g 0.51105 := by
    by_contra h
    exact pre.bad (test config (.inl rfl) (periodSignal np half long (loadFactor np le dist) one.bound h))
  have config' : State ρ ξ p g 0.51105 0.024 (cap n 1.561) :=
    ⟨pre.even,by rw [capRoot];exact priceRaise np pre.ready (by norm_num),
      capPos (zero_lt_one.trans_le np) _,by norm_num,by norm_num,by norm_num,two.bound,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have three : Sparse g 0.5069 := by
    by_contra many
    exact pre.bad (refineMore config' (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) two.bound many))
  have config'' : State ρ ξ p g 0.5069 0.01579 (cap n 1.556) :=
    ⟨pre.even,by rw [capRoot];exact priceRaise np pre.ready (by norm_num),
      capPos (zero_lt_one.trans_le np) _,by norm_num,by norm_num,by norm_num,three.bound,
      by rw [capRoot];exact loadFactor np (by norm_num) dist⟩
  have four : Sparse g 0.5051 := by
    by_contra many
    exact pre.bad (lastPeriod config'' (.inl rfl)
      (periodSignal np half long (loadFactor np (by norm_num) dist) three.bound many))
  exact ⟨pre,dist,four.bound⟩

theorem Regular.state (a : Regular ρ ξ p g) (np : 1 ≤ (n:ℝ))
    (base : 0.0157 ≤ x) (later : 1.556 ≤ s) : State ρ ξ p g 0.5069 x (cap n s) :=
  ⟨a.even,by rw [capRoot]; exact priceRaise np a.ready (by linarith),
    capPos (zero_lt_one.trans_le np) _,by norm_num,by norm_num,by linarith,
    fun i => (a.thin i).trans (rpow_le_rpow_of_exponent_le np (by norm_num)),
    by rw [capRoot];exact loadFactor np (by linarith) a.short⟩

end Chain

end Ten.Passage
end

/-!
## Uniform fixed point bounds up to the training cutoff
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

def PowerTest (g : L) := ∀ i : ℕ, 0 < i → i ≤ 10000*n → F (g^i) ≤ (n:ℝ)^(0.5265:ℝ)

theorem powerTest :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {g : L},
      Bound g 0.5051 → PowerTest g := by
  filter_upwards [Periods.uniformFactors (by norm_num : (0:ℝ)<0.01)
    (by norm_num : (0:ℝ)<2),eventually_ge_atTop 10000] with n divs hn
  intro L g thin i ip hi
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have bound : (i:ℝ) ≤ (n:ℝ)^(2:ℝ) := by
    rw [rpow_two,pow_two]
    exact_mod_cast hi.trans (Nat.mul_le_mul_right n hn)
  unfold F
  rw [fixedCard]
  refine (Periods.fixedByPeriods g ip thin).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (divs i bound) (by positivity : 0 ≤ (n:ℝ)^(0.5051:ℝ)))
  rw [← rpow_add (zero_lt_one.trans_le np)]
  exact rpow_le_rpow_of_exponent_le np (by norm_num)

end Chain

end Ten.Passage
end

/-!
## Pay for a usable period bound only once the trace has already climbed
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

def Forbidden (s y : ℝ) :=
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → ¬Outcome ρ ξ y (cap n s)

theorem postpone (sch : Tail.{v} 0.024 x Q) (py : 0 < y) (xy : y ≤ x) (top : x < 1)
    (base : 0.0157 ≤ x) (later : 1.556 ≤ M) (climb : s+log (x/y) < M)
    (cost : M+Q < 5.1279) : Forbidden.{v} s y := by
  filter_upwards [ascendOutcome.{v} py xy top (sub_pos.mpr climb),
    sch _ (sub_pos.mpr cost),eventually_ge_atTop 1] with n run last h
  intro L E _ _ ρ ξ p g reg out
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have st := reg.state np base later
  have mid := run le_rfl xy le_rfl (capPos (zero_lt_one.trans_le np) _).le out
  exact reg.bad (finishAt (last st (mid.weaken (costWithin np (by linarith)))) np (by linarith))

theorem earlyStop : Forbidden.{v} 1.08 0.005995 := by
  have lg : log ((0.01579:ℝ)/0.005995) ≤ 0.9685 := by
    refine le_trans (Check.logSound (u:=968500000000) (a:=15790) (b:=5995) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  exact postpone (M:=2.08615) Check.high1579 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [lg]) (by norm_num)

theorem volumeStop : Forbidden.{v} 2.086096 0.01579 := by
  refine postpone (M:=2.08615) Check.high1579 (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  rw [div_self (by norm_num),log_one]
  norm_num

end Chain

end Ten.Passage
end

/-!
## The cheaper initial law obtained from the first regular permutation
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

theorem Regular.hard (reg : Regular ρ ξ p g) (np : 1 ≤ (n:ℝ)) : Hard ρ ξ :=
  ⟨reg.even,fun z => reg.bad (z.raise np (by norm_num))⟩

theorem firstQuiet :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → Quiet (ρ.gauge ξ) 0.5051 := by
  filter_upwards [smallerAccel.{v},eventually_ge_atTop 1] with n test h
  intro L E _ _ ρ ξ p g reg
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have st := reg.state (s:=1.556) (x:=0.01579) np (by norm_num) (by norm_num)
  apply noTest (s:=1.556) _ np (by norm_num)
  intro sig
  exact reg.bad (test st (.inl rfl) sig)

theorem improvedQuiet :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → PairInput ρ ξ → Quiet (ρ.gauge ξ) 0.5029976 := by
  have pass : Pass.{v} 0 0.5029976 0 0.005995 (0+2.734494*0.005995) :=
    Tables.zero (by norm_num) (by norm_num) (by norm_num [Tables.target]) (by norm_num) le_rfl
  filter_upwards [accept.{v} pass (show (0:ℝ)<0.00001 by norm_num),
    earlyStop.{v}, firstQuiet.{v}, shortBase.{v}, eventually_ge_atTop 1] with n run stop quiet base h
  intro L E _ _ ρ ξ p g reg pairs
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  obtain ⟨p',ready⟩ := (base pairs (reg.hard np) (by norm_num) (by norm_num) (quiet reg)).ready
    (s:=1.063) np (by norm_num)
  apply noTest (s:=1.063) _ np (by norm_num)
  intro sig
  have mid := run (W:=cap n 1.063) (p:=p') reg.even (by rw [capRoot];exact ready)
    (capPos (zero_lt_one.trans_le np) _).le (.inl rfl) (by rw [capRoot]; exact sig)
  exact stop reg (mid.weaken (costWithin np (by norm_num)))

theorem retune :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → PairInput ρ ξ → FullLift (ρ.gauge ξ) →
      Tuned (ρ.gauge ξ) ((n:ℝ)^(1.012:ℝ)) (Start.first n) := by
  filter_upwards [improvedQuiet.{v},shortBase.{v},firstOutcome.{v},earlyStop.{v},
    tuneReady,eventually_ge_atTop 1] with n quiet base start stop tune h
  intro L E _ _ ρ ξ p g reg pairs lift
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  obtain ⟨p',a,front,ub⟩ := base pairs (reg.hard np) (by norm_num) (by norm_num) (quiet reg pairs)
  have small : a < 0.005995 := by
    by_contra! big
    have out := start reg.even front (by norm_num) big
    exact stop reg (out.weaken (capMono np (by linarith)))
  exact tune (s:=1.011997) (by norm_num) (by norm_num) (by norm_num)
    (priceRaise np front.start (by unfold initialCost;linarith)) lift

end Chain

end Ten.Passage
end

/-!
## Two sufficient training outcomes at a shared displacement radius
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

theorem convertCount :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(0.0158:ℝ) ≤ log (m:ℝ) →
    (n:ℝ)^(6*(n:ℝ)^(0.01579:ℝ)) ≤ (m:ℝ) := by
  filter_upwards [polylog (by norm_num : (0:ℝ)<0.00001) 6 1,
    eventually_gt_atTop 0] with n cheap h
  intro m count
  have pos : 0 < (n:ℝ) := by exact_mod_cast h
  have mp : 0 < (m:ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _),log_zero] at count
    exact (not_le_of_gt (by positivity)) count
  rw [pow_one] at cheap
  apply (log_le_log_iff (by positivity) mp).mp
  rw [log_rpow pos]
  apply le_trans _ count
  rw [show (0.0158:ℝ) = 0.00001+0.01579 by norm_num,rpow_add pos]
  convert mul_le_mul_of_nonneg_right cheap (by positivity : 0 ≤ (n:ℝ)^(0.01579:ℝ)) using 1
  ring

/-- A large ball at the smaller radius already suffices. At the larger
radius we use the retained trace and pay only for the interval from
0.0131 to 0.01579. -/
def VolumeBound (ρ : Acting L E) (ξ : E) : Prop :=
    log ((Centres.zone ρ ξ ((n:ℝ)^(2.05155:ℝ))).card:ℝ) < (n:ℝ)^(0.0158:ℝ) ∧
    (Reached ρ ξ 0.0131 (cap n 2.08475) →
      log ((Centres.zone ρ ξ ((n:ℝ)^(2.08475:ℝ))).card:ℝ) < (n:ℝ)^(0.0158:ℝ))

theorem trainingVolume :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → VolumeBound ρ ξ := by
  filter_upwards [Start.firstVolume.{v} (show (0.49:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<0.000002 by norm_num),convertCount,volumeStop.{v},
    Start.step.{v} (show (0.49:ℝ)<1/2 by norm_num) (by norm_num : (0:ℝ)<0.000002),
    initialLevel (by norm_num : (0:ℝ)<0.0131),
    eventually_ge_atTop 1] with n start count stop step enough h
  intro L E _ _ ρ ξ p g reg
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have pos := zero_lt_one.trans_le np
  constructor
  · by_contra! rich
    have ready := priceRaise (b:=2.05155) np reg.ready (by norm_num)
    have out := start ρ ξ reg.even ready (by norm_num : (0:ℝ) ≤ 0.01579)
      (by norm_num) (count _ rich)
    apply stop reg
    refine out.weaken ?_
    rw [show (0.01579:ℝ)+0.000002=2*(0.01579/2+0.000001) by norm_num]
    exact costWithin (s:=2.05155) (M:=0.01579/2+0.000001) np (by norm_num)
  rintro ⟨t,lo,tn,saved⟩
  by_contra! rich
  have ready := priceRaise (b:=2.08475) np reg.ready (by norm_num)
  have out := step ρ ξ reg.even ready le_rfl (by norm_num : (0.0131:ℝ) ≤ 0.01579)
    (by norm_num) (by norm_num) (enough.trans lo) lo tn saved le_rfl
    (Centres.zone ρ ξ ((n:ℝ)^(2.08475:ℝ))) (fun _ hx => (mem_filter.mp hx).2) (count _ rich)
  apply stop reg
  rw [show (2.086096:ℝ)=2.08475+((0.01579-0.0131)/2+0.000001) by norm_num,
    ← capAdd pos,pay,show (2:ℝ)*((0.01579-0.0131)/2+0.000001)=0.01579-0.0131+0.000002 by norm_num]
  exact out

theorem latePass : Pass.{v} 0.0131 0.524 0.476 0.0479 0.5715 := by
  let c : Tables.Offer := ⟨272000000000,1992767129758,489773479969⟩
  have member : c ∈ Tables.menu := by decide +kernel
  have move := Check.move (c₀:=c) (a:=0) (u:=13100000000) (y₀:=47900000000)
    (by decide) (by decide) (by norm_num [Tables.scaled, Tables.units]) (by decide +kernel)
  norm_num [Tables.scaled,Tables.units,c] at move
  refine Pass.weak (Tables.catalogue (a:=0) member (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) ?_) ?_
  · norm_num [Tables.scaled,Tables.units,c]
    exact move
  norm_num [Tables.bill,Tables.scaled,Tables.units,c]

theorem lateTest : Accelerate.{v} 0.0131 2.08475 0.524 0.476 0.5069 0.0479 5.1279 := by
  have top : Tail.{v} 0.024 0.0479 2.468 :=
    Check.useSlot Check.s479 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine accelerate latePass top (by norm_num) (by norm_num) le_rfl (by norm_num) ?_
  rw [div_self (by norm_num),log_one]
  norm_num

theorem earlyTest : Accelerate.{v} 0 2.05155 0.524 0.476 0.5069 0.0479 5.1279 := by
  have top : Tail.{v} 0.024 0.0479 2.468 :=
    Check.useSlot Check.s479 (by norm_num [Tables.scaled,Tables.units])
      (by norm_num [Tables.scaled,Tables.units])
  refine accelerate (Tables.zero (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num)) top
    (by norm_num) (by norm_num) le_rfl (by norm_num) ?_
  rw [div_self (by norm_num),log_one]
  norm_num

def Timely (ρ : Acting L E) (ξ : E) (a : L) :=
  (ρ.gauge ξ).dist a ≤ (n:ℝ)^(2.05155:ℝ) ∨ Reached ρ ξ 0.0131 (cap n 2.08475)

theorem trainingFixed :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → ∀ a : L,
      (ρ.gauge ξ).dist a ≤ (n:ℝ)^(2.08475:ℝ) → Timely ρ ξ a → a ≠ 1 →
      F a < (n:ℝ)^(0.524:ℝ) := by
  filter_upwards [earlyTest.{v},lateTest.{v},eventually_ge_atTop 1]
    with n early late h
  intro L E _ _ ρ ξ p g reg a short good ne
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  by_contra! big
  apply reg.bad
  rcases good with quick|high
  · have st := reg.state (s:=2.05155) (x:=0.0479) np (by norm_num) (by norm_num)
    exact early st (.inl rfl)
      ⟨a,quick.trans (le_mul_of_one_le_left (by positivity) (by norm_num)),ne,.inl ⟨big,.inr (by norm_num)⟩⟩
  have st := reg.state (s:=2.08475) (x:=0.0479) np (by norm_num) (by norm_num)
  exact late st (.inr high)
    ⟨a,short.trans (le_mul_of_one_le_left (by positivity) (by norm_num)),ne,.inl ⟨big,.inr (by norm_num)⟩⟩

end Chain

end Ten.Passage
end

/-!
## A precise interface for training with a small ball and no fixed point exit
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

/-- A large cost for the first accurate pair law has a second use. Either
the refined fixed point or volume test at height x succeeds, or we can
construct the law much more cheaply. -/
def fieldSize (ρ : Acting L E) (ξ : E) :=
  max 1 (log ((Centres.zone ρ ξ ((n:ℝ)^(1.57:ℝ))).card:ℝ))

theorem lowerStart (xp : 0 < x) (xt : x ≤ 0.002) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → PairInput ρ ξ → FullLift (ρ.gauge ξ) →
      fieldSize ρ ξ < (n:ℝ)^x →
      Tuned (ρ.gauge ξ) ((n:ℝ)^(1+2*x+0.00001:ℝ)) (Start.first n) := by
  have pass : Pass.{v} 0 (0.50000002+x/2) 0 x (0+2.734494*x) :=
    Tables.zero xp (by linarith only [xt]) (by unfold Tables.target;linarith)
      (by linarith only [xt]) le_rfl
  filter_upwards [accept.{v} pass (show (0:ℝ)<0.001 by norm_num),
    largePower xp 12,largePower (by norm_num : (0:ℝ)<0.02) 6,
    shortBase.{v},firstOutcome.{v},tuneReady,eventually_ge_atTop 1]
    with n run large slack base start tune hn
  intro L E _ _ ρ ξ p g reg pairs lift low
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le np
  have miss : ¬Outcome ρ ξ x (cap n 1.55) := by
    rintro (cy|hit)
    · apply reg.bad
      left
      rw [capAdd pos]
      exact fun v hv => (cy v hv).trans (capMono np (by norm_num))
    apply low.not_ge
    refine le_trans (entryCredit pos large ?_ hit) (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_right slack (by positivity : 0 ≤ (n:ℝ)^(1.55:ℝ))).trans ?_
    rw [← rpow_add pos,show (0.02:ℝ)+1.55=1.57 by norm_num]
  have quiet : Quiet (ρ.gauge ξ) (0.50000002+x/2) := by
    apply noTest (s:=1.11) _ np (by norm_num)
    intro sig
    have mid := run (W:=cap n 1.11) (p:=p) reg.even (by rw [capRoot];exact reg.ready)
      (capPos pos _).le (.inl rfl) (by rw [capRoot]; exact sig)
    exact miss (mid.weaken (costWithin np (by linarith only [xt])))
  obtain ⟨p',a,front,ub⟩ := base pairs (reg.hard np) (by linarith only [xp])
    (by linarith only [xt]) quiet
  have small : a < x := by
    by_contra! big
    exact miss ((start reg.even front xp big).weaken
      (capMono np (by linarith only [xt,ub])))
  exact tune (s:=1+2*x+0.000006) (by linarith only [xp]) (by linarith only [xt])
    (by linarith) (priceRaise np front.start (by unfold initialCost;linarith only [small])) lift

def Allowance (ρ : Acting L E) (ξ : E) (β : ℝ) :=
  0 ≤ β ∧ β ≤ 0.0118 ∧ (0.0118-β)*log n ≤ 9*log (fieldSize ρ ξ)

/-- Three fixed break points suffice. No asymptotic test is used at a
parameter depending on the degree. -/
theorem startingPrice :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Regular ρ ξ p g → PairInput ρ ξ → FullLift (ρ.gauge ξ) →
      ∃ β, Allowance ρ ξ β ∧
        Tuned (ρ.gauge ξ) ((n:ℝ)^(1.012-β:ℝ)) (Start.first n) := by
  filter_upwards [lowerStart.{v} (by norm_num : (0:ℝ)<0.00008) (by norm_num),
    lowerStart.{v} (by norm_num : (0:ℝ)<0.00035) (by norm_num),
    lowerStart.{v} (by norm_num : (0:ℝ)<0.0015) (by norm_num),
    retune.{v},eventually_ge_atTop 1] with n tiny small mid top hn
  intro L E _ _ ρ ξ p g reg pairs lift
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le np
  have price {y : ℝ} (h : ¬fieldSize ρ ξ < (n:ℝ)^y) :
      y*log n ≤ log (fieldSize ρ ξ) := by
    rw [← log_rpow pos]
    exact log_le_log (by positivity) (le_of_not_gt h)
  have l := log_nonneg np
  by_cases tiny' : fieldSize ρ ξ < (n:ℝ)^(0.00008:ℝ)
  · refine ⟨0.0118,⟨by norm_num,le_rfl,?_⟩,(tiny reg pairs lift tiny').raise
      (rpow_le_rpow_of_exponent_le np (by norm_num))⟩
    have h : 1 ≤ fieldSize ρ ξ := le_max_left _ _
    linarith only [log_nonneg h]
  by_cases small' : fieldSize ρ ξ < (n:ℝ)^(0.00035:ℝ)
  · refine ⟨0.0112,⟨by norm_num,by norm_num,?_⟩,(small reg pairs lift small').raise
      (rpow_le_rpow_of_exponent_le np (by norm_num))⟩
    linarith only [price tiny',l]
  by_cases mid' : fieldSize ρ ξ < (n:ℝ)^(0.0015:ℝ)
  · refine ⟨0.0089,⟨by norm_num,by norm_num,?_⟩,(mid reg pairs lift mid').raise
      (rpow_le_rpow_of_exponent_le np (by norm_num))⟩
    linarith only [price small',l]
  refine ⟨0,⟨le_rfl,by norm_num,?_⟩,by rw [sub_zero];exact top reg pairs lift⟩
  linarith only [price mid',l]

def LargeOrder (D : Law.Gauge L) :=
    ∀ R : ℝ, 0 ≤ R → Tuned D R (Start.first n) → ∃ g : L, n^3 < orderOf g ∧ D.dist g ≤ R

structure Obstacle (ρ : Acting L E) (ξ : E) (g : L) : Prop where
  tune : Tuned (ρ.gauge ξ) ((n:ℝ)^(1.012:ℝ)) (Start.first n)
  long : n^3 < orderOf g
  short : (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.012:ℝ)
  ready : ∃ p, Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ))
  deposit : Reserve ρ ξ g
  advance : ∃ β, Allowance ρ ξ β ∧ (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.012-β:ℝ)
  powers : PowerTest g
  volume : VolumeBound ρ ξ
  fixed : ∀ a : L, (ρ.gauge ξ).dist a ≤ (n:ℝ)^(2.08475:ℝ) →
    Timely ρ ξ a → a ≠ 1 → F a < (n:ℝ)^(0.524:ℝ)

theorem isolate (growth : WordGrowth) (lift : LiftOnHard.{v}) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (alternatingGroup (Fin n)) E} {ξ : E}, Generated (ρ.gauge ξ) → LargeOrder (ρ.gauge ξ) →
      ¬Goal ρ ξ 5.1279 → ∃ g : (alternatingGroup (Fin n)), Obstacle ρ ξ g := by
  filter_upwards [fromQuarter growth lift,lift,firstTune.{v},prepare.{v},regularize.{v},
    periodReserve.{v},startingPrice.{v},powerTest,trainingVolume.{v},trainingFixed.{v},eventually_ge_atTop 1]
    with n start upgrade tune prep regular fund cheaper powers vol fixed h
  intro E _ _ ρ ξ gen large bad
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have hard : Hard ρ ξ := ⟨le_rfl,fun z => bad (z.raise np (by norm_num))⟩
  obtain ⟨mov,op⟩ := start gen hard
  have full := upgrade gen hard mov op.seed
  obtain ⟨p,r⟩ := op.base.ready (s:=1.11) np (by norm_num)
  have first := tune le_rfl bad op.pairs r full
  obtain ⟨g,o,d⟩ := large _ (by positivity) first
  have pre := prep le_rfl bad r
  have reg := regular pre o d
  obtain ⟨β,pay,fine⟩ := cheaper reg op.pairs full
  have low := pay.1
  obtain ⟨g',o',step⟩ := large _ (rpow_pos_of_pos (zero_lt_one.trans_le np) _).le fine
  have d' := step.trans (rpow_le_rpow_of_exponent_le np (show 1.012-β ≤ 1.012 by linarith))
  have thin := regular pre o' (d'.trans (rpow_le_rpow_of_exponent_le np (by norm_num)))
  have input : PeriodInput ρ ξ p g' :=
    ⟨le_rfl,fun z => bad (z.raise np (by norm_num)),pre.ready,
      lt_of_le_of_lt (Nat.le_self_pow (by decide) n) o',
      d'.trans (rpow_le_rpow_of_exponent_le np (by norm_num)),thin.thin⟩
  exact ⟨g',fine.raise (rpow_le_rpow_of_exponent_le np (by linarith)),o',d',⟨p,pre.ready⟩,
    fund input,⟨β,pay,step⟩,powers thin.thin,
    vol reg,fixed reg⟩

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Check.s219
#print axioms Ten.Passage.Check.high219
#print axioms Ten.Passage.Chain.tuneReady
#print axioms Ten.Passage.Chain.startDirect
#print axioms Ten.Passage.Chain.startAccel
#print axioms Ten.Passage.Chain.firstTune
#print axioms Ten.Passage.Chain.prepare
#print axioms Ten.Passage.Chain.regularize
#print axioms Ten.Passage.Chain.Regular.state
#print axioms Ten.Passage.Chain.powerTest
#print axioms Ten.Passage.Chain.postpone
#print axioms Ten.Passage.Chain.earlyStop
#print axioms Ten.Passage.Chain.volumeStop
#print axioms Ten.Passage.Chain.firstQuiet
#print axioms Ten.Passage.Chain.improvedQuiet
#print axioms Ten.Passage.Chain.Regular.hard
#print axioms Ten.Passage.Chain.retune
#print axioms Ten.Passage.Chain.convertCount
#print axioms Ten.Passage.Chain.trainingVolume
#print axioms Ten.Passage.Check.high1579
#print axioms Ten.Passage.Chain.anotherAccel
#print axioms Ten.Passage.Chain.lateTest
#print axioms Ten.Passage.Chain.earlyTest
#print axioms Ten.Passage.Chain.trainingFixed
#print axioms Ten.Passage.Chain.lowerStart
#print axioms Ten.Passage.Chain.startingPrice
#print axioms Ten.Passage.Chain.isolate

