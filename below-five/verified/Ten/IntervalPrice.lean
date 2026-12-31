import Ten.IntervalStart

/-!
# The actual interval, with earlier laws and a terminal obstruction

We consider any degree sufficiently large in terms of the parameters
of the interval. If the target is missed, the conclusion exhibits data
at a specific earlier level at which the next input is unavailable.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Interval.Plan
open Ten.Burst Ten.Involution

universe u
variable (p : Plan)

theorem progress :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E) (y : ℝ), y ≤ p.Y →
    Step n p.x y p.C p.F p.K (p.Data a ξ) (p.Input a ξ) := by
  filter_upwards [budgetBlock.{u} p.hm p.mh p.many p.times p.hx p.hy p.hb p.ht p.hg p.hs,
    eventually_ge_atTop 1] with n next hn
  intro H E _ _ a ξ y high t w lo top hw data h
  obtain ⟨q,hit,budget⟩ := Saved.now data
  obtain ⟨B,R,hr,energy,cap,near,test⟩ := h
  have hY := top.le.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) high)
  have e := sq_sqrt hw.le
  obtain ⟨s,q',up,bound,charge,trace,paid⟩ :=
    next t lo hY a ξ q B (sqrt_pos.mpr hw) hr (by rwa [e]) (by rwa [e]) cap near test hit
  rw [e] at paid
  exact ⟨s,up,bound,Saved.add data p.lowerK p.lowerF up.le bound ⟨q',trace,paid⟩,charge⟩

theorem runFrom :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E) (y : ℝ), y ≤ p.Y →
    ∀ (s : ℕ) (w : ℝ), (n:ℝ)^p.x ≤ s → (s:ℝ) < (n:ℝ)^y → 0 < w →
    Live a ξ p.M s w →
    ∃ t : ℕ, ∃ b : ℝ, (n:ℝ)^p.x ≤ t ∧ 0 < b ∧ (w ≤ b ∧ p.Data a ξ t b) ∧
      (((n:ℝ)^y ≤ t ∧ (t:ℝ) ≤ (n:ℝ)^y*p.K ∧ b ≤ p.F*scale n p.x y p.C p.F*(w*p.F^p.D)) ∨
       ((t:ℝ) < (n:ℝ)^y ∧ ¬ p.Input a ξ t b ∧
        ∀ v : ℝ, (t:ℝ) ≤ (n:ℝ)^v → b ≤ scale n p.x v p.C p.F*(w*p.F^p.D))) := by
  filter_upwards [Plan.progress.{u} p,eventually_ge_atTop 2] with n step hn
  intro H E _ _ a ξ y high s w low small hw seed
  have fp := zero_lt_one.trans_le p.lowerF
  have live := seed.begin hw.le p.lowerK p.lowerF p.D
  let Q := fun t b => w ≤ b ∧ p.Data a ξ t b
  have advance : Step n p.x y p.C p.F p.K Q (p.Input a ξ) := by
    intro t b lo hi hb q ok
    obtain ⟨t',h,up,data,c⟩ := step a ξ y high t b lo hi hb q.2 ok
    exact ⟨t',h,up,⟨q.1.trans (le_mul_of_one_le_left hb.le p.lowerF),data⟩,c⟩
  exact stop (by exact_mod_cast (show 1 < n from hn)) p.hx p.positiveC p.lowerF p.lowerK
    Q _ advance low small (mul_pos hw (pow_pos fp _))
    ⟨le_mul_of_one_le_right hw.le (one_le_pow₀ p.lowerF),live⟩

end Ten.Interval.Plan
end

/-!
## Moving from the end of one interval to the start of another

An output law at time M can always be written as an independent
quotient at time one. The energy bound is preserved. An input at
time one can pay for a new interval by multiplying the squared
allowance by 2 M. These statements hold at every positive time.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten

namespace Law

open Ten.Coupon Ten.Twist

section
variable {G : Type*} [Group G] [Fintype G] (p : Law G)

theorem powerPair (k l : ℕ) : p.power (k+l) = (p.power k).prod (p.power l) := by
  induction k with
  | zero => rw [zero_add,power,unitLeft]
  | succ k ih => rw [Nat.succ_add,power,ih,power,assoc]

theorem halfGram (M : ℕ) : (p.halfLaw M).gram = p.gram.power M := by
  obtain ⟨k,hk⟩ : ∃ k, M = k+k ∨ M = k+k+1 := ⟨M/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [half_even,gram,p.gram.symPower p.gramSym,powerPair]
  · rw [half_odd,gram,reverseOrder,p.gram.symPower p.gramSym,assoc,← assoc p.rev p,
      ← gram,← power,← powerPair,Nat.add_assoc]

end

theorem powerTrace {n : ℕ} {H : Subgroup (Perm (Fin n))} (p : Law H) (t m : ℕ) :
    traceAt (p.power m).w (fun g : H => g.val) t 1 =
      traceAt p.w (fun g : H => g.val) t m := by
  rw [asTrace,asTrace,pow_one,op_power]

end Law

namespace Interval

open Ten.Twist

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E)

def AtTrace (t : ℕ) (w : ℝ) : Prop :=
  ∃ p : Law H, traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2 ∧ a.rmsSq ξ p.gram ≤ w

variable {a ξ} {M s t : ℕ} {w u : ℝ}

theorem Live.toTrace (h : Live a ξ M t w) : AtTrace a ξ t w := by
  obtain ⟨p,hit,_,pay⟩ := h.output
  refine ⟨p.halfLaw M,?_⟩
  rw [Law.halfGram,Law.powerTrace]
  exact ⟨hit,pay⟩

theorem AtTrace.weaken (h : AtTrace a ξ t w) (hu : w ≤ u) : AtTrace a ξ t u := by
  obtain ⟨p,tr,e⟩ := h
  exact ⟨p,tr,e.trans hu⟩

theorem AtTrace.shorter (h : AtTrace a ξ t w) (hst : s ≤ t) (hn : t ≤ n) :
    AtTrace a ξ s w := by
  obtain ⟨p,tr,e⟩ := h
  refine ⟨p,?_,e⟩
  have c : t ≤ Fintype.card (Fin n) := by simpa using hn
  exact (trace_length _ _ hst c (p.op_pos t) _).trans tr

theorem AtTrace.begin (h : AtTrace a ξ t w) (hm : 0 < M) :
    Live a ξ M t (2*M*w) := by
  obtain ⟨p,tr,e⟩ := h
  refine ⟨p,?_,(a.firstBudget ξ p M).grow (mul_le_mul_of_nonneg_left e (by positivity))⟩
  exact (trace_time _ _ p.gram.nn p.gram.total (p.op_pos t) hm).trans tr

end Interval
end Ten
end

/-!
## Uniform price in the exponent

All of the constants for this interval, including the factor for the
initial delayed laws and the last step, fit in any prescribed positive
allowance in the exponent. This is uniform in the stopping height.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Interval.Plan

variable (p : Plan)

def charge (v : ℝ) := (log p.F / p.C)*log (v/p.x)

theorem timePos : 0 < p.M := by
  unfold M
  rw [p.times]
  exact Nat.add_pos_left p.hm _

theorem chargeNN {v : ℝ} (hv : p.x ≤ v) : 0 ≤ p.charge v :=
  mul_nonneg (div_nonneg (log_nonneg p.lowerF) p.positiveC.le)
    (log_nonneg ((one_le_div p.hx).mpr hv))

theorem scaleBound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (v w : ℝ), p.x ≤ v → v ≤ p.Y → 0 < w →
    p.F*scale n p.x v p.C p.F*(2*p.M*w*p.F^p.D) ≤ w*(n:ℝ)^(p.charge v+ε) := by
  let A := p.F*p.F^(log (p.Y/p.x))*(2*p.M*p.F^p.D)
  have large : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually (eventually_ge_atTop A),eventually_ge_atTop 1] with n h hn
  intro v w hv high hw
  have fp := zero_lt_one.trans_le p.lowerF
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have b := rpow_le_rpow_of_exponent_le p.lowerF
    (log_le_log (div_pos (p.hx.trans_le hv) p.hx) (div_le_div_of_nonneg_right high p.hx.le))
  rw [rpow_add np]
  calc
    _ = w*(n:ℝ)^(p.charge v)*(p.F*p.F^(log (v/p.x))*(2*p.M*p.F^p.D)) := by
      unfold scale charge
      ring
    _ ≤ w*(n:ℝ)^(p.charge v)*A := by unfold A;gcongr
    _ ≤ _ := by rw [mul_assoc w];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) hw.le

theorem room :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, y ≤ p.Y → (n:ℝ)^y*p.K ≤ (n:ℝ) := by
  have z : p.Y < 1 := by linarith only [p.hy]
  have large : Tendsto (fun n : ℕ => (n:ℝ)^(1-p.Y)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr z)).comp tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually (eventually_ge_atTop p.K),eventually_ge_atTop 1] with n h hn
  intro y hy
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have a := mul_le_mul (rpow_le_rpow_of_exponent_le np hy) h (zero_le_one.trans p.lowerK)
    (by positivity)
  rwa [← rpow_add (zero_lt_one.trans_le np),show p.Y + (1-p.Y) = 1 by ring,Real.rpow_one] at a

end Ten.Interval.Plan
end

/-!
## The complete interval alternative

Either the target is reached, with a law reusable at the next stage,
or there is a specific earlier height with all the saved data but no
admissible auxiliary law and fixed-letter test at the same time.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Interval

universe u
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E)

def Reached (y w : ℝ) : Prop :=
  ∃ t : ℕ, (n:ℝ)^y ≤ t ∧ t ≤ n ∧ AtTrace a ξ t w

theorem Reached.weaken {a : Acting H E} {ξ : E} {y w b : ℝ}
    (h : Reached a ξ y w) (le : w ≤ b) : Reached a ξ y b := by
  obtain ⟨t,lo,hi,e⟩ := h
  exact ⟨t,lo,hi,e.weaken le⟩

namespace Plan

variable (p : Plan)

def Stall (a : Acting H E) (ξ : E) (y w ε : ℝ) : Prop :=
  ∃ v : ℝ, ∃ t : ℕ, ∃ b : ℝ, p.x ≤ v ∧ v < y ∧ (n:ℝ)^v = (t:ℝ) ∧
    w ≤ b ∧ b ≤ w*(n:ℝ)^(p.charge v+ε) ∧
    p.Data a ξ t b ∧ ¬ p.Input a ξ t b

theorem alternativeFrom {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E) (y w : ℝ), p.x ≤ y → y ≤ p.Y → 0 < w →
    Reached a ξ p.x w →
    Reached a ξ y (w*(n:ℝ)^(p.charge y+ε)) ∨ p.Stall a ξ y w ε := by
  filter_upwards [Plan.runFrom.{u} p,p.room,p.scaleBound he,eventually_ge_atTop 2]
    with n run room price hn
  intro H E _ _ a ξ y w low high hw start
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have nn := zero_lt_one.trans np
  obtain ⟨s,base,hs,tr⟩ := start
  by_cases early : (n:ℝ)^y ≤ s
  · have e := one_le_rpow np.le (add_nonneg (p.chargeNN low) he.le)
    exact Or.inl ⟨s,early,hs,tr.weaken (le_mul_of_one_le_right hw.le e)⟩
  have pos := p.timePos
  have fp := zero_lt_one.trans_le p.lowerF
  obtain ⟨t,b,lo,hb,⟨floor,live⟩,endCase⟩ :=
    run a ξ y high s (2*p.M*w) base (lt_of_not_ge early) (by positivity) (tr.begin pos)
  rcases endCase with ⟨up,cap,cost⟩ | ⟨short,fail,bound⟩
  · have tSmall : t ≤ n := by exact_mod_cast cap.trans (room y high)
    exact Or.inl ⟨t,up,tSmall,(Saved.now live).toTrace.weaken (cost.trans (price _ _ low high hw))⟩
  · let v := log (t:ℝ) / log (n:ℝ)
    have tp := (rpow_pos_of_pos nn p.x).trans_le lo
    have eq : (n:ℝ)^v = (t:ℝ) := by
      rw [rpow_def_of_pos nn]
      unfold v
      rw [mul_div_cancel₀ _ (log_pos np).ne',exp_log tp]
    have lower := (rpow_le_rpow_left_iff np).mp (lo.trans_eq eq.symm)
    have upper := (rpow_lt_rpow_left_iff np).mp (eq.trans_lt short)
    have e := bound v eq.ge
    have fw : w ≤ b := by
      have hm : (1:ℝ) ≤ p.M := by exact_mod_cast pos
      exact le_trans (le_mul_of_one_le_left hw.le (by linarith only [hm])) floor
    refine Or.inr ⟨v,t,b,lower,upper,eq,fw,?_,live,fail⟩
    refine le_trans ?_ (price v w lower (upper.le.trans high) hw)
    rw [mul_assoc]
    exact e.trans (le_mul_of_one_le_left (hb.le.trans e) p.lowerF)

end Plan
end Ten.Interval
end

#print axioms Ten.Interval.Plan.progress
#print axioms Ten.Interval.Plan.runFrom
#print axioms Ten.Law.halfGram
#print axioms Ten.Interval.Live.toTrace
#print axioms Ten.Interval.AtTrace.begin
#print axioms Ten.Interval.Plan.scaleBound
#print axioms Ten.Interval.Plan.room
#print axioms Ten.Interval.Plan.alternativeFrom
