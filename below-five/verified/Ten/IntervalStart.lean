import Ten.BurstBlock
import Ten.AcceleratedCost
import Mathlib.Data.Finset.Max

/-!
# Cost of a variable number of accelerated blocks

The clock records a lower bound on the gain of log log t. At a stop
below the target it gives the cost at the actual height reached. We
only have to pay one extra block for a possible overshoot.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Interval

variable {n t s i : ℕ} {x u C F : ℝ}

def Clock (n : ℕ) (x C : ℝ) (t i : ℕ) : Prop :=
  (i:ℝ)*C ≤ (log (n:ℝ)+C)*(log (log (t:ℝ)) - log (x*log (n:ℝ)))

theorem startClock (hn : 1 < (n:ℝ)) (hx : 0 < x) (hc : 0 < C)
    (low : (n:ℝ)^x ≤ t) : Clock n x C t 0 := by
  have np := zero_lt_one.trans hn
  have h := log_le_log (by positivity) low
  rw [log_rpow np] at h
  have e := log_pos hn
  unfold Clock
  rw [Nat.cast_zero,zero_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log (by positivity) h))

theorem Clock.more (h : Clock n x C t i)
    (step : C ≤ (log (n:ℝ)+C)*(log (log (s:ℝ))-log (log (t:ℝ)))) :
    Clock n x C s (i+1) := by
  unfold Clock at *
  rw [Nat.cast_succ]
  linarith only [h,step]

def scale (n : ℕ) (x u C F : ℝ) :=
  F^(log (u/x)) * (n:ℝ)^((log F/C)*log (u/x))

theorem Clock.cap (h : Clock n x C t i) (hn : 1 < (n:ℝ)) (hc : 0 < C) (hx : 0 < x)
    (hf : 1 ≤ F) (low : (n:ℝ)^x ≤ t) (high : (t:ℝ) ≤ (n:ℝ)^u) :
    F^i ≤ scale n x u C F := by
  have np := zero_lt_one.trans hn
  have tp := (rpow_pos_of_pos np x).trans_le low
  have a := log_le_log tp high
  rw [log_rpow np] at a
  have b := log_le_log (rpow_pos_of_pos np x) low
  rw [log_rpow np] at b
  have lp := log_pos hn
  have hq := (mul_pos hx lp).trans_le b
  have hu := pos_of_mul_pos_left (hq.trans_le a) lp.le
  have bound : (i:ℝ)*C ≤ (log (n:ℝ)+C)*log (u/x) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have z := log_le_log hq a
    rw [log_mul hu.ne' lp.ne'] at z
    rw [log_mul hx.ne' lp.ne',log_div hu.ne' hx.ne']
    linarith only [z]
  have fp := zero_lt_one.trans_le hf
  unfold scale
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_rpow fp,log_rpow np]
  have q := mul_le_mul_of_nonneg_right bound (log_nonneg hf)
  field_simp
  linarith only [q]

end Ten.Interval
end

/-!
## The earlier laws available at every start of an interval

There is a witness at each delay up to D. Different delays do not
need independent witnesses. The same initial law can serve at each
of the first D delays for a one-time increase in the squared budget.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Interval

open Ten.Twist

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E) (M : ℕ)

def Live (t : ℕ) (w : ℝ) : Prop :=
  ∃ p : Law H, traceAt p.gram.w (fun g : H => g.val) t M ≤ 2 ∧ a.Budget ξ p M w

def Saved (K F : ℝ) (D t : ℕ) (w : ℝ) : Prop :=
  ∀ i ≤ D, ∃ s : ℕ, s ≤ t ∧ (t:ℝ) ≤ (s:ℝ)*K^i ∧ Live a ξ M s (w/F^i)

variable {a ξ M} {s t D : ℕ} {w K F : ℝ}

theorem Live.begin (h : Live a ξ M t w) (hw : 0 ≤ w) (hk : 1 ≤ K) (hf : 1 ≤ F)
    (D : ℕ) : Saved a ξ M K F D t (w*F^D) := by
  intro i hi
  obtain ⟨p,mix,pay⟩ := h
  have fp : 0 < F := by linarith
  refine ⟨t,le_rfl,le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk),p,mix,pay.grow ?_⟩
  exact (le_div_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf hi) hw)

theorem Saved.now (h : Saved a ξ M K F D t w) : Live a ξ M t w := by
  obtain ⟨s,low,high,e⟩ := h 0 (Nat.zero_le _)
  rw [pow_zero,mul_one] at high
  have eq : t = s := le_antisymm (by exact_mod_cast high) low
  rw [pow_zero,div_one,← eq] at e
  exact e

theorem Saved.add (h : Saved a ξ M K F D t w) (hk : 1 ≤ K) (hf : 1 ≤ F)
    (le : t ≤ s) (up : (s:ℝ) ≤ (t:ℝ)*K) (g : Live a ξ M s (F*w)) :
    Saved a ξ M K F D s (F*w) := by
  have kp := zero_lt_one.trans_le hk
  have fp := zero_lt_one.trans_le hf
  intro i hi
  cases i with
  | zero => exact ⟨s,le_rfl,by simp,by simpa only [pow_zero,div_one] using g⟩
  | succ i =>
    obtain ⟨t',earlier,lower,old⟩ := h i (by omega)
    refine ⟨t',earlier.trans le,up.trans ?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right lower kp.le
    · rw [pow_succ',mul_div_mul_left _ _ fp.ne']
      exact old

theorem Live.output (g : Live a ξ M t w) :
    ∃ p : Law H, traceAt p.gram.w (fun x : H => x.val) t M ≤ 2 ∧
      a.rmsSq ξ p.gram*M ≤ w ∧ a.rmsSq ξ (p.gram.power M) ≤ w := by
  obtain ⟨p,tr,pay⟩ := g
  exact ⟨p,tr,pay.cost,pay.powers le_rfl⟩

end Ten.Interval
end

/-!
## Stopping a sequence of blocks

The predicate P describes the stored data and T the input needed for
one advance. A stop below the target supplies the data and violates T.
The budget there is bounded using the actual height of the stop.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace Ten.Interval

variable {n : ℕ} {x u C F K w : ℝ}

def Step (n : ℕ) (x u C F K : ℝ) (P T : ℕ → ℝ → Prop) : Prop :=
  ∀ t : ℕ, ∀ b : ℝ, (n:ℝ)^x ≤ t → (t:ℝ) < (n:ℝ)^u → 0 < b → P t b → T t b →
    ∃ s : ℕ, t < s ∧ (s:ℝ) ≤ (t:ℝ)*K ∧ P s (F*b) ∧
      C ≤ (log (n:ℝ)+C)*(log (log (s:ℝ))-log (log (t:ℝ)))

theorem stop (hn : 1 < (n:ℝ)) (hx : 0 < x) (hc : 0 < C) (hf : 1 ≤ F) (hk : 1 ≤ K)
    (P T : ℕ → ℝ → Prop) (step : Step n x u C F K P T) {s : ℕ}
    (low : (n:ℝ)^x ≤ s) (start : (s:ℝ) < (n:ℝ)^u) (hw : 0 < w) (first : P s w) :
    ∃ t : ℕ, ∃ b : ℝ, (n:ℝ)^x ≤ t ∧ 0 < b ∧ P t b ∧
      (((n:ℝ)^u ≤ t ∧ (t:ℝ) ≤ (n:ℝ)^u*K ∧ b ≤ F*scale n x u C F*w) ∨
       ((t:ℝ) < (n:ℝ)^u ∧ ¬ T t b ∧
        ∀ v : ℝ, (t:ℝ) ≤ (n:ℝ)^v → b ≤ scale n x v C F*w)) := by
  have fp := zero_lt_one.trans_le hf
  let good := fun t : ℕ => (n:ℝ)^x ≤ t ∧ (t:ℝ) < (n:ℝ)^u ∧
    ∃ i : ℕ, P t (F^i*w) ∧ Clock n x C t i
  let choices := (range (⌈(n:ℝ)^u⌉₊+1)).filter good
  have mem (t : ℕ) (g : good t) : t ∈ choices := by
    have up := g.2.1.le.trans (Nat.le_ceil ((n:ℝ)^u))
    have b : t ≤ ⌈(n:ℝ)^u⌉₊ := by exact_mod_cast up
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩
  have seed : s ∈ choices := mem s ⟨low,start,0,by simpa using first,startClock hn hx hc low⟩
  obtain ⟨t,live,maximal⟩ := exists_max_image choices id ⟨s,seed⟩
  obtain ⟨lo,hi,i,old,paid⟩ := (mem_filter.mp live).2
  by_cases test : T t (F^i*w)
  · obtain ⟨v,up,under,next,gain⟩ := step _ _ lo hi (by positivity) old test
    have lo' := lo.trans (show (t:ℝ) ≤ (v:ℝ) by exact_mod_cast up.le)
    have finish : (n:ℝ)^u ≤ v := by
      by_contra! fail
      have ok : good v :=
        ⟨lo',fail,i+1,by rw [pow_succ',mul_assoc];exact next,paid.more gain⟩
      exact up.not_ge (maximal _ (mem _ ok))
    refine ⟨v,_,lo',by positivity,next,Or.inl ⟨finish,?_,?_⟩⟩
    · exact under.trans (mul_le_mul_of_nonneg_right hi.le (zero_le_one.trans hk))
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (paid.cap hn hc hx hf lo hi.le) hw.le) fp.le
  · refine ⟨t,_,lo,by positivity,old,Or.inr ⟨hi,test,fun v top => ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (paid.cap hn hc hx hf lo top) hw.le

end Ten.Interval
end

/-!
## Parameters of one interval

The delay bound D and the multiplier S are fixed throughout the
interval. The exponent of the squared cost is log F divided by C,
where F is the factor of increase of the squared allowance and C is
the lower bound on progress in logarithmic height.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Interval
open Ten.Burst Ten.Involution

structure Plan where
  m : ℕ
  k : ℕ
  j : ℕ
  D : ℕ
  x : ℝ
  Y : ℝ
  β : ℝ
  G : ℝ
  f : ℝ
  S : ℝ
  hm : 0 < m
  mh : m ≤ 20000
  many : 3*m ≤ k
  times : (j+j)*m = m+k
  hx : 0 < x
  range : x ≤ Y
  hy : Y ≤ 1/4
  hb : 1/2 ≤ β
  ht : β+0.00003 ≤ 1
  hg : exp (tally (β+0.00003) 0.99999 Y m k) ≤ G
  hs : 1+2.415*m*f^2 ≤ S

namespace Plan

variable (p : Plan)

def M := (p.j+p.j)*p.m
def K := exp (tally (p.β+0.00003) 0.99999 p.Y p.m p.k)
def C := tally (p.β+0.00003) 0.99997 p.x p.m p.k / p.x
def F := (↑(p.j+p.j:ℕ):ℝ)*p.S/(1-1/10^8)^2

theorem band : ∃ δ, Band p.x p.Y (p.β+0.00003) δ (p.m+p.k) :=
  chooseBand p.hx p.hy (by linarith only [p.hb]) p.ht _

theorem positiveC : 0 < p.C := by
  obtain ⟨δ,h⟩ := p.band
  have : 0 < p.k := by have := p.many;have := p.hm;omega
  exact div_pos (tallyPos h p.range _ this) p.hx

theorem lowerK : 1 ≤ p.K := by
  obtain ⟨δ,h⟩ := p.band
  apply one_le_exp_iff.mpr
  exact Finset.sum_nonneg fun i _ =>
    (chargePos h p.range le_rfl (by norm_num : (0:ℝ) < 0.99999) (by norm_num) p.m i).le

theorem lowerF : 1 ≤ p.F := by
  have j : 1 ≤ (↑(p.j+p.j:ℕ):ℝ) := by
    have a : 0 < (p.j+p.j)*p.m := p.times.symm ▸ Nat.add_pos_left p.hm _
    exact_mod_cast (Nat.pos_of_mul_pos_right a)
  have hs : 1 ≤ p.S := le_trans (le_add_of_nonneg_right (by positivity)) p.hs
  unfold F
  rw [le_div_iff₀ (by norm_num)]
  exact le_trans (by norm_num) (one_le_mul_of_one_le_of_one_le j hs)

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)

def Data (t : ℕ) (w : ℝ) : Prop := Saved a ξ p.M p.K p.F p.D t w

def Input (t : ℕ) (w : ℝ) : Prop :=
  ∃ B : Law H, ∃ R : ℝ, 0 ≤ R ∧ a.rmsSq ξ B ≤ p.f^2*w ∧
    cosetBound B.w ((n:ℝ)^(-(p.G*t))) ∧ B.inside (a.gauge ξ) R ∧
    ∀ g, (a.gauge ξ).dist g ≤ 2*((p.m+p.k:ℕ):ℝ)*(R+10^5*√w) → g^2 ≠ 1 →
      (fixedCount (Fin n) g:ℝ) ≤ (n:ℝ)^p.β

end Plan
end Ten.Interval
end

#print axioms Ten.Interval.Clock.cap
#print axioms Ten.Interval.Saved.add
#print axioms Ten.Interval.Live.output
#print axioms Ten.Interval.stop
#print axioms Ten.Interval.Plan.positiveC
#print axioms Ten.Interval.Plan.lowerF
