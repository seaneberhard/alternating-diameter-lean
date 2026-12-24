import Mathlib.Analysis.Complex.ExponentialBounds
import Reduction.Increase

/-!
# Distinguishing volume increases from level increases

The two transitions have very different prices. We use a log potential
whose increase covers the log of the factor actually paid in each step.
At the last step the potential may overshoot its ceiling, so we allow
one additional factor A.
-/
noncomputable section
open Real Vtlean.NonVN

namespace Babai.Radius
variable {X : Type*} {good : X → Prop} {r P : X → ℝ} {A D F H : ℝ}

theorem account (hA : 1 ≤ A) (hF : 0 ≤ F) (hr : ∀ x, good x → 0 ≤ r x)
    (step : ∀ x, good x → F*r x < D → P x ≤ H ∧
       ∃ y, good y ∧ r y ≤ A*r x ∧ P x+1 ≤ P y ∧ r y ≤ exp (P y-P x)*r x)
    (x : X) (hx : good x) (h0 : 0 ≤ P x) (hh : 0 ≤ H) :
    D ≤ F*A*exp H*r x := by
  have a := zero_le_one.trans hA
  have fa := mul_nonneg hF a
  have stop (u : ℝ) (p : 0 ≤ u) : F ≤ F*A*exp u :=
    (le_mul_of_one_le_right hF hA).trans (le_mul_of_one_le_right fa (one_le_exp p))
  have loop (t : ℕ) (z : X) (hz : good z) (hard : F*r z < D) (time : H-P z < t) :
      D ≤ F*A*exp (H-P z)*r z := by
    induction t generalizing z with
    | zero =>
      have := (step z hz hard).1
      rw [Nat.cast_zero] at time
      linarith
    | succ t ih =>
      obtain ⟨bound,y,hy,pay,up,rate⟩ := step z hz hard
      rcases le_or_gt D (F*r y) with done|more
      · apply (done.trans (mul_le_mul_of_nonneg_left pay hF)).trans
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right fa (one_le_exp (sub_nonneg.mpr bound))) (hr z hz)
      rw [Nat.cast_succ] at time
      apply (ih y hy more (by linarith only [time,up])).trans
      apply (mul_le_mul_of_nonneg_left rate
        (mul_nonneg fa (exp_pos (H-P y)).le)).trans
      rw [←mul_assoc, mul_assoc (F*A), ←exp_add,sub_add_sub_cancel]
  rcases le_or_gt D (F*r x) with done|more
  · exact done.trans (mul_le_mul_of_nonneg_right (stop H hh) (hr x hx))
  have lim : H-P x < (↑(⌈H-P x⌉₊+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one
  exact (loop _ x hx more lim).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_self H h0)) fa) (hr x hx))

lemma log_payment {a E E' g s : ℝ} (ha : 0 ≤ a) (hp : 0 < E) (hg : 0 < g)
    (rate : (1+g)*E ≤ E') (cost : s ≤ a*(1-(1+g)⁻¹)) :
    s + a*log E ≤ a*log E' := by
  have w := Real.log_le_log (by positivity) rate
  rw [log_mul (by positivity) hp.ne'] at w
  linarith only [cost,mul_le_mul_of_nonneg_left w ha,
    mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (show 0 < 1+g by positivity)) ha]

end Babai.Radius

namespace Babai.Alt
variable {n k : ℕ} {S : Finset (A n)} {r R a b : ℝ} {p : Parameters}

def potential (S : Finset (A n)) (a b : ℝ) (x : ℝ × ℕ) :=
  a * log (volume S x.1) + b * log (x.2:ℝ)

structure Charges (n : ℕ) (p : Parameters) (a b : ℝ) : Prop where
  pos : 0 ≤ a
  nonneg : 0 ≤ b
  grow : 36/10 ≤ a * (1-(1+p.gain)⁻¹)
  climb : 185/10 ≤ b * (1-(1+99/100*p.ζ)⁻¹)
  price : log p.run ≤ 185/10
  round : 100 ≤ (p.ζ:ℝ) * start n

lemma log36 : log 36 ≤ 36/10 := by
  have w := Real.log_le_log (by norm_num) (show (3:ℝ)/2 ≤ (101/100:ℝ)^41 by norm_num)
  rw [Real.log_pow] at w
  rw [show (36:ℝ)=2^4*(3/2)^2 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast at w ⊢
  linarith only [w,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<101/100),Real.log_two_lt_d9]

namespace Window

variable (w : Window p S R) (c : Charges n p a b)

include w c

lemma change (x : ℝ × ℕ) (hx : state S R x) (hard : (n:ℝ)^p.finish*x.1 < diam S) :
    potential S a b x ≤ ((a+b)*p.δ)*log (n:ℝ) ∧
    ∃ y, state S R y ∧ y.1 ≤ p.stepFactor*x.1 ∧
      potential S a b x+1 ≤ potential S a b y ∧
      y.1 ≤ exp (potential S a b y-potential S a b x)*x.1 := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,hlev⟩ := hx
  change R ≤ r at hr
  change start n ≤ k at hk
  change Level S r k at hlev
  change (n:ℝ)^p.finish*r < diam S at hard
  have hE : volume S r < (n:ℝ)^p.δ :=
    lt_of_not_ge (fun hv => hard.not_ge (w.terminal r hr (hlev.restrict hk) hv))
  have hK := hlev.size.trans_lt hE
  have hr0 := zero_le_one.trans (w.base.trans hr)
  have kn : 0 < (k:ℝ) := Nat.cast_pos.mpr (w.start_pos.trans hk)
  have ep := kn.trans_le hlev.size
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by linarith [w.large])
  constructor
  · have u := log_le_log ep hE.le
    have v := log_le_log kn hK.le
    rw [log_rpow np] at u v
    simp only [potential]
    linarith only [mul_le_mul_of_nonneg_left u c.pos,mul_le_mul_of_nonneg_left v c.nonneg]
  have growth (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 36)
      (he : (1+p.gain)*volume S r ≤ volume S (t*r)) :
      ∃ y, state S R y ∧ y.1 ≤ p.stepFactor*r ∧
        potential S a b (r,k)+1 ≤ potential S a b y ∧
        y.1 ≤ exp (potential S a b y - potential S a b (r,k))*r := by
    have ht'' := le_mul_of_one_le_left hr0 ht
    refine ⟨(t*r,k),⟨hr.trans ht'',hk,hlev.radius ht''⟩,
      mul_le_mul_of_nonneg_right (ht'.trans (le_max_left _ _)) hr0,?_⟩
    have e := Radius.log_payment c.pos ep p.gain_pos he c.grow
    simp only [potential]
    refine ⟨by linarith only [e],mul_le_mul_of_nonneg_right ?_ hr0⟩
    apply ht'.trans
    rw [←Real.log_le_log_iff (by norm_num) (exp_pos _),log_exp]
    linarith only [log36,e]
  by_cases hu : p.C*k*log (n:ℝ) ≤ volume S r
  · by_cases hv : volume S (36*r)-volume S r ≤ p.c*volume S r
    · have h2 : 2 ≤ p.ζ * k := w.rounding.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hk) p.z0.le)
      have hc := le_mul_of_one_le_left hr0 p.run1
      refine ⟨(p.run*r,p.nextLevel k),⟨hr.trans hc,hk.trans (p.nextLevel_le h2),
        w.jump r hr k hk hlev hK hard hu hv⟩,
        mul_le_mul_of_nonneg_right (le_max_right _ _) hr0,?_⟩
      have h100 : 100 ≤ p.ζ*k := c.round.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hk) p.z0.le)
      have large : (1+99/100*p.ζ)*(k:ℝ) ≤ (p.nextLevel k:ℝ) := by
        unfold Parameters.nextLevel
        linarith only [h100,Nat.lt_floor_add_one ((1+p.ζ)*(k:ℝ))]
      have e := Radius.log_payment c.nonneg kn (mul_pos (by norm_num) p.z0) large c.climb
      have v := mul_le_mul_of_nonneg_left
        (log_le_log ep (volume_le (ball_mono hc))) c.pos
      simp only [potential]
      refine ⟨by linarith only [e,v],mul_le_mul_of_nonneg_right ?_ hr0⟩
      rw [←Real.log_le_log_iff (zero_lt_one.trans_le p.run1) (exp_pos _),log_exp]
      linarith only [e,v,c.price]
    apply growth 36 (by norm_num) le_rfl
    have hs : p.gain ≤ p.c := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_right hs ep.le,lt_of_not_ge hv]
  exact growth 18 (by norm_num) (by norm_num)
    (p.additive_gain ep.le (lt_of_not_ge hu) (w.increment r hr k hk hlev hK hard))

theorem pay (np : 0 < (n:ℝ)) :
    diam S ≤ (n:ℝ)^p.finish * p.stepFactor * (n:ℝ)^((a+b)*p.δ) * R := by
  have hr (x : ℝ × ℕ) (hx : state S R x) : 0 ≤ x.1 :=
    le_trans (zero_le_one.trans w.base) hx.1
  have hk : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr w.start_pos
  have z : 0 ≤ potential S a b (R,start n) :=
    add_nonneg (mul_nonneg c.pos (log_nonneg (hk.trans w.initial.size)))
      (mul_nonneg c.nonneg (log_nonneg hk))
  rw [Real.rpow_def_of_pos np ((a+b)*p.δ),mul_comm (log (n:ℝ))]
  exact Radius.account p.stepFactor_one (rpow_pos_of_pos np p.finish).le hr
    (w.change c) (R,start n) ⟨le_rfl,le_rfl,w.initial⟩ z
    (mul_nonneg (mul_nonneg (add_nonneg c.pos c.nonneg) p.d0.le)
      (zero_le_one.trans w.log_lower))

end Window
end Babai.Alt
