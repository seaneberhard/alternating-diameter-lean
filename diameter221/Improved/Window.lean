import Improved.Standard
import Sharp

/-!
# Two exits, the shorter window and the intermediate potential

Only the small-level hypothesis of the promotion theorem needs weakening.
The two old prices for transitions are unchanged.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Sharp
namespace Diameter250
variable {n K : ℕ} {S : Finset (A n)} {q r R : ℝ}

def beta : ℝ := 1/10^10
def aVol : ℝ := 9/10^11
def aFix : ℝ := 9/10^4

def plan (q : ℝ) : Parameters :=
  { rates with δ := beta, finish := q, d0 := by norm_num [beta], d1 := by norm_num [beta] }

structure Exits (n : ℕ) (q : ℝ) : Prop where
  high : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^beta ≤ volume S r → diam S ≤ (n:ℝ)^q*r
  sep : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^q*r < diam S → Tight S (36*r)

lemma exits (hn : Room n) {p p' : ℝ} (h : EndCost n aVol p) (h' : EndCost n aFix p')
    (low : 64 ≤ q) (vol : p + 101/100 ≤ q) (fix : p' + 101/100 ≤ q-31) : Exits n q := by
  constructor
  · intro S r gen hr lev high
    exact volume_exit hn (by norm_num [aVol]) (by norm_num [aVol,beta])
      (by norm_num [beta]) h (by linarith) vol gen hr lev high
  intro S r gen hr lev hard
  by_contra bad
  apply hard.not_ge
  have v : 1 ≤ 36*r := by linarith
  have u : r ≤ 36*r := by linarith
  have paid : 36*r ≤ (n:ℝ)*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by have := hn.size; omega : 36 ≤ n))
      (zero_le_one.trans hr)
  rcases tight_volume hn.toLarge gen v (lev.radius u) bad with fast | high
  · apply fast.trans
    apply (mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ (n:ℝ)^40)).trans
    rw [← mul_assoc,← pow_succ,← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by push_cast; linarith)) (zero_le_one.trans hr)
  have t := le_mul_of_one_le_left (zero_le_one.trans v) (one_le_pow₀ (n:=30) hn.one.le)
  apply (volume_exit hn (by norm_num [aFix]) (by norm_num [aFix]) le_rfl h'
    (by linarith) fix gen (v.trans t) (lev.radius (u.trans t)) high).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid
    (by positivity : 0 ≤ (n:ℝ)^30)) (by positivity : 0 ≤ (n:ℝ)^(q-31))).trans
  rw [← mul_assoc ((n:ℝ)^30),← pow_succ,← mul_assoc,
    ← Real.rpow_natCast (n:ℝ) (30+1),← Real.rpow_add hn.pos]
  push_cast
  rw [sub_add_cancel]

lemma log_aVol : log (1/aVol) ≤ 23142/1000 := by
  rw [show 1/aVol = (10/9:ℝ)*10^10 by norm_num [aVol]]
  exact (log_decimal 10 (by norm_num : (0:ℝ)<10/9)).trans (by norm_num)

lemma log_aFix : log (1/aFix) ≤ 7021/1000 := by
  rw [show 1/aFix = (10/9:ℝ)*10^3 by norm_num [aFix]]
  exact (log_decimal 3 (by norm_num : (0:ℝ)<10/9)).trans (by norm_num)

/-- Isolate precisely where the choice of powers costs an exponent K+10. -/
def Powers (n K : ℕ) : Prop :=
  ∀ {S : Finset (A n)} {R : ℝ}, 0 ≤ R → Level S R (start n) →
    ∃ w m, Narrow S ((n:ℝ)^(K+10)*R) K w m

lemma make_window {p : Parameters} (g : TunedGates p S R K) (powers : Powers n K) :
    Window p S ((n:ℝ)^(K+10)*R) := by
  have hn : 1 ≤ n := by linarith [g.large]
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hR := zero_le_one.trans g.base
  have hle : R ≤ (n:ℝ)^(K+10)*R := le_mul_of_one_le_left hR (one_le_pow₀ hn')
  obtain ⟨w,m,c⟩ := powers hR g.initial
  refine ⟨g.large,g.rounding,g.base.trans hle,g.initial.radius hle,
    fun r hr => g.terminal r (hle.trans hr),?_,?_⟩
  · intro r hr k hk hl small hard
    have pos : 1 ≤ start n := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro z
      have hz := g.rounding
      rw [z,Nat.cast_zero,mul_zero] at hz
      norm_num at hz
    exact c.increment r hr (g.fixed r (hle.trans hr) hard) (pos.trans hk)
      (small.le.trans (rpow_le_rpow_of_exponent_le hn' p.d1)) hl
  intro r hr k hk hl small hard
  exact g.promote r (hle.trans hr) k hk hl small w m
    (c.rich hn hr (g.fixed r (hle.trans hr) hard)) (g.fixed r (hle.trans hr) hard)

lemma new_prices (q : ℝ) : Decoder.Plan (plan q) eta theta :=
  ⟨prices.space,prices.fit,prices.spare,prices.repeatCost,by norm_num [plan,beta,eta],prices.ζ⟩

lemma new_promote (q : ℝ) : TunedPromotes (plan q) eta := tuned_promotes limits (new_prices q)

lemma new_height (q : ℝ) (hn : Room n) : 8 ≤ (n:ℝ)^(plan q).δ := by
  rw [Real.rpow_def_of_pos hn.pos]
  apply le_trans _ (add_one_le_exp _)
  change (8:ℝ) ≤ log (n:ℝ) * beta + 1
  unfold beta
  linarith only [hn.long]

lemma window (hn : Room n) (hh : cutoff ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R)
    (level : Level S R (start n)) (hK : 2 ≤ K) (hScale : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (powers : Powers n K) (exit : Exits n q) :
    Window (plan q) S ((n:ℝ)^(K+10)*R) := by
  have round : 2 ≤ (plan q).ζ * start n := by
    change 2 ≤ rates.ζ * start n
    rw [mul_comm]
    have t : 2/rates.ζ ≤ log (n:ℝ) := le_trans (by norm_num [rates,eta]) hn.long
    exact (div_le_iff₀ rates.z0).mp (t.trans ((le_self_pow₀
      (by linarith only [hn.L] : 1 ≤ log (n:ℝ)) (by decide : (4:ℕ) ≠ 0)).trans (Nat.le_ceil _)))
  have three : 3 ≤ n := le_trans (by decide) hn.size
  have hR := zero_le_one.trans hr
  refine make_window (p:=plan q) ?_ powers
  refine ⟨three,hScale,round,hr,level,?_,?_,?_⟩
  · intro r hs lev high
    rw [show (plan q).δ = beta by rfl] at high
    rw [show (plan q).finish = q by rfl]
    exact exit.high gen (hr.trans hs) lev high
  · intro r hs hard
    rw [show (plan q).finish = q by rfl] at hard
    exact exit.sep gen (hr.trans hs) (level.radius hs) hard
  intro r hs k hk hl small w m rich sep
  exact new_promote q hn.toLarge (divisor_room hh) sep (new_height q hn) round hK
    (hR.trans hs) hk hl small rich

end Diameter250
