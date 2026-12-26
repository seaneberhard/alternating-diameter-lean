import Faster.RealBound
import Faster.Opening
import Faster.Fixed
import Faster.Promotion

/-! Two monotonically increasing quantities pay for every change of radius.
The log volume pays for testing many scales, and the level pays for promotion.
Only the last step may go beyond our upper bound on the potential. -/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN Diameter250.XIII
namespace Diameter250.Faster

def Mid (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → (n:ℝ)^(199/100000:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(679/100:ℝ)*r

def Fixed (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → ¬Separated804 S r →
      diam S ≤ (n:ℝ)^(6816/1000:ℝ)*r

private def cap : ℝ := 14*(2078/1000:ℝ)^176

private lemma cap_big : 290000 ≤ cap := by
  unfold cap
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2078/1000) (by decide : (16:ℕ) ≤ 176))
    (by norm_num : (0:ℝ) ≤ 14))
  norm_num

private lemma cap_one : 1 ≤ cap := (by norm_num : (1:ℝ) ≤ 290000).trans cap_big

variable {n : ℕ} {S : Finset (A n)}

private def firstRadius (n : ℕ) : ℝ :=
  (n:ℝ)^(2001/1000:ℝ)*(n:ℝ)^(231/100:ℝ)

private def exitFactor (n : ℕ) : ℝ :=
  (n:ℝ)^(6816/1000:ℝ)*cap

private lemma first_le (hn : Room n) : (n:ℝ)^(231/100:ℝ) ≤ firstRadius n :=
  le_mul_of_one_le_left (rpow_pos_of_pos hn.pos _).le (one_le_rpow hn.one.le (by norm_num))

private lemma first_one (hn : Room n) : 1 ≤ firstRadius n :=
  (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 231/100)).trans (first_le hn)

set_option exponentiation.threshold 500 in
private lemma volume_price : (2078/1000:ℝ) ≤ (100229/100000:ℝ)^320 := by
  rw [show (320:ℕ) = 64*5 by decide, pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11576/10000)
    (by norm_num : (11576/10000:ℝ) ≤ (100229/100000:ℝ)^64) 5)
  norm_num

private lemma level_price : (290000:ℝ) ≤ (11449/10000:ℝ)^93 := by norm_num

private lemma log_rate {a b x y : ℝ} {m : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (price : a ≤ b^m) (rise : b*x ≤ y) :
    log a + (m:ℝ)*log x ≤ (m:ℝ)*log y := by
  have cost := Real.log_le_log ha price
  have gain := Real.log_le_log (mul_pos hb hx) rise
  rw [Real.log_pow] at cost
  rw [Real.log_mul hb.ne' hx.ne'] at gain
  linarith only [cost, mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)]

private lemma rounded {k : ℕ} (h : 10000 ≤ k) :
    (11449/10000:ℝ)*k ≤ (⌊(1145/1000:ℝ)*k⌋₊ : ℝ) := by
  have big : (10000:ℝ) ≤ k := by exact_mod_cast h
  linarith only [big, Nat.lt_floor_add_one ((1145/1000:ℝ)*k)]

/-- The potential is the logarithm of E(r)^320 k^93. Only the state before
the step needs to satisfy the upper bound on the potential. -/
private lemma change_state (hn : Room n) (mid : Mid n) (fixer : Fixed n)
    (jump : PromotionFast n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (initial : Level S ((n:ℝ)^(231/100:ℝ)) (start n))
    (x : ℝ × ℕ) (hx : state S (firstRadius n) x) (hard : exitFactor n*x.1 < diam S) :
    potential S 320 93 x ≤ (82187/100000:ℝ)*log (n:ℝ) ∧
    ∃ y, state S (firstRadius n) y ∧ y.1 ≤ cap*x.1 ∧
      potential S 320 93 x + 1 ≤ potential S 320 93 y ∧
      y.1 ≤ exp (potential S 320 93 y - potential S 320 93 x)*x.1 := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,lev⟩ := hx
  change firstRadius n ≤ r at hr
  change start n ≤ k at hk
  change Level S r k at lev
  change exitFactor n*r < diam S at hard
  have high := (first_one hn).trans hr
  have r0 := zero_le_one.trans high
  have baseLaw := lev.restrict hk
  have small : volume S r < (n:ℝ)^(199/100000:ℝ) := by
    apply lt_of_not_ge
    intro h
    have e := mid gen high baseLaw h
    have price : (n:ℝ)^(679/100:ℝ) ≤ exitFactor n :=
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (679/100:ℝ) ≤ 6816/1000)).trans
        (le_mul_of_one_le_right (rpow_pos_of_pos hn.pos _).le cap_one)
    exact hard.not_ge (e.trans (mul_le_mul_of_nonneg_right price r0))
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 10000).trans_le
    (hn.start_low.trans hk))
  have ep := kp.trans_le lev.size
  constructor
  · have u := Real.log_le_log ep small.le
    have v := Real.log_le_log kp (lev.size.trans small.le)
    rw [Real.log_rpow hn.pos] at u v
    simp only [potential]
    linarith only [u,v]
  by_cases low : Calm S r
  · have dr : r ≤ cap*r := le_mul_of_one_le_left r0 cap_one
    have sep : Separated804 S (cap*r) := by
      by_contra bad
      have e := fixer gen (high.trans dr) (baseLaw.radius dr) bad
      exact hard.not_ge (e.trans_eq (by unfold exitFactor; ring))
    let t := ⌊(1145/1000:ℝ)*k⌋₊
    have level : Level S (290000*r) t := by
      apply jump gen initial hr hk lev _ small low
      rw [stage, ← mul_assoc]
      exact sep
    have rise : (11449/10000:ℝ)*k ≤ (t:ℝ) := rounded (hn.start_low.trans hk)
    have kt : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp
      ((le_mul_of_one_le_left kp.le (by norm_num : (1:ℝ) ≤ 11449/10000)).trans rise)
    have more : r ≤ 290000*r := le_mul_of_one_le_left r0 (by norm_num)
    have cost := log_rate (by norm_num) (by norm_num) kp level_price rise
    push_cast at cost
    have vol := Real.log_le_log ep (volume_le (S:=S) (T:=S) (ball_mono more))
    have gain : log 290000 ≤ potential S 320 93 (290000*r,t) - potential S 320 93 (r,k) := by
      simp only [potential]
      linarith only [cost,vol]
    refine ⟨(290000*r,t), ⟨hr.trans more,hk.trans kt,level⟩, mul_le_mul_of_nonneg_right cap_big r0, ?_, ?_⟩
    · have one : 1 ≤ log 290000 :=
        log_three.trans (Real.log_le_log (by norm_num) (by norm_num))
      change potential S 320 93 (r,k) + 1 ≤ potential S 320 93 (290000*r,t)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 290000)).mp gain) r0
  · unfold Calm at low
    push Not at low
    obtain ⟨i,hi,top,rise⟩ := low
    let a := (2078/1000:ℝ)^i
    have ap : 0 < a := by unfold a; positivity
    have big : 3 ≤ a := (by norm_num : (3:ℝ) ≤ (2078/1000:ℝ)^2).trans
      (pow_le_pow_right₀ (by norm_num) hi)
    have more : r ≤ a*r := le_mul_of_one_le_left r0 (by linarith only [big])
    have price : a ≤ ((100229/100000:ℝ)^i)^320 := by
      rw [←pow_mul, mul_comm i, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) volume_price i
    have cost := log_rate ap (by positivity) ep price rise.le
    push_cast at cost
    have gain : log a ≤ potential S 320 93 (a*r,k) - potential S 320 93 (r,k) := by
      simp only [potential]
      change log a + 320*log (volume S r) ≤ 320*log (volume S (a*r)) at cost
      linarith only [cost]
    have bound : a ≤ cap :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2078/1000) top).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 14))
    refine ⟨(a*r,k), ⟨hr.trans more,hk,lev.radius more⟩,
      mul_le_mul_of_nonneg_right bound r0, ?_, ?_⟩
    · have one : 1 ≤ log a := log_three.trans (Real.log_le_log (by norm_num) big)
      change potential S 320 93 (r,k) + 1 ≤ potential S 320 93 (a*r,k)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp ap).mp gain) r0

private lemma total_price (hn : Room n) :
    exitFactor n * cap * exp ((82187/100000:ℝ)*log (n:ℝ)) * firstRadius n ≤
      (n:ℝ)^(1195/100:ℝ) := by
  have c : cap * cap ≤ log (n:ℝ)^10 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) hn.long 10)
    norm_num [cap]
  let a : ℝ := 6816/1000 + 82187/100000 + 2001/1000 + 231/100
  have h : a + 1/10^12 ≤ (1195/100:ℝ) := by norm_num [a]
  apply le_trans _ (hn.power h)
  apply le_trans _ (mul_le_mul_of_nonneg_right c (rpow_pos_of_pos hn.pos a).le)
  rw [mul_comm (82187/100000:ℝ), ← Real.rpow_def_of_pos hn.pos]
  unfold firstRadius exitFactor a
  rw [Real.rpow_add hn.pos, Real.rpow_add hn.pos, Real.rpow_add hn.pos]
  exact le_of_eq (by ring)

theorem from_growth_fast (supply : Later.Supply) : RealBound (1195/100) := by
  apply uniform_real (by norm_num)
  filter_upwards [eventually_room, Faster.opening supply, Faster.mid_exit, Faster.fixed_exit,
    Faster.promote] with n hn init mid fixer jump
  intro S gen
  rcases init gen with done | initial
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have law := initial.radius (first_le hn)
  have one : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr
    ((by decide : 1 ≤ 10000).trans hn.start_low)
  have startCost : 0 ≤ potential S 320 93 (firstRadius n,start n) :=
    add_nonneg (mul_nonneg (by norm_num) (log_nonneg (one.trans law.size)))
      (mul_nonneg (by norm_num) (log_nonneg one))
  have price : 0 ≤ exitFactor n := mul_nonneg (rpow_pos_of_pos hn.pos _).le (zero_le_one.trans cap_one)
  apply le_trans _ (total_price hn)
  exact Radius.account (X:=ℝ × ℕ) (r:=Prod.fst) (P:=potential S 320 93)
    (good:=state S (firstRadius n)) cap_one price
    (fun _ hx => zero_le_one.trans ((first_one hn).trans hx.1))
    (change_state hn mid fixer jump gen initial)
    (firstRadius n,start n) ⟨le_rfl,le_rfl,law⟩ startCost
    (mul_nonneg (by norm_num) hn.plus.le)

end Diameter250.Faster
