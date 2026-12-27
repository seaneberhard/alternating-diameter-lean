import SoftBase
import FastFixed
import OrderPromotion
import LowAccount
import FineReach
import ReachOpen
import UniversalStart

/-! Start at any radius that supports the opening law and all future
promotions. The price no longer depends on the way powers are obtained. -/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN Diameter250.XIII
namespace Diameter250.Faster.Independent.FineAt
def Mid (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → (n:ℝ)^(2/1000:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(67171/10000:ℝ)*r

def Fixed (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → ¬Separated804 S r →
      diam S ≤ (n:ℝ)^(6354/1000:ℝ)*r

def softState {n : ℕ} (S : Finset (A n)) (R : ℝ) (x : ℝ × ℕ) : Prop :=
  R ≤ x.1 ∧ start n ≤ x.2 ∧ SoftLevel S x.1 x.2

private def cap : ℝ := 10^120

private lemma cap_big : 17000 ≤ cap := by norm_num [cap]

private lemma cap_one : 1 ≤ cap := (by norm_num : (1:ℝ) ≤ 17000).trans cap_big

variable {n : ℕ} {R : ℝ} {S : Finset (A n)}

def CanPromote (S : Finset (A n)) (R : ℝ) : Prop :=
    ∀ {r : ℝ} {k : ℕ}, R ≤ r →
      start n ≤ k → Level S r (start n) → SoftLevel S r k → Separated804 S (14*stage r 219) →
      volume S r < (n:ℝ)^(2/1000:ℝ) → Calm S r →
      SoftLevel S (17000*r) ⌊(1145/1000:ℝ)*k⌋₊

private def exitFactor (n : ℕ) : ℝ := (n:ℝ)^(67171/10000:ℝ)*cap

private lemma level_price : (17000:ℝ) ≤ (11449/10000:ℝ)^72 := by norm_num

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

/-- The potential is the logarithm of E(r)^264 k^72. Only the state before
the step needs to satisfy the upper bound on the potential. -/
private lemma change_state (hn : Room n) (hR : 1 ≤ R) (initial : Level S R (start n)) (mid : Mid n) (fixer : Fixed n)
    (jump : CanPromote S R) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (x : ℝ × ℕ) (hx : softState S R x) (hard : exitFactor n*x.1 < diam S) :
    potential S 264 72 x ≤ (672/1000:ℝ)*log (n:ℝ) ∧
    ∃ y, softState S R y ∧ y.1 ≤ cap*x.1 ∧
      potential S 264 72 x + 1 ≤ potential S 264 72 y ∧
      y.1 ≤ exp (potential S 264 72 y - potential S 264 72 x)*x.1 := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,lev⟩ := hx
  change R ≤ r at hr
  change start n ≤ k at hk
  change SoftLevel S r k at lev
  change exitFactor n*r < diam S at hard
  have high := hR.trans hr
  have r0 := zero_le_one.trans high
  have baseLaw := initial.radius hr
  have small : volume S r < (n:ℝ)^(2/1000:ℝ) := by
    apply lt_of_not_ge
    intro h
    have e := mid gen high baseLaw h
    have price : (n:ℝ)^(67171/10000:ℝ) ≤ exitFactor n :=
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (67171/10000:ℝ) ≤ 67171/10000)).trans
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
      apply hard.not_ge
      apply e.trans
      rw [← mul_assoc,exitFactor]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (by unfold cap; positivity)) r0
    let t := ⌊(1145/1000:ℝ)*k⌋₊
    have level : SoftLevel S (17000*r) t := by
      apply jump hr hk baseLaw lev _ small low
      exact Babai.Alt.Tight.mono sep (stage_cap r0)
    have rise : (11449/10000:ℝ)*k ≤ (t:ℝ) := rounded (hn.start_low.trans hk)
    have kt : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp
      ((le_mul_of_one_le_left kp.le (by norm_num : (1:ℝ) ≤ 11449/10000)).trans rise)
    have more : r ≤ 17000*r := le_mul_of_one_le_left r0 (by norm_num)
    have cost := log_rate (by norm_num) (by norm_num) kp level_price rise
    push_cast at cost
    have vol := Real.log_le_log ep (volume_le (S:=S) (T:=S) (ball_mono more))
    have gain : log 17000 ≤ potential S 264 72 (17000*r,t) - potential S 264 72 (r,k) := by
      simp only [potential]
      linarith only [cost,vol]
    refine ⟨(17000*r,t), ⟨hr.trans more,hk.trans kt,level⟩, mul_le_mul_of_nonneg_right cap_big r0, ?_, ?_⟩
    · have one : 1 ≤ log 17000 :=
        log_three.trans (Real.log_le_log (by norm_num) (by norm_num))
      change potential S 264 72 (r,k) + 1 ≤ potential S 264 72 (17000*r,t)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 17000)).mp gain) r0
  · unfold Calm at low
    push Not at low
    obtain ⟨a,b,big,top,bp,price,rise⟩ := low
    have ap : 0 < a := by linarith only [big]
    have more : r ≤ a*r := le_mul_of_one_le_left r0 (by linarith only [big])
    have cost := log_rate ap bp ep price rise.le
    push_cast at cost
    have gain : log a ≤ potential S 264 72 (a*r,k) - potential S 264 72 (r,k) := by
      simp only [potential]
      change log a + 264*log (volume S r) ≤ 264*log (volume S (a*r)) at cost
      linarith only [cost]
    have bound : a ≤ cap := top
    refine ⟨(a*r,k), ⟨hr.trans more,hk,lev.radius more⟩,
      mul_le_mul_of_nonneg_right bound r0, ?_, ?_⟩
    · have one : 1 ≤ log a := log_three.trans (Real.log_le_log (by norm_num) big)
      change potential S 264 72 (r,k) + 1 ≤ potential S 264 72 (a*r,k)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp ap).mp gain) r0


private def credit : ℝ := log (cap*cap)

private lemma start_credit {x : ℝ × ℕ} (hk : 10000 ≤ x.2)
    (lev : SoftLevel S x.1 x.2) : credit ≤ potential S 264 72 x := by
  have many : (10:ℝ)^4 ≤ x.2 := by norm_num; exact_mod_cast hk
  have a := Real.log_le_log (by norm_num) many
  rw [log_pow] at a
  have l : 1 ≤ (x.2:ℝ) := (by norm_num : (1:ℝ) ≤ 10^4).trans many
  have p := log_nonneg (l.trans lev.size)
  unfold credit cap potential
  rw [← pow_add,log_pow]
  norm_num at a ⊢
  linarith only [a,p,log_nonneg (by norm_num : (1:ℝ) ≤ 10)]

private lemma total_price (hn : Room n) :
    exitFactor n * cap * exp (672/1000*log (n:ℝ)-credit) * R ≤
      (n:ℝ)^(738910/100000:ℝ)*R := by
  have pos := zero_lt_one.trans_le cap_one
  unfold credit
  rw [exp_sub,exp_log (mul_pos pos pos),mul_comm (672/1000:ℝ),
      ← Real.rpow_def_of_pos hn.pos]
  unfold exitFactor
  rw [show (738910:ℝ)/100000 = 67171/10000 + 672/1000
        by norm_num,
      Real.rpow_add hn.pos]
  apply le_of_eq
  field_simp

theorem start_at (midpoint : ∀ᶠ n : ℕ in atTop, Mid n) : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ R → Level S R (start n) →
    CanPromote S R → diam S ≤ (n:ℝ)^(738910/100000:ℝ)*R := by
  filter_upwards [eventually_room,midpoint, FastFixed.exit,
    eventually_log (2*credit)] with n hn mid fixer big
  intro S R gen hR law jump
  have price : 0 ≤ exitFactor n :=
    mul_nonneg (rpow_pos_of_pos hn.pos _).le (zero_le_one.trans cap_one)
  apply le_trans _ (total_price hn)
  apply Radius.account (X:=ℝ × ℕ) (r:=Prod.fst)
    (P:=fun z => potential S 264 72 z - credit)
    (good:=softState S R) cap_one price
    (fun _ hx => zero_le_one.trans (hR.trans hx.1)) _
    (R,start n) ⟨le_rfl,le_rfl,law.soft⟩
    (sub_nonneg.mpr (start_credit hn.start_low law.soft))
    (by linarith only [hn.plus,big])
  intro x hx hard
  obtain ⟨hi,y,hy,rate,up,pay⟩ := change_state hn hR law mid fixer jump gen x hx hard
  refine ⟨sub_le_sub_right hi _,y,hy,rate,by linarith only [up],?_⟩
  rwa [sub_sub_sub_cancel_right]


end Diameter250.Faster.Independent.FineAt
end
