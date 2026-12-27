import OrderPromotion
import LowAccount
import FineReach
import ReachOpen
import UniversalStart

/-! Radius accounting when the only input before the first tuple law
is a word of order greater than the cube of the degree. -/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN Diameter250.XIII
namespace Diameter250.Faster.Independent.OrderAccount
open LowAccount

private def cap : ℝ := 10^120

private lemma cap_big : 142000 ≤ cap := by norm_num [cap]

private lemma cap_one : 1 ≤ cap := (by norm_num : (1:ℝ) ≤ 142000).trans cap_big

variable {n : ℕ} {R : ℝ} {S : Finset (A n)}

private def firstRadius (n : ℕ) (R : ℝ) : ℝ := (n:ℝ)^(2001/1000:ℝ)*R

private def exitFactor (n : ℕ) : ℝ := (n:ℝ)^(6733/1000:ℝ)*cap

private lemma first_one (hn : Room n) (hr : 1 ≤ R) : 1 ≤ firstRadius n R :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num)) hr

private lemma level_price : (142000:ℝ) ≤ (11449/10000:ℝ)^88 := by norm_num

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

/-- The potential is the logarithm of E(r)^264 k^88. Only the state before
the step needs to satisfy the upper bound on the potential. -/
private lemma change_state (hn : Room n) (hR : 1 ≤ R) (mid : LowAccount.Mid n) (fixer : LowAccount.Fixed n)
    (jump : OrderPromotion.Promotes n R) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (initial : OrderPromotion.Witness S R)
    (x : ℝ × ℕ) (hx : state S (firstRadius n R) x) (hard : exitFactor n*x.1 < diam S) :
    potential S 264 88 x ≤ (70048/100000:ℝ)*log (n:ℝ) ∧
    ∃ y, state S (firstRadius n R) y ∧ y.1 ≤ cap*x.1 ∧
      potential S 264 88 x + 1 ≤ potential S 264 88 y ∧
      y.1 ≤ exp (potential S 264 88 y - potential S 264 88 x)*x.1 := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,lev⟩ := hx
  change firstRadius n R ≤ r at hr
  change start n ≤ k at hk
  change Level S r k at lev
  change exitFactor n*r < diam S at hard
  have high := (first_one hn hR).trans hr
  have r0 := zero_le_one.trans high
  have baseLaw := lev.restrict hk
  have small : volume S r < (n:ℝ)^(199/100000:ℝ) := by
    apply lt_of_not_ge
    intro h
    have e := mid gen high baseLaw h
    have price : (n:ℝ)^(6729/1000:ℝ) ≤ exitFactor n :=
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (6729/1000:ℝ) ≤ 6733/1000)).trans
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
    have level : Level S (142000*r) t := by
      apply jump gen initial hr hk lev _ small low
      exact Babai.Alt.Tight.mono sep (stage_cap r0)
    have rise : (11449/10000:ℝ)*k ≤ (t:ℝ) := rounded (hn.start_low.trans hk)
    have kt : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp
      ((le_mul_of_one_le_left kp.le (by norm_num : (1:ℝ) ≤ 11449/10000)).trans rise)
    have more : r ≤ 142000*r := le_mul_of_one_le_left r0 (by norm_num)
    have cost := log_rate (by norm_num) (by norm_num) kp level_price rise
    push_cast at cost
    have vol := Real.log_le_log ep (volume_le (S:=S) (T:=S) (ball_mono more))
    have gain : log 142000 ≤ potential S 264 88 (142000*r,t) - potential S 264 88 (r,k) := by
      simp only [potential]
      linarith only [cost,vol]
    refine ⟨(142000*r,t), ⟨hr.trans more,hk.trans kt,level⟩, mul_le_mul_of_nonneg_right cap_big r0, ?_, ?_⟩
    · have one : 1 ≤ log 142000 :=
        log_three.trans (Real.log_le_log (by norm_num) (by norm_num))
      change potential S 264 88 (r,k) + 1 ≤ potential S 264 88 (142000*r,t)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 142000)).mp gain) r0
  · unfold Calm at low
    push Not at low
    obtain ⟨a,b,big,top,bp,price,rise⟩ := low
    have ap : 0 < a := by linarith only [big]
    have more : r ≤ a*r := le_mul_of_one_le_left r0 (by linarith only [big])
    have cost := log_rate ap bp ep price rise.le
    push_cast at cost
    have gain : log a ≤ potential S 264 88 (a*r,k) - potential S 264 88 (r,k) := by
      simp only [potential]
      change log a + 264*log (volume S r) ≤ 264*log (volume S (a*r)) at cost
      linarith only [cost]
    have bound : a ≤ cap := top
    refine ⟨(a*r,k), ⟨hr.trans more,hk,lev.radius more⟩,
      mul_le_mul_of_nonneg_right bound r0, ?_, ?_⟩
    · have one : 1 ≤ log a := log_three.trans (Real.log_le_log (by norm_num) big)
      change potential S 264 88 (r,k) + 1 ≤ potential S 264 88 (a*r,k)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp ap).mp gain) r0


private def credit : ℝ := log (cap*cap)

private lemma start_credit {x : ℝ × ℕ} (hk : 10000 ≤ x.2)
    (lev : Level S x.1 x.2) : credit ≤ potential S 264 88 x := by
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
    exitFactor n * cap * exp (70048/100000*log (n:ℝ)-credit) * firstRadius n R ≤
      (n:ℝ)^(943448/100000:ℝ)*R := by
  have pos := zero_lt_one.trans_le cap_one
  unfold credit
  rw [exp_sub,exp_log (mul_pos pos pos),mul_comm (70048/100000:ℝ),
      ← Real.rpow_def_of_pos hn.pos]
  unfold firstRadius exitFactor
  rw [show (943448:ℝ)/100000 = 6733/1000 + 70048/100000 + 2001/1000
        by norm_num,
      Real.rpow_add hn.pos,Real.rpow_add hn.pos]
  apply le_of_eq
  field_simp

theorem witness_bound : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ R → OrderPromotion.Witness S R →
    diam S ≤ (n:ℝ)^(943448/100000:ℝ)*R := by
  filter_upwards [eventually_room, UniversalStart.main, LowMid.mid_exit, LowFixed.fixed_exit,
    OrderPromotion.promote, eventually_log (2*credit)] with n hn init mid fixer promote big
  intro S R gen hR initial
  rcases le_or_gt (diam S) ((n:ℝ)^5) with done|hardCase
  · rw [← rpow_natCast] at done
    exact done.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hR))
  have jump : OrderPromotion.Promotes n R := promote (zero_le_one.trans hR)
  have first : (n:ℝ)^(185/100:ℝ) ≤ firstRadius n R :=
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (185:ℝ)/100 ≤ 2001/1000)).trans
      (le_mul_of_one_le_right (by positivity) hR)
  have law := (init gen hardCase).radius first
  have price : 0 ≤ exitFactor n :=
    mul_nonneg (rpow_pos_of_pos hn.pos _).le (zero_le_one.trans cap_one)
  apply le_trans _ (total_price hn)
  apply Radius.account (X:=ℝ × ℕ) (r:=Prod.fst)
    (P:=fun z => potential S 264 88 z - credit)
    (good:=state S (firstRadius n R)) cap_one price
    (fun _ hx => zero_le_one.trans ((first_one hn hR).trans hx.1)) _
    (firstRadius n R,start n) ⟨le_rfl,le_rfl,law⟩
    (sub_nonneg.mpr (start_credit hn.start_low law))
    (by linarith only [hn.plus,big])
  intro x hx hard
  obtain ⟨hi,y,hy,rate,up,pay⟩ := change_state hn hR mid fixer jump gen initial x hx hard
  refine ⟨sub_le_sub_right hi _,y,hy,rate,by linarith only [up],?_⟩
  rwa [sub_sub_sub_cancel_right]


theorem general : RealBound (1122913/100000) := by
  apply uniform_real (by norm_num)
  have earlier := ReachOpen.opening_for (e:=17695/100000) (v:=179465/100000)
    (by norm_num) (by norm_num) FineReach.short_ramp
  filter_upwards [eventually_room,earlier,witness_bound] with n hn initial bound
  intro S gen
  rcases le_or_gt (diam S) ((n:ℝ)^(108/10:ℝ)) with done|hard
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have wit := OrderPromotion.from_reach hn (initial gen hard)
  have h := bound gen (one_le_rpow hn.one.le (by norm_num)) wit
  rwa [← rpow_add hn.pos,show (943448:ℝ)/100000+179465/100000 = 1122913/100000 by norm_num] at h

end Diameter250.Faster.Independent.OrderAccount
end
