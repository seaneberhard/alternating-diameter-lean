import Improved.Seed
import Quantitative.Account

/-!
# The exponent-thirteen calculation

The four assumptions below are the two ways to finish, the initial law or
early exit, and the promotion of a law when volume grows slowly. The running
radius is paid for by the product of two integer powers.
-/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN
namespace Diameter250.XIII

/-- Definitionally equal to Babai.Alt.Tight in Quantitative.Surface. -/
def Separated804 {n : ℕ} (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card : ℝ) < (n:ℝ)^(804/1000:ℝ)

def Opening (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    diam S ≤ (n:ℝ)^(127/10:ℝ) ∨ Level S ((n:ℝ)^(233/100:ℝ)) (start n)

def MidExit (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → (n:ℝ)^(1/1000:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(750/100:ℝ)*r

def FixedExit (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → ¬Separated804 S r →
      diam S ≤ (n:ℝ)^(752/100:ℝ)*r

def Promotion (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    Level S ((n:ℝ)^(233/100:ℝ)) (start n) →
    ∀ {r : ℝ} {k : ℕ}, (n:ℝ)^(2001/1000:ℝ)*(n:ℝ)^(233/100:ℝ) ≤ r →
      start n ≤ k → Level S r k → Separated804 S (100*r) →
      volume S r < (n:ℝ)^(1/1000:ℝ) →
      volume S (40*r) - volume S r ≤ (48/10000:ℝ)*volume S r →
      Level S (300000*r) ⌊(105/100:ℝ)*k⌋₊

variable {n : ℕ} {S : Finset (A n)}

private def firstRadius (n : ℕ) : ℝ :=
  (n:ℝ)^(2001/1000:ℝ)*(n:ℝ)^(233/100:ℝ)

private def exitFactor (n : ℕ) : ℝ :=
  (n:ℝ)^(752/100:ℝ)*100

private lemma first_le (hn : Room n) : (n:ℝ)^(233/100:ℝ) ≤ firstRadius n :=
  le_mul_of_one_le_left (rpow_pos_of_pos hn.pos _).le (one_le_rpow hn.one.le (by norm_num))

private lemma first_one (hn : Room n) : 1 ≤ firstRadius n :=
  (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 233/100)).trans (first_le hn)

set_option exponentiation.threshold 300 in
private lemma volume_price : (40:ℝ) ≤ (10048/10000:ℝ)^771 := by
  rw [show (771:ℕ) = 257*3 by decide, pow_mul]
  apply (show (40:ℝ) ≤ (342/100:ℝ)^3 by norm_num).trans
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma level_price : (300000:ℝ) ≤ (10499/10000:ℝ)^259 := by
  rw [show (259:ℕ) = 37*7 by decide, pow_mul]
  apply (show (300000:ℝ) ≤ (606/100:ℝ)^7 by norm_num).trans
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma log_rate {a b x y : ℝ} {m : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (price : a ≤ b^m) (rise : b*x ≤ y) :
    log a + (m:ℝ)*log x ≤ (m:ℝ)*log y := by
  have cost := Real.log_le_log ha price
  have gain := Real.log_le_log (mul_pos hb hx) rise
  rw [Real.log_pow] at cost
  rw [Real.log_mul hb.ne' hx.ne'] at gain
  linarith only [cost, mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)]

private lemma rounded {k : ℕ} (h : 10000 ≤ k) :
    (10499/10000:ℝ)*k ≤ (⌊(105/100:ℝ)*k⌋₊ : ℝ) := by
  have big : (10000:ℝ) ≤ k := by exact_mod_cast h
  linarith only [big, Nat.lt_floor_add_one ((105/100:ℝ)*k)]

/-- The potential is the logarithm of E(r)^771 k^259. Only the state before
the step needs to satisfy the upper bound on the potential. -/
private lemma change_state (hn : Room n) (mid : MidExit n) (fixer : FixedExit n)
    (jump : Promotion n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (initial : Level S ((n:ℝ)^(233/100:ℝ)) (start n))
    (x : ℝ × ℕ) (hx : state S (firstRadius n) x) (hard : exitFactor n*x.1 < diam S) :
    potential S 771 259 x ≤ (1030/1000:ℝ)*log (n:ℝ) ∧
    ∃ y, state S (firstRadius n) y ∧ y.1 ≤ 300000*x.1 ∧
      potential S 771 259 x + 1 ≤ potential S 771 259 y ∧
      y.1 ≤ exp (potential S 771 259 y - potential S 771 259 x)*x.1 := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,lev⟩ := hx
  change firstRadius n ≤ r at hr
  change start n ≤ k at hk
  change Level S r k at lev
  change exitFactor n*r < diam S at hard
  have high := (first_one hn).trans hr
  have r0 := zero_le_one.trans high
  have baseLaw := lev.restrict hk
  have small : volume S r < (n:ℝ)^(1/1000:ℝ) := by
    apply lt_of_not_ge
    intro h
    have e := mid gen high baseLaw h
    have price : (n:ℝ)^(750/100:ℝ) ≤ exitFactor n :=
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (750/100:ℝ) ≤ 752/100)).trans
        (le_mul_of_one_le_right (rpow_pos_of_pos hn.pos _).le (by norm_num))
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
  by_cases low : volume S (40*r) - volume S r ≤ (48/10000:ℝ)*volume S r
  · have dr : r ≤ 100*r := le_mul_of_one_le_left r0 (by norm_num)
    have sep : Separated804 S (100*r) := by
      by_contra bad
      have e := fixer gen (high.trans dr) (baseLaw.radius dr) bad
      exact hard.not_ge (e.trans_eq (by unfold exitFactor; ring))
    let t := ⌊(105/100:ℝ)*k⌋₊
    have level : Level S (300000*r) t := jump gen initial hr hk lev sep small low
    have rise : (10499/10000:ℝ)*k ≤ (t:ℝ) := rounded (hn.start_low.trans hk)
    have kt : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp
      ((le_mul_of_one_le_left kp.le (by norm_num : (1:ℝ) ≤ 10499/10000)).trans rise)
    have more : r ≤ 300000*r := le_mul_of_one_le_left r0 (by norm_num)
    have cost := log_rate (by norm_num) (by norm_num) kp level_price rise
    push_cast at cost
    have vol := Real.log_le_log ep (volume_le (S:=S) (T:=S) (ball_mono more))
    have gain : log 300000 ≤ potential S 771 259 (300000*r,t) - potential S 771 259 (r,k) := by
      simp only [potential]
      linarith only [cost,vol]
    refine ⟨(300000*r,t), ⟨hr.trans more,hk.trans kt,level⟩, le_rfl, ?_, ?_⟩
    · have one : 1 ≤ log 300000 :=
        log_three.trans (Real.log_le_log (by norm_num) (by norm_num))
      change potential S 771 259 (r,k) + 1 ≤ potential S 771 259 (300000*r,t)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 300000)).mp gain) r0
  · have more : r ≤ 40*r := le_mul_of_one_le_left r0 (by norm_num)
    have rise : (10048/10000:ℝ)*volume S r ≤ volume S (40*r) := by
      linarith only [lt_of_not_ge low]
    have cost := log_rate (by norm_num) (by norm_num) ep volume_price rise
    push_cast at cost
    have gain : log 40 ≤ potential S 771 259 (40*r,k) - potential S 771 259 (r,k) := by
      simp only [potential]
      linarith only [cost]
    refine ⟨(40*r,k), ⟨hr.trans more,hk,lev.radius more⟩,
      mul_le_mul_of_nonneg_right (by norm_num : (40:ℝ) ≤ 300000) r0, ?_, ?_⟩
    · have one : 1 ≤ log 40 :=
        log_three.trans (Real.log_le_log (by norm_num) (by norm_num))
      change potential S 771 259 (r,k) + 1 ≤ potential S 771 259 (40*r,k)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 40)).mp gain) r0

private lemma total_price (hn : Room n) :
    exitFactor n * 300000 * exp ((1030/1000:ℝ)*log (n:ℝ)) * firstRadius n ≤
      (n:ℝ)^((13:ℕ):ℝ) := by
  have c : (30000000:ℝ) ≤ log (n:ℝ)^10 :=
    (show (30000000:ℝ) ≤ (10000:ℝ)^10 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hn.L 10)
  let a : ℝ := 752/100 + 1030/1000 + 2001/1000 + 233/100
  have h : a + 1/10^12 ≤ ((13:ℕ):ℝ) := by norm_num [a]
  apply le_trans _ (hn.power h)
  apply le_trans _ (mul_le_mul_of_nonneg_right c (rpow_pos_of_pos hn.pos a).le)
  rw [mul_comm (1030/1000:ℝ), ← Real.rpow_def_of_pos hn.pos]
  unfold firstRadius exitFactor a
  rw [Real.rpow_add hn.pos, Real.rpow_add hn.pos, Real.rpow_add hn.pos]
  exact le_of_eq (by ring)

/-- The four inputs imply the bound in all degrees, with one absolute constant
for all generating sets. -/
theorem bound_thirteen
    (opening : ∀ᶠ n : ℕ in atTop, Opening n)
    (middle : ∀ᶠ n : ℕ in atTop, MidExit n)
    (fixedExit : ∀ᶠ n : ℕ in atTop, FixedExit n)
    (promote : ∀ᶠ n : ℕ in atTop, Promotion n) : Bound 13 := by
  apply uniform_bound
  filter_upwards [eventually_room, opening, middle, fixedExit, promote] with
    n hn init mid fixer jump
  intro S gen
  rcases init gen with done | initial
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have law := initial.radius (first_le hn)
  have one : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr
    ((by decide : 1 ≤ 10000).trans hn.start_low)
  have startCost : 0 ≤ potential S 771 259 (firstRadius n,start n) :=
    add_nonneg (mul_nonneg (by norm_num) (log_nonneg (one.trans law.size)))
      (mul_nonneg (by norm_num) (log_nonneg one))
  have price : 0 ≤ exitFactor n := by unfold exitFactor; positivity
  apply le_trans _ (total_price hn)
  exact Radius.account (X:=ℝ × ℕ) (r:=Prod.fst) (P:=potential S 771 259)
    (good:=state S (firstRadius n)) (by norm_num : (1:ℝ) ≤ 300000) price
    (fun _ hx => zero_le_one.trans ((first_one hn).trans hx.1))
    (change_state hn mid fixer jump gen initial)
    (firstRadius n,start n) ⟨le_rfl,le_rfl,law⟩ startCost
    (mul_nonneg (by norm_num) hn.plus.le)

end Diameter250.XIII
