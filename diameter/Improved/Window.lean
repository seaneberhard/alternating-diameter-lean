import Improved.Standard
import Improved.FixedCost
import Improved.Buffered
import Sharp

/-!
# Two exits, the shorter window and the intermediate potential

Two different constants control the minimum volume and the radius
increase. Both use the projection argument for the suffix.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Sharp
namespace Diameter250
variable {n K : ℕ} {S : Finset (A n)} {q r R : ℝ}

def beta : ℝ := Split.reachExponent
def aVol : ℝ := 5799/10^9
def aFix : ℝ := 9/10000

structure Exits (n : ℕ) (q : ℝ) : Prop where
  high : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^beta ≤ volume S r → diam S ≤ (n:ℝ)^q*r
  sep : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^q*r < diam S → Tight S (36*r)

lemma exits (hn : Room n) {p p' : ℝ} (h : EndCost n aVol p) (h' : EndCost n aFix p')
    (cheap : EndCost n (9/10000) 8) (low : 125/10 ≤ q) (vol : p + 1/100 ≤ q) (fix : p' + 101/100 ≤ q-34/10) : Exits n q := by
  constructor
  · intro S r gen hr lev high
    exact Local.save_power hn (by norm_num [aVol]) (by norm_num [aVol,beta,Split.reachExponent])
      (by norm_num [beta,Split.reachExponent]) h cheap (by linarith) vol gen hr lev high
  intro S r gen hr lev hard
  by_contra bad
  apply hard.not_ge
  have v : 1 ≤ 36*r := by linarith
  have u : r ≤ 36*r := by linarith
  have small : 36 ≤ (n:ℝ)^(1/10:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have paid : 36*r ≤ (n:ℝ)^(1/10:ℝ)*r :=
    mul_le_mul_of_nonneg_right small (zero_le_one.trans hr)
  rcases Local.quick_volume hn gen v (lev.radius u) bad with fast | high
  · apply fast.trans
    apply (mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ (n:ℝ)^11)).trans
    rw [←mul_assoc,←Real.rpow_natCast (n:ℝ) 11,←Real.rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by push_cast; linarith)) (zero_le_one.trans hr)
  have t := le_mul_of_one_le_left (zero_le_one.trans v) (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 33/10))
  apply (Local.afford_exit hn (by norm_num [aFix]) (by norm_num [aFix]) le_rfl h'
    (by linarith) fix gen (v.trans t) (lev.radius (u.trans t)) high).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid
    (by positivity : 0 ≤ (n:ℝ)^(33/10:ℝ))) (by positivity : 0 ≤ (n:ℝ)^(q-34/10))).trans
  rw [←mul_assoc ((n:ℝ)^(33/10:ℝ)),←mul_assoc,←Real.rpow_add hn.pos,←Real.rpow_add hn.pos,
    show q-34/10+(33/10+1/10) = q by ring]

lemma log_aVol : log (1/aVol) ≤ 12059/1000 := by
  rw [show 1/aVol = (6000/5799:ℝ)*10^6/(2*3) by norm_num [aVol],
    log_div (by norm_num) (by norm_num),log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
  rw [log_mul (by norm_num : (6000/5799:ℝ) ≠ 0) (by norm_num : (10:ℝ)^6 ≠ 0),log_pow,
    show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6000/5799),log_two_lt_d9,
    log_five_lt_d9,log_three_gt_d9]

lemma log_aFix : log (1/aFix) ≤ 7021/1000 := by
  rw [show 1/aFix = (10/9:ℝ)*10^3 by norm_num [aFix]]
  exact (log_decimal 3 (by norm_num : (0:ℝ)<10/9)).trans (by norm_num)

/-- Isolate precisely where the choice of powers costs an exponent 2.001. -/
def Powers (n K : ℕ) : Prop :=
  ∀ {S : Finset (A n)} {R : ℝ}, 0 ≤ R → Level S R (start n) → Tight S ((n:ℝ)*R) →
    ∃ w m, Screen S ((n:ℝ)^(2001/1000:ℝ)*R) K w m

end Diameter250
