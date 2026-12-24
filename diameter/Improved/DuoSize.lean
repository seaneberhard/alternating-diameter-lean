import Improved.Amplify
import Improved.AllPairs

/-!
# A common budget for all the pins used by the pair argument
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def allowance (n : ℕ) := (10:ℝ)^20 * log (log (n:ℝ)) * log (n:ℝ) * root n

lemma root_pos (hn : Tall n) : 0 < (root n:ℝ) := by
  exact_mod_cast (show 0 < root n by have := root_big hn;omega)

lemma root_upper (hn : Tall n) : (root n:ℝ)^2 ≤ 4*log (n:ℝ) := by
  have w := pow_le_pow_left₀ (Nat.cast_nonneg _) (root_hi hn) 2
  rw [mul_pow,sq_sqrt hn.plus.le] at w
  linarith only [w]

lemma log_deep (hn : Tall n) :
    1000*log (log (log (n:ℝ))) ≤ log (log (n:ℝ)) := by
  have p : 0 ≤ log (log (n:ℝ)) := by linarith only [hn.deep]
  have u := Real.log_le_rpow_div p (show (0:ℝ) < 1/2 by norm_num)
  rw [← sqrt_eq_rpow] at u
  have v : 2000 ≤ √(log (log (n:ℝ))) :=
    Real.le_sqrt_of_sq_le (by linarith only [hn.deep])
  have w := mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg (log (log (n:ℝ))))
  rw [← sq,Real.sq_sqrt p] at w
  linarith only [u,w]

lemma allowance_lt (hn : Tall n) : allowance n < log (n:ℝ)^(151/100:ℝ) := by
  have lp := hn.plus
  have hp : 0 < log (log (n:ℝ)) := by linarith only [hn.deep]
  unfold allowance
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (root_hi hn) (by positivity))
  rw [← log_lt_log_iff (by positivity) (by positivity),log_rpow lp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) lp.ne',
    log_mul (by positivity) hp.ne',log_mul (by norm_num) (sqrt_pos_of_pos lp).ne',
    log_sqrt lp.le,log_pow]
  push_cast
  linarith only [hn.deep,log_deep hn,log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 10),log_two_lt_d9]

lemma wide_of_root (hn : Tall n) (big : (root n:ℝ) ≤ s) : Wide s := by
  have p := hn.plus
  have k : (15000:ℝ) ≤ root n := by exact_mod_cast root_big hn
  refine ⟨by linarith only [k,big],le_trans ?_ big⟩
  apply le_trans _ (show √(log (n:ℝ)) ≤ (root n:ℝ) from Nat.le_ceil _)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_sqrt p.le]
  push_cast
  linarith only [hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

def scaleK : ℝ := Real.exp 100000

lemma scaleK_large : 10000 ≤ scaleK := by
  unfold scaleK
  linarith only [Real.add_one_le_exp 100000]

lemma scaleK_one : 1 ≤ scaleK := by linarith only [scaleK_large]

lemma seed_cost (hn : Tall n) : (Kit.seed scaleK:ℝ) ≤ log (n:ℝ) := by
  have p := hn.plus
  have cp := zero_lt_one.trans_le scaleK_one
  have z : Kit.reserve scaleK * 2^8 ≤ log (n:ℝ)/2 := by
    unfold Kit.reserve Kit.largeCost
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_div p.ne' (by norm_num),log_mul (by positivity) (by norm_num),
      log_mul (by positivity) (by positivity),log_mul (by norm_num) cp.ne',
      log_pow,log_pow,log_mul (by norm_num) (by positivity),log_pow,scaleK,Real.log_exp]
    push_cast
    linarith only [hn.deep,log_two_lt_d9,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<400),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have u := Nat.ceil_lt_add_one (show 0 ≤ Kit.reserve scaleK * 2^8 by
    exact mul_nonneg (le_trans (by norm_num) (Kit.reserve_big scaleK_one)) (by norm_num))
  unfold Kit.seed
  linarith only [u,z,hn.long]

end Diameter250.Initial.Duo
