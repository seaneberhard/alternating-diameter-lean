import Six.NestConvert
import Six.TraceOpenTests

/-! Exact trees for the ordinary tests, paper.tex lines 1695–1699,
2469–2474, 3211–3226. A finite binomial inequality supplies the
entropy calculation. Compare Six.NestTree.tree_large. -/
noncomputable section
open Real Finset Diameter250 Babai.Alt
open Six.NestTree (Tree)

namespace Six.OrbitExactTree

variable {k n : ℕ}

def blocks (k : ℕ) := Nat.log 2 k / 400 + 1
def depth (k : ℕ) := 520 * blocks k
def turns (k : ℕ) := 120 * blocks k
def required (n k : ℕ) := ⌈1000 * (2:ℝ)^turns k * log (n:ℝ)⌉₊
def price (n k : ℕ) := 4000 * (k:ℝ) * (2:ℝ)^depth k * log (n:ℝ)

set_option exponentiation.threshold 1024 in
private lemma binomial (q : ℕ) : 2^(400*q) ≤ (520*q).choose (120*q) := by
  have h : 2^400 ≤ Nat.choose 520 120 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,pow_add,Nat.add_choose_eq]
    exact (Nat.mul_le_mul ih h).trans
      (single_le_sum (f := fun p : ℕ × ℕ => (520*q).choose p.1 * (520:ℕ).choose p.2)
        (a := (120*q,120)) (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr rfl))

theorem tree (hk : 1 ≤ k) : Tree (depth k) (turns k) k := by
  refine NestTree.tree_iff.mpr ⟨hk,?_⟩
  exact ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le.trans
    (Nat.pow_le_pow_right (by decide) (show Nat.log 2 k + 1 ≤ 400 * blocks k by
      unfold blocks; omega))).trans ((binomial _).trans (NestTree.choose_le_capacity le_rfl))

lemma logs (hk : 1 ≤ k) :
    log ((2:ℝ)^depth k) ≤ 1.30*log (k:ℝ)+1000 ∧
    log ((2:ℝ)^turns k) ≤ 0.30*log (k:ℝ)+1000 := by
  have e : (2:ℝ)^Nat.log 2 k ≤ (k:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  have hit := log_le_log (by positivity) e
  rw [log_pow] at hit
  have cap : 400*(blocks k:ℝ) ≤ Nat.log 2 k + (400:ℝ) := by
    exact_mod_cast (show 400*blocks k ≤ Nat.log 2 k + 400 by unfold blocks; omega)
  have h := mul_le_mul_of_nonneg_right cap (log_pos (by norm_num : (1:ℝ)<2)).le
  rw [depth,turns,log_pow,log_pow]
  push_cast
  constructor <;> linarith only [h,hit,log_two_lt_d9]

lemma lower (hn : Tall n) (hk : start n ≤ k) :
    2*log (log (n:ℝ)) ≤ log (k:ℝ) := by
  have h := (start_sq n).trans (Nat.cast_le.mpr hk)
  have e := log_le_log (by have := hn.plus; positivity) h
  simpa only [log_pow,Nat.cast_ofNat] using e

lemma logarithms (hn : Tall n) (hk : start n ≤ k) :
    log ((4*required n k:ℕ):ℝ) ≤ 0.30*log (k:ℝ)+1.1*log (log (n:ℝ)) ∧
    log (price n k) ≤ 2.30*log (k:ℝ)+1.1*log (log (n:ℝ)) := by
  have l := hn.plus
  have hp : 1 ≤ k := by have := hn.start_low; omega
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨d,e⟩ := logs hp
  constructor
  · have cap : ((4*required n k:ℕ):ℝ) ≤ 4004*(2:ℝ)^turns k * log (n:ℝ) := by
      have one : 1 ≤ (2:ℝ)^turns k * log (n:ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [hn.L])
      have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1000 * (2:ℝ)^turns k * log (n:ℝ))
      unfold required
      push_cast
      linarith only [one,c]
    have h := log_le_log (by unfold required; positivity) cap
    rw [log_mul (by positivity) l.ne',log_mul (by norm_num) (by positivity)] at h
    linarith only [h,e,hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4004)]
  · rw [price,log_mul (by positivity) l.ne',log_mul (by positivity) (by positivity),
      log_mul (by norm_num) kp.ne']
    linarith only [d,hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4000)]

end Six.OrbitExactTree
