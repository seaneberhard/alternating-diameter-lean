import Reduction.Transpositions.Seed

/-!
# A bounded number of intervals for the logarithmic bootstrap
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Seed
open Boot

variable {n k d t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B} {g v : A n} {F T U O D : Finset (Fin n)}
  {Y Z : Finset (A n)} {p q : ℕ}

def ratio (n : ℕ) : ℕ := ⌈√(log (n:ℝ))⌉₊
def step (K : ℕ) := K/10^22
def length (n : ℕ) := 10^23 * ratio n
def bill (n K : ℕ) := (K:ℝ)*log (n:ℝ)/10^21
def target (n K : ℕ) := min (start n) ((ratio n)*K)
def advance (n K k : ℕ) := min (target n K) (k+step K)
def factor (n : ℕ) := log (n:ℝ)^31

namespace Calendar
variable (hn : Large n)
include hn

omit hn in
lemma sq : log (n:ℝ) ≤ (ratio n:ℝ)^2 :=
  (Real.sqrt_le_iff.mp (Nat.le_ceil (√(log (n:ℝ))))).2

lemma one : 1 ≤ ratio n := by
  exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn.plus)

lemma low : 10^10 ≤ √(log (n:ℝ)) :=
  Real.le_sqrt_of_sq_le (by linarith only [hn.log])

lemma high : (ratio n:ℝ) ≤ 2*√(log (n:ℝ)) := by
  unfold ratio
  linarith only [Nat.ceil_lt_add_one (Real.sqrt_nonneg (log (n:ℝ))),low hn]

lemma tiny : 10^8 * (ratio n:ℝ) ≤ log (n:ℝ) := by
  have a := mul_le_mul_of_nonneg_right (low hn) (sqrt_nonneg (log (n:ℝ)))
  rw [←pow_two,Real.sq_sqrt hn.plus.le] at a
  linarith only [a,high hn,hn.plus]

lemma enough : start n ≤ ratio n ^ 10 := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow, show 10 = 2*5 by decide, pow_mul]
  exact hn.start_le.trans (pow_le_pow_left₀ hn.plus.le (sq (n:=n)) _)

lemma factor_one : 1 ≤ factor n :=
  one_le_pow₀ (by linarith only [hn.L])

lemma factor_bill :
    factor n ^ length n ≤ (n:ℝ)^((10:ℕ)^26) := by
  have h := hn.plus
  have p := hn.pos
  rw [← Real.log_le_log_iff (by unfold factor;positivity) (by positivity), log_pow,
    log_pow, factor,log_pow,length,Nat.cast_mul]
  push_cast
  have x := log_le_rpow_div h.le (show (0:ℝ) < 1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at x
  have q := mul_le_mul (high hn)
    (show log (log (n:ℝ)) ≤ 2*√(log (n:ℝ)) by linarith only [x])
    (zero_le_one.trans hn.ll) (by positivity)
  rw [mul_mul_mul_comm,←pow_two (√(log (n:ℝ))),Real.sq_sqrt h.le] at q
  linarith only [q,h]

omit hn in
lemma fee (s : Stage n k) : Cheap.cost n k ≤ factor n := by
  have a : 100 * log (n:ℝ)/k ≤ log (log (n:ℝ)) := by
    apply le_trans _ s.toLarge.ll
    rw [div_le_iff₀ s.kp]
    linarith only [s.lower,s.toLarge.plus]
  unfold Cheap.cost Cheap.boost factor
  rw [show 31 = 30+1 by decide,pow_succ (log (n:ℝ)) 30]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr a).trans_eq
    (Real.exp_log s.toLarge.plus)) (pow_nonneg s.toLarge.plus.le _)

omit hn in
lemma step_low (s : Stage n K) : 50*log (n:ℝ) ≤ (step K:ℝ) := by
  have a : (K:ℝ) ≤ 10^22*step K+10^22 := by
    exact_mod_cast (show K ≤ 10^22*step K+10^22 by unfold step;omega)
  linarith only [s.lower,s.toLarge.L,a]

omit hn in
lemma room (s : Stage n K) {k : ℕ} (ct : k ≤ target n K) :
    10^4*(bill n K+k) ≤ ((K/2:ℕ):ℝ)*log (n:ℝ) := by
  have a := s.toLarge
  have b : (k:ℝ) ≤ ratio n * (K:ℝ) := by
    exact_mod_cast (ct.trans (min_le_right _ _))
  have j : (K:ℝ) ≤ 3*((K/2:ℕ):ℝ) := by
    exact_mod_cast (show K ≤ 3*(K/2) by have := s.kmin;omega)
  unfold bill
  linarith only [mul_le_mul_of_nonneg_right (tiny a) s.kp.le,b,
    mul_le_mul_of_nonneg_right j a.plus.le,mul_pos s.kp a.plus]

lemma range (s : Stage n K) :
    K ≤ target n K ∧ target n K ≤ start n ∧ target n K ≤ length n * step K := by
  have l : 10^26 ≤ K := by exact_mod_cast s.km
  refine ⟨le_min s.top (Nat.le_mul_of_pos_left _ (one hn)), min_le_left _ _,?_⟩
  rw [length,Nat.mul_comm (10^23),Nat.mul_assoc]
  exact (min_le_right _ _).trans (Nat.mul_le_mul_left _ (by unfold step;omega))

end Calendar

end Babai.Alt.Seed
