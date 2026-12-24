import Improved.AllPairs

/-!
# The accumulated error in a logarithmic number of pair tests
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma mask_sqrt (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) :
    (m:ℝ)^2 ≤ n := by
  have h := hn.plus
  have le : (m:ℝ)^2 ≤ log (n:ℝ)^10 := by
    have w : 16 ≤ log (n:ℝ)^8 := le_trans (by linarith only [hn.long] :
      16 ≤ log (n:ℝ)) (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2,
      mul_le_mul_of_nonneg_right w (sq_nonneg (log (n:ℝ)))]
  apply (le.trans hn.spare).trans
  exact Real.rpow_le_self_of_one_le hn.one.le (by norm_num)

lemma minus_pow (ha' : a ≤ 1) (m : ℕ) :
    1-m*a ≤ (1-a)^m := by
  simpa only [mul_neg,← sub_eq_add_neg] using
    one_add_mul_le_pow (show -2 ≤ -a by linarith only [ha']) m

lemma plus_pow (ha : 0 ≤ a) (ha' : a ≤ 1) (small : (m:ℝ)*a ≤ 1/2) :
    (1+a)^m ≤ 1+2*m*a := by
  have b : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have c := pow_le_one₀ (n:=m)
    (mul_nonneg b (show 0 ≤ 1+a by positivity)) (by nlinarith only [sq_nonneg a])
  rw [mul_pow] at c
  have p : 0 < 1-m*a := by linarith only [small]
  have t := (mul_le_mul_of_nonneg_right (minus_pow ha' m) (by positivity)).trans c
  apply le_of_mul_le_mul_left _ p
  linarith only [t,mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ (m:ℝ)*a)]

lemma pair_power (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) :
    (1+4/(n:ℝ))^m ≤ 1+8*m/n ∧ 1+8*(m:ℝ)/n ≤ 2 := by
  have np := hn.pos
  have a : (m:ℝ)*8 ≤ n := by
    by_cases z : (m:ℝ) ≤ 8
    · linarith only [z,hn.huge]
    linarith only [mask_sqrt hn hm,mul_le_mul_of_nonneg_right (not_le.mp z).le
      (Nat.cast_nonneg m)]
  have u : 4/(n:ℝ) ≤ 1 := (div_le_one np).mpr (by linarith only [hn.huge])
  have v : m*(4/(n:ℝ)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ np];linarith only [a]
  exact ⟨(plus_pow (by positivity) u v).trans_eq (by ring),
    by linarith only [(div_le_one np).mpr (show 8*(m:ℝ) ≤ n by linarith only [a])]⟩

lemma single_power (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) :
    1-(m:ℝ)/n ≤ (1-1/(n:ℝ))^m ∧ (1+1/(n:ℝ))^m ≤ 2 := by
  have np := hn.pos
  have u := minus_pow ((div_le_one np).mpr hn.one.le) m
  have a := pair_power hn hm
  rw [← mul_div_assoc,mul_one] at u
  exact ⟨u,(pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) np.le)) m).trans
      (a.1.trans a.2)⟩

end Diameter250.Initial.Duo
