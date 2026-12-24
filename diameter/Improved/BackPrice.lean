import Improved.BackHit

/-!
# Probability of a simultaneous return

An intersection of the two endpoint lists on 32 specified positions is
rare. We can therefore afford a much cruder matching bound there.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
open Classical
variable {n k q j m t : ℕ} {u : A n} {T D U : Finset (Fin n)}
  {B : Finset (A n)} {μ : Babai.Law B}

lemma guard (hn : Room n) : (10:ℝ)^20 ≤ (n:ℝ)^(1/10:ℝ) := by
  have p := hn.pos
  rw [←log_le_log_iff (by positivity) (by positivity),log_rpow p]
  rw [log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),hn.long]

lemma count_small (hn : Room n) {x a c : ℝ} (gap : 200*j ≤ n)
    (hc : 0 ≤ c) (hc' : 4*c*2^(2*j) ≤ 10^20) (hp : 0 ≤ a)
    (ha : a ≤ (n:ℝ)^x) (r : 1/10 + 3/2 + x ≤ ((2*j:ℕ):ℝ)) :
    c*(a*((1+(n:ℝ)⁻¹)*(n.descFactorial (2*j):ℝ)⁻¹)) ≤ 1/(2*(n:ℝ)^(3/2:ℝ)) := by
  have p := hn.pos
  have denom : (n:ℝ)^(2*j) ≤ 2^(2*j)*(n.descFactorial (2*j):ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (falling gap) (by positivity))
    rw [←pow_mul,←mul_pow]
    apply pow_le_pow_left₀ p.le
    linarith only [p]
  have pos : 0 < (n.descFactorial (2*j):ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  rw [←mul_assoc a,←mul_assoc c,←div_eq_mul_inv,
    div_le_div_iff₀ pos (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(2*j) by positivity)
  apply le_trans _ denom
  have h := inv_le_one_of_one_le₀ hn.one.le
  calc
    _ ≤ (4*c*2^(2*j))*((n:ℝ)^(3/2:ℝ))*a := by
      linarith only [mul_le_mul_of_nonneg_left h
        (show 0 ≤ (2:ℝ)^(2*j)*c*a*(n:ℝ)^(3/2:ℝ) by positivity)]
    _ ≤ (n:ℝ)^(1/10:ℝ)*((n:ℝ)^(3/2:ℝ))*(n:ℝ)^x := by
      have b := hc'.trans (guard hn)
      gcongr
    _ ≤ _ := by
      rw [←rpow_add p,←rpow_add p,←rpow_natCast (n:ℝ) (2*j)]
      exact rpow_le_rpow_of_exponent_le hn.one.le r

lemma Draw.return_small (h : Draw μ m t q)
    (hm : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ))
    (hu : (fixed u).card = m) (hs : U.card = 32) (hd : D.card = t) :
    μ.prob (Draw.returnsTo u U D) ≤ ((n:ℝ)^(3/2:ℝ))⁻¹ := by
  have room := h.trial.room
  have p := room.pos
  have s := room.size
  have a : (m:ℝ)^20 ≤ (n:ℝ)^(179/10:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 20).trans
    rw [← rpow_mul_natCast p.le]
    norm_num
  have b : (t:ℝ)^4 * (n:ℝ)^4 ≤ (n:ℝ)^(151/25:ℝ) := by
    have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr h.trial.range.pos
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_pow,log_pow]
    push_cast
    linarith only [h.trial.range.small]
  have x := count_small (j:=10) (c:=((32:ℕ).choose 20:ℝ)) room (by omega)
    (by positivity) (by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      norm_num [Nat.factorial]) (by positivity) a (by norm_num)
  have y := count_small (j:=4) (c:=((32:ℕ).choose 4:ℝ)) room (by omega)
    (by positivity) (by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      norm_num [Nat.factorial]) (by positivity) b (by norm_num)
  apply (h.return_count hu hs hd).trans
  rw [← mul_assoc ((t:ℝ)^4)]
  exact (add_le_add x y).trans_eq (by field_simp;ring)

end Diameter250.Code
