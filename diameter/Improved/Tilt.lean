import Improved.Stat

/-!
# Obtaining more hits than the mean

Weight a sample with z hits by the number of ordered lists of j marked hits.
Three consecutive factorial moments show that this moves the centre from
R to R+j. We cap the weight on a narrow window before removing the bias.
-/
noncomputable section
open Finset Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Tilt
variable {n k i j m t : ℕ} {T D : Finset (Fin n)}
  {G : Type*} {B : Finset G} {μ : Babai.Law B} {X : G → ℕ}
  {ε R L : ℝ}

lemma more (z j : ℕ) :
    slots z (j+1) = ((z:ℝ)-j)*slots z j := by
  unfold slots
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt j z with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.descFactorial_of_lt h,Nat.cast_zero,mul_zero,mul_zero]

lemma identity (z j : ℕ) (R : ℝ) :
    slots z j * ((z:ℝ)-j-R)^2 =
      slots z (j+2) + (1-2*R)*slots z (j+1) + R^2*slots z j := by
  rw [more z (j+1),more]
  push_cast
  ring

lemma variance (hR : 10^9 ≤ R) (p : precise μ X j R) (p1 : precise μ X (j+1) R)
    (p2 : precise μ X (j+2) R) :
    μ.mean (fun g => slots (X g) j * ((X g:ℝ)-j-R)^2) ≤
      (R/1000)^2 * (R^j/10) := by
  have rp : 0 < R := by linarith only [hR]
  simp_rw [identity]
  rw [μ.mean_add,μ.mean_add,μ.scale,μ.scale]
  change statistic μ X (j+2) + (1-2*R)*statistic μ X (j+1) +
    R^2*statistic μ X j ≤ _
  have a := p2.2
  have b := mul_le_mul_of_nonpos_left p1.1 (by linarith only [hR] : 1-2*R ≤ 0)
  have d := mul_le_mul_of_nonneg_left p.2 (sq_nonneg R)
  rw [pow_add] at a
  rw [pow_succ R j] at b
  linarith only [a,b,d,mul_le_mul_of_nonneg_right hR (show 0 ≤ R^j*R by positivity),
    show 0 ≤ R^j*R by positivity]

lemma weight_bound (rp : 0 < R) (z j : ℕ) :
    slots z j ≤ R^j * exp (((j:ℝ)*(z-R)-(j:ℝ)*((j:ℝ)-1)/2)/R) := by
  induction j with
  | zero => simp [slots]
  | succ j ih =>
    let d := ((z:ℝ)-j-R)/R
    have t : (z:ℝ)-j ≤ R * exp d := by
      calc
        _ = R * (d+1) := by unfold d;field_simp;ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp d) rp.le
    rw [more]
    refine le_trans (mul_le_mul_of_nonneg_right t (show 0 ≤ slots z j by unfold slots;positivity)) ?_
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,←exp_add,←pow_succ']
    congr 2
    push_cast
    unfold d
    ring

lemma window_cost (rp : 0 < R) (z : ℕ)
    (hz : |(z:ℝ)-j-R| ≤ R/1000)
    (h : 39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/R ≤ L) :
    slots z j ≤ R^j * exp L := by
  -- Use the exponential tangent at 4R/3 instead of R.
  have logq : log ((4:ℝ)/3) ≤ 288/1000 := by
    rw [show (4:ℝ)/3 = 2^2/3 by norm_num,log_div (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith only [log_two_lt_d9,log_three_gt_d9]
  refine (weight_bound (show 0 < 4/3*R by positivity) z j).trans ?_
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by norm_num) rp.ne',log_exp,log_exp]
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 (Nat.cast_nonneg (α:=ℝ) j)
  have c := mul_le_mul_of_nonneg_left logq (Nat.cast_nonneg (α:=ℝ) j)
  have d : ((j:ℝ)*(z-4/3*R)-(j:ℝ)*(j-1)/2)/(4/3*R) ≤
      (-249/1000)*(j:ℝ)+(3/8*(j:ℝ)*(j+1))/R := by
    field_simp
    linarith only [b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) rp.le]
  linarith only [d,h,c]

lemma upper_tail (hR : 10^9 ≤ R) (p : precise μ X j R) (p1 : precise μ X (j+1) R)
    (p2 : precise μ X (j+2) R)
    (h : 39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/R ≤ L) :
    1/2 ≤ exp L * μ.prob (fun g => (j:ℝ)+999/1000*R ≤ X g) := by
  let P (g : G) := (j:ℝ)+999/1000*R ≤ X g
  have rp : 0 < R := by linarith only [hR]
  have h0 : 0 < (R/1000)^2 := by positivity
  have hp : 0 < R^j := by positivity
  have a (g : G) : (R/1000)^2 * slots (X g) j ≤
      (R/1000)^2 * (R^j*exp L) * bit (P g) + slots (X g) j * ((X g:ℝ)-j-R)^2 := by
    have s : 0 ≤ slots (X g) j := by unfold slots; positivity
    rcases le_or_gt (|(X g:ℝ)-j-R|) (R/1000) with hz|hz
    · have u : P g := by unfold P; linarith only [(abs_le.mp hz).1]
      rw [bit_yes u,mul_one]
      exact (mul_le_mul_of_nonneg_left (window_cost rp _ hz h) h0.le).trans
        (le_add_of_nonneg_right (mul_nonneg s (sq_nonneg _)))
    have b := pow_le_pow_left₀ (by positivity) hz.le 2
    rw [sq_abs] at b
    rw [mul_comm _ (slots (X g) j)]
    exact (mul_le_mul_of_nonneg_left b s).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (bit_pos _)))
  have e := μ.mono (fun g _ => a g)
  rw [μ.scale,μ.mean_add,μ.scale] at e
  have b := (mul_le_mul_of_nonneg_left p.1 h0.le).trans
    (e.trans (add_le_add le_rfl (variance hR p p1 p2)))
  apply le_of_mul_le_mul_left _ (mul_pos h0 hp)
  change _ ≤ _ * (exp L * μ.prob P)
  unfold Babai.Law.prob
  linarith only [b,mul_pos h0 hp]

end Diameter250.Tilt
