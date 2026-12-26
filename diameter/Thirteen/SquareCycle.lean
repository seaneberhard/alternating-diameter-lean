import Thirteen.Quadratic
import Improved.Local

/-! A three-cycle in length proportional to the square of the logarithm. -/

noncomputable section
open Real Vtlean.NonVN Babai.Alt
namespace Diameter250.XIII
variable {n : ℕ} {S : Finset (A n)} {r s B : ℝ} {w : A n}

/-- A quadratic step doubles the exponent in the support bound. -/
private lemma double_exponent {N m d : ℝ} {i : ℕ} (hn : 0 < N) (hm : 0 ≤ m)
    (small : 16*m ≤ N) (budget : 8*m*2^i ≤ N) (large : N ≤ m^2)
    (step : d*N < 3*N + (309/100:ℝ)*m^2) :
    d < m ∧ 8*d*2^(i+i) ≤ N := by
  have q : d*N < 8*m^2 := by linarith only [hn,large,step]
  constructor
  · apply (mul_lt_mul_iff_left₀ hn).mp
    linarith only [q,mul_le_mul_of_nonneg_right small hm,sq_nonneg m]
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    8*d*2^(i+i)*N = 8*2^(i+i)*(d*N) := by ring
    _ ≤ 8*2^(i+i)*(8*m^2) := mul_le_mul_of_nonneg_left q.le (by positivity)
    _ = (8*m*2^i)^2 := by rw [pow_add]; ring
    _ ≤ N^2 := pow_le_pow_left₀ (by positivity) budget 2
    _ = N*N := sq N

private lemma square_aux (hn : 10000 ≤ n) (hl : Level S s 3) (hs : 0 ≤ s)
    (hB : 0 ≤ B) (i : ℕ) (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1)
    (hsmall : 16*(moved w).card ≤ n)
    (budget : 8*((moved w).card:ℝ)*2^i ≤ n)
    (length : r+2*s ≤ (i:ℝ)^2*B) :
    ∃ v ∈ ball S ((4*7^16*16:ℝ)*log (n:ℝ)^2*B), v.val.IsThreeCycle := by
  induction w using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf
      generalizing i r with
  | h w ih =>
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hm : 3 ≤ ((moved w).card:ℝ) := by exact_mod_cast nontrivial_support hne
    obtain ⟨u,hu,hne',hmove⟩ := quadratic_word hn hl hs hr hw hne (by omega)
    have step : ((moved u).card:ℝ)*n < 3*(n:ℝ) + (309/100:ℝ)*((moved w).card:ℝ)^2 := by
      have e : ((moved u).card:ℝ)-3 < (309/100:ℝ)*((moved w).card:ℝ)^2/n := by
        linarith only [hmove]
      linarith only [(lt_div_iff₀ hn').mp e]
    have cost : 4*(r+s)+2*s ≤ 4*((i:ℝ)^2*B) := by linarith only [length,hs]
    rcases lt_or_ge (((moved w).card:ℝ)^2) (n:ℝ) with last | large
    · have tiny : ((moved u).card:ℝ) < 7 := by
        apply (mul_lt_mul_iff_left₀ hn').mp
        linarith only [hn',step,last]
      have tiny' : (moved u).card < 7 := by exact_mod_cast tiny
      obtain ⟨v,hv,h3⟩ := cycle_of_small hn hl hs (by positivity) hu hne' (by omega)
      refine ⟨v,ball_mono ?_ hv,card_support_eq_three_iff.mp h3⟩
      have exp_bound : (2:ℝ)^i ≤ n :=
        (le_mul_of_one_le_left (by positivity) (show 1 ≤ 8*((moved w).card:ℝ) by
          linarith only [hm])).trans budget
      have log_bound := log_le_log (by positivity) exp_bound
      rw [log_pow] at log_bound
      have index : (i:ℝ) ≤ 4*log (n:ℝ) := by
        linarith only [log_bound,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
          (Nat.cast_nonneg (α:=ℝ) i),Nat.cast_nonneg (α:=ℝ) i]
      calc
        ((moved u).card:ℝ)^16*(4*(r+s)+2*s)
            ≤ 7^16*(4*((i:ℝ)^2*B)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) tiny.le 16) cost
                (by positivity) (by positivity)
        _ ≤ 7^16*(4*((4*log (n:ℝ))^2*B)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) index 2) hB)
            (by norm_num)) (by positivity)
        _ = _ := by ring
    have small : 16*((moved w).card:ℝ) ≤ n := by exact_mod_cast hsmall
    obtain ⟨drop,hnext⟩ := double_exponent hn' (by positivity) small budget large step
    have lt : (moved u).card < (moved w).card := by exact_mod_cast drop
    refine ih u lt (i:=i+i) (r:=4*(r+s)) (by positivity) hu hne' (by omega) hnext ?_
    rw [Nat.cast_add]
    exact cost.trans_eq (by ring)

theorem square_cycle (hn : 10000 ≤ n) (hl : Level S s 3) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 16*(moved w).card ≤ n) :
    ∃ v ∈ ball S ((4*7^16*16:ℝ)*log (n:ℝ)^2*(r+2*s)), v.val.IsThreeCycle := by
  refine square_aux hn hl hs (by positivity) 1 hr hw hne hsmall ?_ ?_
  · have small : 16*((moved w).card:ℝ) ≤ n := by exact_mod_cast hsmall
    linarith only [small]
  · simp

end Diameter250.XIII
