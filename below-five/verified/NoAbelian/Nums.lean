import Turn.Theorem
import SeePrime.Result

/-!
# Comparing the elementary normalizer bound to the large conjugacy classes
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit

def depth (n : ℕ) := 52*JoinScale.t (log (n:ℝ))

theorem small_order : ∀ᶠ n : ℕ in atTop,
    ((n^(3*depth n+1):ℕ):ℝ) ≤ num n 2.9965 := by
  filter_upwards [JoinScale.eventually_far,
    logShift (by norm_num : (2:ℝ) < 2.9965) 625,
    eventually_ge_atTop 1] with n s high hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have row : 3*(depth n:ℝ)+1 ≤ 625*log (n:ℝ) := by
    unfold depth
    push_cast
    linarith only [s.large,s.t_bounds.2]
  rw [Nat.cast_pow,num,←log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  push_cast
  rw [rpow_two] at high
  linarith only [high,mul_le_mul_of_nonneg_right row s.pos.le]

theorem enough (h : BatchCost.Sizes n) : n^(6*8+4) < 2^(depth n) := by
  have hn : 1 ≤ n := le_trans (by decide) h.hn
  rw [depth,mul_comm 52,pow_mul]
  exact Nat.pow_lt_pow_left (h.far.order hn rfl) (by decide : 52 ≠ 0)

theorem avoid (h : BatchCost.Sizes n) (hm : (m:ℝ) ≤ (n:ℝ)^(0.533:ℝ)) :
    m < n ∧ n^2*m^8 < n^8 := by
  have p : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide) h.hn)
  have lo : (m:ℝ) < n := by
    simpa only [rpow_one] using hm.trans_lt
      (rpow_lt_rpow_of_exponent_lt p (by norm_num : (0.533:ℝ) < 1))
  refine ⟨by exact_mod_cast lo,?_⟩
  have top : (n:ℝ)^2 * (m:ℝ)^8 < (n:ℝ)^8 := by
    calc
      _ ≤ (n:ℝ)^2 * ((n:ℝ)^(0.533:ℝ))^8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 8) (by positivity)
      _ = (n:ℝ)^((2:ℝ)+0.533*8) := by
        rw [rpow_add (by positivity),rpow_two,rpow_mul (by positivity)]
        norm_num
      _ < _ := by
        simpa only [rpow_natCast] using
          rpow_lt_rpow_of_exponent_lt p (by norm_num : (2:ℝ)+0.533*8 < (↑(8:ℕ):ℝ))
  exact_mod_cast top

#print axioms small_order
#print axioms avoid
end NoAbelian
end
