import Amplify.Cross

/-!
# Contradicting the number of conjugates by the ambient size bound
-/
open Finset Equiv Real Filter WeightedTree Copies Ten.LocalBreak
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace Amplify
variable {n k m : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k} {d : Gauge (A n)}

open SparseAction

theorem small_order : ∀ᶠ n : ℕ in atTop,
    ((n^(140*JoinScale.t (log (n:ℝ))+8):ℕ):ℝ) ≤ num n 2.9965 := by
  filter_upwards [JoinScale.eventually_far,
    logShift (by norm_num : (2:ℝ) < 2.9965) 568,
    eventually_ge_atTop 1] with n s high hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have row : 140*(JoinScale.t (log (n:ℝ)):ℝ)+8 ≤ 568*log (n:ℝ) := by
    linarith only [s.large,s.t_bounds.2]
  rw [Nat.cast_pow,num,←log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  push_cast
  rw [rpow_two] at high
  linarith only [high,mul_le_mul_of_nonneg_right row s.pos.le]


theorem room : ∀ᶠ n : ℕ in atTop, Room n (cut n) := by
  filter_upwards [eventually_ge_atTop 1,shiftPower (by norm_num : (1.599:ℝ)<2) 4]
    with n hn h
  have w : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := zero_lt_one.trans_le w
  have c : (cut n:ℝ) ≤ (n:ℝ)^(0.533:ℝ) := Nat.floor_le (by positivity)
  have t : (cut n:ℝ)+1 ≤ 2*(n:ℝ)^(0.533:ℝ) := by
    rw [two_mul]
    exact add_le_add c (one_le_rpow w (by norm_num))
  have d : (n:ℝ)*cut n ≤ (n:ℝ)^(1.599:ℝ) := by
    apply (mul_le_mul_of_nonneg_left c p.le).trans
    rw [show (n:ℝ)*(n:ℝ)^(0.533:ℝ) = (n:ℝ)^(1+0.533:ℝ) by rw [rpow_add p,rpow_one]]
    exact rpow_le_rpow_of_exponent_le w (by norm_num)
  have u : (cut n:ℝ)^2*(cut n+1:ℝ) ≤ 2*(n:ℝ)^(1.599:ℝ) := by
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) c 2) t (by positivity)
      (by positivity)).trans
    rw [show (1.599:ℝ)=0.533+0.533+0.533 by norm_num,rpow_add p,rpow_add p]
    exact le_of_eq (by ring)
  rw [rpow_two] at h
  unfold SparseAction.Room
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  linarith only [d,u,h,rpow_pos_of_pos p (1.599:ℝ)]

theorem not_full :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (A n)} {d : Gauge (A n)}, Incidences.Sparse d →
      Incidences.Excludes d H → num n 2.9965 < (Nat.card H:ℝ) → ¬ InnerClass.Full d H := by
  filter_upwards [room,small_order,JoinScale.eventually_far,eventually_ge_atTop 1]
    with n space low s hn
  intro H d sp e big full
  have h := cross_order (few_points sp full (by exact_mod_cast hn))
    (by rw [Fintype.card_fin];exact space)
    (by rw [Fintype.card_fin];exact no_cross e full)
    (k:=JoinScale.t (log (n:ℝ))) (by rw [Fintype.card_fin];exact s.order hn rfl)
  rw [Fintype.card_fin] at h
  exact big.not_ge ((Nat.cast_le.mpr h).trans low)

#print axioms not_full
end Amplify
end
