import Batch.Singleton

/-!
# The shrinkage factor and depth of the tree

The fixed shrinkage factor can be taken as large as needed because
the refinement theorem is uniform in the action at each fixed factor.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree Pinned
open scoped Classical
noncomputable section
namespace BatchCost
variable {n : ℕ} {δ β σ C : ℝ}

def factor : ℕ := ⌈exp 5000⌉₊
def depth (n : ℕ) : ℕ := ⌈log (n:ℝ)/5000⌉₊+1
def height (n b : ℕ) := Nat.clog 2 (2*b)+depth n+1
def target (n : ℕ) (β : ℝ) := ⌈(n:ℝ)^β⌉₊

theorem factor_pos : 1 ≤ factor :=
  Nat.ceil_pos.mpr (exp_pos _)

theorem deep (hn : 1 ≤ (n:ℝ)) : n < factor^depth n := by
  have hp : 0 < (factor:ℝ) := by exact_mod_cast factor_pos
  have g : 5000 ≤ log (factor:ℝ) := by
    exact (log_exp _).symm.le.trans (log_le_log (exp_pos _) (Nat.le_ceil _))
  have t : log (n:ℝ)/5000 ≤ (⌈log (n:ℝ)/5000⌉₊:ℝ) := Nat.le_ceil _
  have up : (n:ℝ) < (factor:ℝ)^depth n := by
    rw [← log_lt_log_iff (zero_lt_one.trans_le hn) (by positivity),log_pow]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (depth n)))
    unfold depth
    push_cast
    linarith only [t]
  exact_mod_cast up

theorem depth_le (hn : 1 ≤ (n:ℝ)) (big : 10000 ≤ log (n:ℝ)) :
    (depth n:ℝ)+1 ≤ log (n:ℝ)/1000 := by
  unfold depth
  push_cast
  linarith only [big,Nat.ceil_lt_add_one (div_nonneg (log_nonneg hn)
    (by norm_num : (0:ℝ) ≤ 5000))]

theorem overhead (hn : 1 ≤ (n:ℝ)) (big : 10000 ≤ log (n:ℝ)) :
    (4:ℝ)^depth n ≤ (n:ℝ)^(0.003:ℝ) := by
  have p := zero_lt_one.trans_le hn
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow p]
  linarith only [depth_le hn big,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α:=ℝ) (depth n))]

theorem target_bounds (hn : 1 ≤ (n:ℝ)) (hp : 0 ≤ β) :
    0 < target n β ∧ (n:ℝ)^β ≤ target n β ∧ (target n β:ℝ) ≤ 2*(n:ℝ)^β := by
  have e := one_le_rpow hn hp
  exact ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le e),Nat.le_ceil _,by
    unfold target
    linarith only [e,Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg n) β)]⟩

theorem paid (hn : 1 ≤ (n:ℝ)) (big : 10000 ≤ log (n:ℝ)) (hp : 0 ≤ β) :
    bill ((n:ℝ)^(0.002:ℝ)) (height n (target n β)) ≤ 256*(n:ℝ)^(2*β+0.005) := by
  let b := target n β
  have p := zero_lt_one.trans_le hn
  have t := target_bounds hn hp
  have positive : 0 < 2*b := Nat.mul_pos (by decide) t.1
  have h : (4:ℝ)^(Nat.clog 2 (2*b)+depth n) ≤ (2*(2*(b:ℝ)))^2 * 4^depth n := by
    exact_mod_cast (quadratic (d:=depth n) positive)
  have up : (b:ℝ) ≤ 2*(n:ℝ)^β := t.2.2
  have d := overhead hn big
  change (n:ℝ)^(0.002:ℝ)*4^(Nat.clog 2 (2*b)+depth n+1) ≤ _
  rw [pow_succ]
  calc
    _ ≤ (n:ℝ)^(0.002:ℝ)*((2*(2*(2*(n:ℝ)^β)))^2*(n:ℝ)^(0.003:ℝ)*4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (h.trans (by gcongr)) (by norm_num)
    _ = _ := by
      rw [show 2*β+(0.005:ℝ)=0.002+(β+β)+0.003 by ring,rpow_add p,rpow_add p,rpow_add p]
      ring

#print axioms deep
#print axioms paid
end BatchCost
end
