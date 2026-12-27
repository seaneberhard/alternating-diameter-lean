import Improved.Factor

/-!
# The low harmonic levels for consecutive powers

On a level with 4k ≤ t the multiplicity grows by at most (1 + 8/10^8)^k.
Each nonzero eigenvalue at this level has 9999999th power at most 3^(-k).
The extra factor therefore more than pays for the new copies.
-/
noncomputable section
open Finset Equiv Real GroupDiameter Matrix UnitaryRep YoungDiagram
namespace Diameter250.Faster.Independent.SharpClimb
variable {k v t n : ℕ} {x : ℝ}

lemma copies_le (small : 4*k ≤ t) (larger : t ≤ v) (top : 100000000*v ≤ 100000006*t) :
    (3:ℝ)^k ≤ t.choose k ∧
      (v.choose k:ℝ) ≤ (100000008/100000000:ℝ)^k * t.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have eq (w : ℕ) (low : k ≤ w) : (w.choose (k+1):ℝ)*(k+1:ℝ) =
        w.choose k * ((w:ℝ)-k) := by
      have y := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq w k)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub low] using y
    have three : 3*(k+1:ℝ) ≤ (t:ℝ)-k := by
      have l : 4*((k:ℝ)+1) ≤ t := by exact_mod_cast small
      linarith only [l,Nat.cast_nonneg (α:=ℝ) k]
    have factor : (v:ℝ)-k ≤ 100000008/100000000*((t:ℝ)-k) := by
      have u : 100000000*(v:ℝ) ≤ 100000006*t := by exact_mod_cast top
      linarith only [u,three,Nat.cast_nonneg (α:=ℝ) k]
    have p : (0:ℝ) < k+1 := by positivity
    constructor
    · apply le_of_mul_le_mul_right _ p
      rw [eq t (by omega),pow_succ,mul_assoc]
      exact mul_le_mul a three (by positivity) (by positivity)
    apply le_of_mul_le_mul_right _ p
    rw [eq v (by omega),mul_assoc,eq t (by omega),pow_succ]
    have w : (k:ℝ) ≤ v := by exact_mod_cast (show k ≤ v by omega)
    exact (mul_le_mul b factor (sub_nonneg.mpr w) (by positivity)).trans_eq (by ring)

private lemma ratio_aux {r : ℕ} {u w : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hw' : w ≤ 1) (hr : r ≠ 0)
    (price : (r:ℝ)*(u - 1) ≤ (r:ℝ)*(1 - w⁻¹) + log 3)
    (hk : 1 ≤ k) (hx : 0 ≤ x)
    (l : (3:ℝ)^k ≤ t.choose k) (b : (v.choose k:ℝ) ≤ u^k * t.choose k)
    (cost : (t.choose k:ℝ)*x^r ≤ 1) :
    (v.choose k:ℝ) * x^(r+1) ≤ w * ((t.choose k:ℝ) * x^r) := by
  have a : u^r ≤ w^r*3 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by norm_num),
      log_pow, log_pow]
    exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu) (Nat.cast_nonneg r)).trans
      (price.trans (add_le_add
        (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hw) (Nat.cast_nonneg r)) (le_refl _)))
  have wp : 0 ≤ w^r := by positivity
  have lim : (u^k*x)^r ≤ w^r := by
    rw [mul_pow,←pow_mul,mul_comm k, pow_mul]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a k)
      (show 0 ≤ x^r by positivity)).trans
    rw [mul_pow,mul_assoc]
    have one : (w^r)^k ≤ w^r :=
      pow_le_of_le_one wp (pow_le_one₀ hw.le hw') (by omega)
    exact (mul_le_mul one ((mul_le_mul_of_nonneg_right l (by positivity)).trans cost)
      (by positivity) wp).trans_eq (mul_one _)
  have h : u^k*x ≤ w :=
    (pow_le_pow_iff_left₀ (by positivity) hw.le hr).mp lim
  rw [pow_succ x r]
  apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x^r*x)).trans
  exact (by ring : u^k * t.choose k * (x^r*x) =
    (u^k*x)*(t.choose k*x^r)).le.trans
    (mul_le_mul_of_nonneg_right h (by positivity))

lemma ratio_bound (low : 4*k ≤ t) (hk : 1 ≤ k) (larger : t ≤ v)
    (top : 100000000*v ≤ 100000006*t)
    (hx : 0 ≤ x) (cost : (t.choose k:ℝ)*x^9999999 ≤ 1) :
    (v.choose k:ℝ) * x^10000000 ≤ 99999999/100000000 * ((t.choose k:ℝ) * x^9999999) := by
  obtain ⟨l,b⟩ := copies_le low larger top
  exact ratio_aux (w:=99999999/100000000) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num; linarith only [Real.log_three_gt_d9]) hk hx l b cost


end Diameter250.Faster.Independent.SharpClimb
