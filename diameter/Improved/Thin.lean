import GroupDiameter.Doubling

/-!
# The low harmonic levels for consecutive powers

On a level with 4k ≤ t the multiplicity grows by at most 1.003^k.
Each nonzero eigenvalue at this level has 255th power at most 3^(-k).
The extra factor therefore more than pays for the new copies.
-/
noncomputable section
open Finset Equiv Real GroupDiameter Matrix UnitaryRep YoungDiagram
namespace Diameter250.Fast
variable {k v t n : ℕ} {x : ℝ}

lemma copies_le (small : 4*k ≤ t) (larger : t ≤ v) (top : 500*v ≤ 501*t) :
    (3:ℝ)^k ≤ t.choose k ∧
      (v.choose k:ℝ) ≤ (1003/1000:ℝ)^k * t.choose k := by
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
    have factor : (v:ℝ)-k ≤ 1003/1000*((t:ℝ)-k) := by
      have u : 500*(v:ℝ) ≤ 501*t := by exact_mod_cast top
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

lemma ratio_bound (low : 4*k ≤ t) (hk : 1 ≤ k) (larger : t ≤ v) (top : 500*v ≤ 501*t)
    (hx : 0 ≤ x) (cost : (t.choose k:ℝ)*x^255 ≤ 1) :
    (v.choose k:ℝ) * x^256 ≤ 999/1000 * ((t.choose k:ℝ) * x^255) := by
  obtain ⟨l,b⟩ := copies_le low larger top
  have a : (1003/1000:ℝ)^255 ≤ (999/1000:ℝ)^255*3 := by norm_num
  have w : 0 ≤ (999/1000:ℝ)^255 := by positivity
  have lim : ((1003/1000:ℝ)^k*x)^255 ≤ (999/1000:ℝ)^255 := by
    rw [mul_pow,←pow_mul,mul_comm k, pow_mul]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a k)
      (show 0 ≤ x^255 by positivity)).trans
    rw [mul_pow,mul_assoc]
    have one : ((999/1000:ℝ)^255)^k ≤ (999/1000:ℝ)^255 :=
      pow_le_of_le_one w (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)
    exact (mul_le_mul one ((mul_le_mul_of_nonneg_right l (by positivity)).trans cost)
      (by positivity) w).trans_eq (mul_one _)
  have h : (1003/1000:ℝ)^k*x ≤ 999/1000 :=
    (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (255:ℕ) ≠ 0)).mp lim
  rw [show x^256 = x^255*x by rw [←pow_succ]]
  apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x^255*x)).trans
  exact (by ring : (1003/1000:ℝ)^k * t.choose k * (x^255*x) =
    ((1003/1000:ℝ)^k*x)*(t.choose k*x^255)).le.trans
    (mul_le_mul_of_nonneg_right h (by positivity))

end Diameter250.Fast
