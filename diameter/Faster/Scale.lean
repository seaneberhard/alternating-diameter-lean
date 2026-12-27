import Thirteen.Cancel

/-! The stabiliser radius is one original radius shorter than the radius
used for volume. A failure of any volume test pays for its own radius. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster

def stage (r : ℝ) (i : ℕ) : ℝ := (5*(2003/1000:ℝ)^i-2)*r

def innerStage (r : ℝ) (i : ℕ) : ℝ := stage r i - r

def Calm {n : ℕ} (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ x y : ℝ, 3 ≤ x → x ≤ (10:ℝ)^120 → 0 < y → x ≤ y^264 →
    volume S (x*r) ≤ y * volume S r

theorem stage_zero (r : ℝ) : stage r 0 = 3*r := by
  unfold stage
  norm_num

theorem stage_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (stage r) := by
  intro i j hij
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2003/1000) hij
  unfold stage
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) hr

theorem innerStage_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (innerStage r) := by
  intro i j hij
  unfold innerStage
  linarith only [stage_mono hr hij]

theorem stage_start {r : ℝ} (hr : 0 ≤ r) : 2*r ≤ innerStage r 0 := by
  rw [innerStage,stage_zero]
  linarith only [hr]

theorem stage_add (r : ℝ) (i : ℕ) : innerStage r i + r = stage r i :=
  sub_add_cancel _ _

private lemma stage_shift (r : ℝ) (i j : ℕ) :
    stage r (i+j) = (2003/1000:ℝ)^j * (stage r i + 2*r) - 2*r := by
  unfold stage
  rw [pow_add]
  ring

private lemma stage_pos {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : 0 ≤ stage r i + 2*r := by
  have h := stage_mono hr (Nat.zero_le i)
  rw [stage_zero] at h
  linarith only [h,hr]

theorem stage_step {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    2*innerStage r i+3*r ≤ innerStage r (i+1) := by
  unfold innerStage
  rw [stage_shift r i 1,pow_one]
  linarith only [stage_pos hr i]

theorem stage_far {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    12*stage r i+2*stage r (i+12)+4*r ≤ stage r (i+13) := by
  rw [stage_shift r i 12,stage_shift r i 13]
  have h : (12:ℝ)+2*(2003/1000:ℝ)^12 ≤ (2003/1000:ℝ)^13 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right h (stage_pos hr i),hr]

theorem stage_near {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    12*stage r i+2*stage r i+4*r ≤ stage r (i+4) := by
  rw [stage_shift r i 4]
  have h : (14:ℝ) ≤ (2003/1000:ℝ)^4 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right h (stage_pos hr i),hr]

private lemma stage_bound (i : ℕ) (hi : i ≤ 219) :
    14*(5*(2003/1000:ℝ)^i-2) ≤ (10:ℝ)^120 := by
  have p := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2003/1000)
    (by norm_num : (2003/1000:ℝ) ≤ 3) i).trans
    (pow_le_pow_right₀ (by norm_num) hi)
  have b : (14:ℝ)*(5*(3:ℝ)^219-2) ≤ (10:ℝ)^120 := by norm_num
  linarith only [p,b]

theorem stage_cap {r : ℝ} (hr : 0 ≤ r) : 14*stage r 219 ≤ (10:ℝ)^120*r := by
  rw [stage,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (stage_bound 219 le_rfl) hr

theorem stage_local {r : ℝ} (hr : 0 ≤ r) : 100*r ≤ 14*stage r 219 := by
  have h : 100*r ≤ 14*stage r 1 := by
    rw [stage,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hr
  exact h.trans (mul_le_mul_of_nonneg_left
    (stage_mono hr (by decide : 1 ≤ 219)) (by norm_num))

private lemma price264 {x y a : ℝ} (ha : 0 ≤ a) (h : a ≤ y^66) (p : x ≤ a^4) :
    x ≤ y^264 := by
  rw [show (264:ℕ) = 66*4 by decide,pow_mul]
  exact p.trans (pow_le_pow_left₀ ha h 4)

private lemma stage_price (i : ℕ) :
    5*(2003/1000:ℝ)^i-2 ≤ ((1006115/1000000:ℝ)*(10026347/10000000:ℝ)^i)^264 := by
  have a : (5:ℝ) ≤ (1006115/1000000:ℝ)^264 :=
    price264 (a:=1495351103/1000000000) (by norm_num) (by norm_num) (by norm_num)
  have b : (2003/1000:ℝ) ≤ (10026347/10000000:ℝ)^264 :=
    price264 (a:=1189652832/1000000000) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_pow,←pow_mul,mul_comm i,pow_mul]
  exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul a (pow_le_pow_left₀ (by norm_num) b i) (by positivity) (by positivity))

theorem stage_cost {n : ℕ} {S : Finset (A n)} {r : ℝ} (h : Calm S r)
    (i : ℕ) (hi : i ≤ 219) :
    volume S (stage r i) ≤ ((1006115/1000000:ℝ)*(10026347/10000000:ℝ)^i)*volume S r := by
  have a : (3:ℝ) ≤ 5*(2003/1000:ℝ)^i-2 := by
    linarith only [one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 2003/1000)]
  have b : 5*(2003/1000:ℝ)^i-2 ≤ (10:ℝ)^120 := by
    linarith only [a,stage_bound i hi]
  exact h _ _ a b (by positivity) (stage_price i)

theorem stage_record {n : ℕ} {S : Finset (A n)} {r : ℝ} (hr : 0 ≤ r) (h : Calm S r) :
    volume S (4*r) - volume S r ≤ 527/100000*volume S r := by
  have p : (4:ℝ) ≤ (100527/100000:ℝ)^264 :=
    price264 (a:=1414684731/1000000000) (by norm_num) (by norm_num) (by norm_num)
  have m := h 4 (100527/100000) (by norm_num) (by norm_num) (by norm_num) p
  linarith only [m,hr]

end Diameter250.Faster
