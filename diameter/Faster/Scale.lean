import Thirteen.Cancel

/-! Radii for the iterated stabiliser and centraliser counts. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster

def stage (r : ℝ) (i : ℕ) : ℝ := (2078/1000:ℝ)^i * r

def Calm {n : ℕ} (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ i : ℕ, 2 ≤ i → i ≤ 176 → volume S (stage r i) ≤ (100229/100000:ℝ)^i * volume S r

theorem stage_zero (r : ℝ) : stage r 0 = r := by
  rw [stage,pow_zero,one_mul]

theorem stage_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (stage r) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2078/1000) hij) hr

private lemma radius_shift (r : ℝ) (i j : ℕ) :
    stage r (i+j) = (2078/1000:ℝ)^j * stage r i := by
  unfold stage
  rw [pow_add]
  ring

private lemma radius_margin {r : ℝ} (hr : 0 ≤ r) (i : ℕ) (hi : 5 ≤ i) :
    (77/2)*r ≤ stage r i := by
  apply le_trans _ (stage_mono hr hi)
  exact mul_le_mul_of_nonneg_right (by norm_num : (77/2:ℝ) ≤ (2078/1000:ℝ)^5) hr

theorem stage_step {r : ℝ} (hr : 0 ≤ r) (i : ℕ) (hi : 5 ≤ i) :
    2*stage r i+3*r ≤ stage r (i+1) := by
  rw [radius_shift r i 1,pow_one]
  linarith only [radius_margin hr i hi, hr]

theorem stage_far {r : ℝ} (hr : 0 ≤ r) (i : ℕ) (hi : 5 ≤ i) :
    12*stage r i+2*stage r (i+7)+4*r ≤ stage r (i+8) := by
  rw [radius_shift r i 7,radius_shift r i 8]
  have margin := radius_margin hr i hi
  have bound : (12:ℝ)+2*(2078/1000:ℝ)^7+1 ≤ (2078/1000:ℝ)^8 := by norm_num
  have h := mul_le_mul_of_nonneg_right bound ((by positivity : 0 ≤ (77/2)*r).trans margin)
  linarith only [h,margin,hr]

theorem stage_near {r : ℝ} (hr : 0 ≤ r) (i : ℕ) (hi : 5 ≤ i) :
    12*stage r i+2*stage r i+4*r ≤ stage r (i+4) := by
  rw [radius_shift r i 4]
  have margin := radius_margin hr i hi
  have bound : (15:ℝ) ≤ (2078/1000:ℝ)^4 := by norm_num
  have h := mul_le_mul_of_nonneg_right bound ((by positivity : 0 ≤ (77/2)*r).trans margin)
  linarith only [h,margin,hr]

theorem stage_start {r : ℝ} (hr : 0 ≤ r) : 2*r ≤ stage r 5 := by
  linarith only [radius_margin hr 5 le_rfl,hr]

theorem stage_record {n : ℕ} {S : Finset (A n)} {r : ℝ} (hr : 0 ≤ r) (h : Calm S r) :
    volume S (4*r) - volume S r ≤ 459/100000*volume S r := by
  have rad : 4*r ≤ stage r 2 :=
    mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ (2078/1000:ℝ)^2) hr
  have b := (volume_le (S:=S) (ball_mono rad)).trans (h 2 le_rfl (by decide))
  have bound : (100229/100000:ℝ)^2 ≤ 459/100000+1 := by norm_num
  have c := b.trans (mul_le_mul_of_nonneg_right bound (volume_nonneg S r))
  linarith only [c]

end Diameter250.Faster
