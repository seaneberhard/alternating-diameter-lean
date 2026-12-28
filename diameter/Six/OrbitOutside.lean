import Improved.Band

/-!
# Second candidate outside the first path

Paper.tex lines 957–966. At most `2*m+1` coordinates have been used in
either conjugator. The same allowance covers the probability of hitting
an exposed label and the change in each factorial denominator.
-/

noncomputable section
open Real Diameter250

namespace Six.OrbitOutside

variable {n : ℕ}

private lemma allowance (hn : Tall n) {m : ℕ} (hm : (m:ℝ) ≤ (n:ℝ)^(0.016:ℝ)) :
    2*(m:ℝ)+1 ≤ (n:ℝ)^(-0.01:ℝ)/10000 * n ∧
    (m:ℝ) * (2*(m:ℝ)+1) ≤ (n:ℝ)^(-0.01:ℝ)/10000 * (n:ℝ)^(0.5054:ℝ) := by
  have h1 := one_le_rpow hn.one.le (show (0:ℝ) ≤ 0.016 by norm_num)
  have h2 : 30000 ≤ (n:ℝ)^(0.4634:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have h3 : (n:ℝ)^(0.016:ℝ) * (2*(m:ℝ)+1) ≤
      (n:ℝ)^(-0.01:ℝ)/10000 * (n:ℝ)^(0.5054:ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    calc
      _ ≤ 30000 * ((n:ℝ)^(0.016:ℝ) * (n:ℝ)^(0.016:ℝ)) := by
        have h : 2*(m:ℝ)+1 ≤ 3*(n:ℝ)^(0.016:ℝ) := by linarith only [h1,hm]
        linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^(0.016:ℝ) by positivity)]
      _ ≤ (n:ℝ)^(0.4634:ℝ) * ((n:ℝ)^(0.016:ℝ) * (n:ℝ)^(0.016:ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by
        rw [← rpow_add hn.pos, ← rpow_add hn.pos, ← rpow_add hn.pos]
        congr 1
        norm_num
  refine ⟨?_, (mul_le_mul_of_nonneg_right hm (by positivity)).trans h3⟩
  exact ((le_mul_of_one_le_left (by positivity) h1).trans h3).trans
    (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hn.one.le (by norm_num)) (by positivity))

lemma pos (hn : Tall n) {m : ℕ} (hm : (m:ℝ) ≤ (n:ℝ)^(0.016:ℝ)) : 2*m+1 < n := by
  have h := (allowance hn hm).1
  have h1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (show (-0.01:ℝ) ≤ 0 by norm_num)
  have h2 : 2*(m:ℝ)+1 < n := h.trans_lt
    (mul_lt_of_lt_one_left hn.pos (by linarith only [h1]))
  exact_mod_cast h2

private lemma denominator {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10000) :
    1+t ≤ (1+10*t) * (1-t)^2 := by
  calc
    _ ≤ (1+10*t) * (1-2*t) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity)

/-- The conditional probability bound for an outside candidate, including
the first hit contribution from the old path. -/
theorem bound (hn : Tall n) {m : ℕ} {f : ℝ} (hf : (n:ℝ)^(0.5054:ℝ) ≤ f)
    (hm : (m:ℝ) ≤ (n:ℝ)^(0.016:ℝ)) :
    ((f + m * (2*(m:ℝ)+1)) / ((n:ℝ) - (2*(m:ℝ)+1))) *
      (f / ((n:ℝ) - (2*(m:ℝ)+1))) ≤ (1+(n:ℝ)^(-0.01:ℝ)/1000) * (f^2 / n / n) := by
  let t := (n:ℝ)^(-0.01:ℝ)/10000
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/10000 := div_le_div_of_nonneg_right
    (rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num)) (by norm_num)
  have hd : (1-t) * n ≤ (n:ℝ) - (2*(m:ℝ)+1) := by
    have h : 2*(m:ℝ)+1 ≤ t * n := (allowance hn hm).1
    linarith only [h]
  have hp : 0 < (1-t) * (n:ℝ) := mul_pos (by linarith only [ht']) hn.pos
  have hf0 : 0 ≤ f := (rpow_nonneg (Nat.cast_nonneg n) _).trans hf
  have hb : f + m * (2*(m:ℝ)+1) ≤ (1+t)*f := by
    have h := (allowance hn hm).2.trans (mul_le_mul_of_nonneg_left hf ht)
    change (m:ℝ) * (2*(m:ℝ)+1) ≤ t * f at h
    linarith only [h]
  calc
    _ ≤ ((1+t)*f / ((1-t)*n)) * (f / ((1-t)*n)) :=
      mul_le_mul ((div_le_div_of_nonneg_right hb (hp.le.trans hd)).trans
          (div_le_div_of_nonneg_left (by positivity) hp hd))
        (div_le_div_of_nonneg_left hf0 hp hd) (div_nonneg hf0 (hp.le.trans hd))
        (div_nonneg (by positivity) hp.le)
    _ = (1+t)/(1-t)^2 * (f^2 / n / n) := by
      have h₀ := hn.pos
      have h₁ : 0 < 1-t := by linarith only [ht']
      field_simp
    _ ≤ (1+10*t) * (f^2 / n / n) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos (by linarith only [ht']))).mpr (denominator ht ht'))
      (by positivity)
    _ = _ := by unfold t; ring

end Six.OrbitOutside
