import Six.CostLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The record costs in §22 (lines 3011–3016 and 3050–3065). In the notation
of the paper, i is a₀, W is B_* and a = 0.9999 α. For t = 0 we set β = 1
so that the wide-letter cost vanishes without a division by zero.
-/

namespace Six.CostTrainTail

noncomputable def beta (delta : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 1 else delta - 0.524 - (1 - delta + 0.00005) / t

noncomputable def W (delta : ℝ) (t i : ℕ) : ℝ :=
  max 0 (1 - delta - i * (delta - 0.524)) + i * beta delta t

noncomputable def Cstar (x w a : ℝ) : ℝ :=
  if x ≤ 2 * a then 2 * 0.500001 / a
  else 4 + 4 * Real.log (x / (2 * a)) + 2 * w / a

noncomputable def tail (delta : ℝ) (t i : ℕ) (a : ℝ) : ℝ :=
  Cstar (0.500001 - W delta t i) (W delta t i) a +
    0.500001 * t / (0.9999 * beta delta t)

structure Valid (delta : ℝ) (t i : ℕ) (a : ℝ) : Prop where
  index : i ≤ t
  count : t ≤ 23
  zero : t = 0 → delta = 1
  beta_pos : 0 < beta delta t
  W_nonneg : 0 ≤ W delta t i
  W_lt : W delta t i < 0.500001
  a_pos : 0 < a
  nonneg : 0 ≤ tail delta t i a

/-- Common denominator for β, B_* and A_*. -/
private def den (t : ℕ) : ℕ := 1000000 * (if t = 0 then 1 else t)

private def bNum (d t : ℕ) : ℕ :=
  if t = 0 then 1000000 else d * 10000 * (t + 1) - (524000 * t + 1000050)

private def cut (d i : ℕ) : ℕ := (1000000 + 524000 * i) - d * 10000 * (i + 1)

private def wNum (d t i : ℕ) : ℕ :=
  cut d i * (if t = 0 then 1 else t) + i * bNum d t

private def fNum (t : ℕ) : ℕ := 500001 * (if t = 0 then 1 else t)

private theorem den_pos (t : ℕ) : 0 < den t := by
  unfold den
  split <;> omega

private theorem beta_eq (d t : ℕ) (hb : 0 < bNum d t) :
    beta (d / 100) t = (bNum d t : ℝ) / den t := by
  unfold beta bNum den at *
  by_cases ht : t = 0
  · norm_num [ht]
  simp only [ite_eq_right ht] at hb ⊢
  rw [Nat.cast_sub (by omega : 524000 * t + 1000050 ≤ d * 10000 * (t + 1))]
  push_cast
  field_simp
  ring

private theorem cut_eq (d i : ℕ) :
    max 0 (1 - (d : ℝ) / 100 - i * (d / 100 - 0.524)) = (cut d i : ℝ) / 1000000 := by
  unfold cut
  rcases le_total (d * 10000 * (i + 1)) (1000000 + 524000 * i) with h | h
  · rw [Nat.cast_sub h]
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h' ⊢
    rw [max_eq_right (by linarith only [h'])]
    ring
  · rw [Nat.sub_eq_zero_of_le h]
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h' ⊢
    rw [max_eq_left (by linarith only [h'])]
    norm_num

private theorem W_eq (d t i : ℕ) (hb : 0 < bNum d t) :
    W (d / 100) t i = (wNum d t i : ℝ) / den t := by
  unfold W
  rw [cut_eq, beta_eq d t hb]
  have ht : 0 < (if t = 0 then 1 else t) := by split <;> omega
  unfold wNum den
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem f_eq (t : ℕ) : (0.500001 : ℝ) = (fNum t : ℝ) / den t := by
  have ht : 0 < (if t = 0 then 1 else t) := by split <;> omega
  unfold fNum den
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private theorem tail_nonneg (d : ℝ) (t i : ℕ) (a : ℝ) (ha : 0 < a)
    (hb : 0 < beta d t) (hw : 0 ≤ W d t i) : 0 ≤ tail d t i a := by
  unfold tail Cstar
  split
  · positivity
  · rename_i h
    have hlog : 0 ≤ Real.log ((0.500001 - W d t i) / (2 * a)) :=
      Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith only [h]))
    positivity

/-- Round a quotient up in units of 10⁻¹⁵. -/
private def up (p q : ℕ) : ℕ := p * 1000000000000000 / q + 1

private theorem up_le (p q : ℕ) (hq : 0 < q) :
    (p : ℝ) / q ≤ (up p q : ℝ) / 1000000000000000 := by
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  unfold up
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hq).1
    (Nat.lt_succ_self (p * 1000000000000000 / q))).le

private def narrow (X B w A D : ℕ) : ℕ :=
  if X * D ≤ 2 * A * B then up (1000002 * D) (1000000 * A)
  else 4000000000000000 + 4 * CostLog.upper (X * D) (2 * A * B) + up (2 * w * D) (B * A)

private def wide (t B b : ℕ) : ℕ :=
  up (500001 * t * B) (999900 * b)

private theorem narrow_le {X B w A D : ℕ} (hB : 0 < B) (hA : 0 < A) (hD : 0 < D) :
    Cstar (X / B) (w / B) (A / D) ≤ (narrow X B w A D : ℝ) / 1000000000000000 := by
  have iff' : (X : ℝ) / B ≤ 2 * (A / D) ↔ X * D ≤ 2 * A * B := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  unfold Cstar narrow
  simp only [iff']
  split
  · have h := up_le (1000002 * D) (1000000 * A) (by positivity)
    push_cast at h
    apply le_trans _ h
    apply le_of_eq
    field_simp
    ring
  · rename_i h
    have hlog := (CostLog.bounds (by positivity : 0 < 2 * A * B) (le_of_not_ge h)).2
    have hup := up_le (2 * w * D) (B * A) (by positivity)
    push_cast at hlog hup ⊢
    have heq : ((X : ℝ) / B) / (2 * (A / D)) = X * D / (2 * A * B) := by
      field_simp
    have h' : 2 * ((w : ℝ) / B) / (A / D) = 2 * w * D / (B * A) := by
      field_simp
    rw [heq, h']
    linarith only [hlog, hup]

private theorem wide_le {t B b : ℕ} (hB : 0 < B) (hb : 0 < b) :
    0.500001 * t / (0.9999 * ((b : ℝ) / B)) ≤ (wide t B b : ℝ) / 1000000000000000 := by
  have hup := up_le (500001 * t * B) (999900 * b) (by positivity)
  push_cast at hup
  apply le_trans _ hup
  apply le_of_eq
  field_simp
  ring

/-- Delta is a percentage, A / D is an exact fraction, and Z gives an
upper bound in billionths. -/
def check (delta t i A D Z : ℕ) : Bool :=
  decide (i ≤ t ∧ t ≤ 23 ∧ (t = 0 → delta = 100) ∧ 0 < A ∧ 0 < D ∧
    0 < bNum delta t ∧ wNum delta t i < fNum t ∧
    narrow (fNum t - wNum delta t i) (den t) (wNum delta t i) A D +
      wide t (den t) (bNum delta t) ≤ Z * 1000000)

theorem sound {delta t i A D Z : ℕ} (ok : check delta t i A D Z = true) :
    Valid (delta / 100) t i (A / D) ∧
    tail (delta / 100) t i (A / D) ≤ (Z : ℝ) / 1000000000 := by
  unfold check at ok
  obtain ⟨hi, ht, hz, hA, hD, hb, hw, hcost⟩ := of_decide_eq_true ok
  have hB := den_pos t
  have hn := beta_eq delta t hb
  have hm := W_eq delta t i hb
  have hbp : 0 < beta (delta / 100) t := by rw [hn]; positivity
  have hwp : 0 ≤ W (delta / 100) t i := by rw [hm]; positivity
  have hap : (0 : ℝ) < A / D := by positivity
  constructor
  · refine ⟨hi, ht, ?_, hbp, hwp, ?_, hap, tail_nonneg _ _ _ _ hap hbp hwp⟩
    · intro h
      rw [hz h]
      norm_num
    · rw [hm, f_eq t]
      exact div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr hw) (by positivity)
  · have hX : 0.500001 - W (delta / 100) t i =
        ((fNum t - wNum delta t i : ℕ) : ℝ) / den t := by
      rw [hm, f_eq t, Nat.cast_sub hw.le, sub_div]
    unfold tail
    rw [hX, hm, hn]
    have hs := narrow_le (X := fNum t - wNum delta t i) (w := wNum delta t i) hB hA hD
    have hl := wide_le (t := t) hB hb
    have hh := (Nat.cast_le (α := ℝ)).mpr hcost
    push_cast at hh
    linarith only [hs, hl, hh]

end Six.CostTrainTail
