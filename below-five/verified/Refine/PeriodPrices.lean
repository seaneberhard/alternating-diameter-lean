import Formation.Step37

/-!
# Counting with the known upper bound on the largest period class

This module specializes the estimates of Adam Thomas in Six/CostTrainTail,
Six/PromoPairRatio and Six/PromoFinal, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The colour in the prediction step is a period class of the original element.
Its bound follows directly from the hypotheses supplied by the opening.
The fixed point threshold in the separate exit test stays unchanged.
-/

namespace Six.PromoShift
variable {n f : ℝ} {t : ℕ}

/-- Line 3037, with the finite constant from the partial shift blocks. -/
theorem peak_false_power (hn : 1 ≤ n) (hf : f ≤ 0.507) (ht : 0 < t)
    (δ r : ℝ) (β : ℝ) (hβ : β = δ - 0.507 - (1 - δ + 0.00005) / t) :
    n * (n ^ ((t : ℝ) * β) * (n ^ r) ^ 2 * (3 * n ^ (f - δ)) ^ (t + 1)) ≤
      3 ^ (t + 1) * (n ^ f * n ^ (2 * r - 0.00005)) := by
  have hp : 0 < n := by linarith
  have htp : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  have hβ' : (t : ℝ) * β = t * (δ - 0.507) - (1 - δ + 0.00005) := by
    rw [hβ, mul_sub, mul_div_cancel₀ _ htp]
  calc
    _ = 3 ^ (t + 1) *
        n ^ (1 + (t : ℝ) * β + r * (↑(2 : ℕ) : ℝ) + (f - δ) * (↑(t + 1) : ℝ)) := by
      rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one,
        Real.rpow_mul_natCast hp.le, Real.rpow_mul_natCast hp.le, mul_pow]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hn
      push_cast
      linarith only [hβ', mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) t)]

end Six.PromoShift

section
/- Six/PeakTail.lean -/
/-!
The record costs in §22 (lines 3011–3016 and 3050–3065). In the notation
of the paper, i is a₀, W is B_* and a = 0.9999 α. For t = 0 we set β = 1
so that the wide-letter cost vanishes without a division by zero.
-/

namespace Six.PeakTail

noncomputable def beta (delta : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 1 else delta - 0.507 - (1 - delta + 0.00005) / t

noncomputable def W (delta : ℝ) (t i : ℕ) : ℝ :=
  max 0 (1 - delta - i * (delta - 0.507)) + i * beta delta t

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
  if t = 0 then 1000000 else d * 10000 * (t + 1) - (507000 * t + 1000050)

private def cut (d i : ℕ) : ℕ := (1000000 + 507000 * i) - d * 10000 * (i + 1)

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
  rw [Nat.cast_sub (by omega : 507000 * t + 1000050 ≤ d * 10000 * (t + 1))]
  push_cast
  field_simp
  ring

private theorem cut_eq (d i : ℕ) :
    max 0 (1 - (d : ℝ) / 100 - i * (d / 100 - 0.507)) = (cut d i : ℝ) / 1000000 := by
  unfold cut
  rcases le_total (d * 10000 * (i + 1)) (1000000 + 507000 * i) with h | h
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

end Six.PeakTail
end

section
/- Six/PeakRatio.lean -/
/-!
# Discarding oversized lists

Paper.tex 3030–3040. Compare the finite pair estimate with the pruning
threshold, including the case of no wide tests at the full shift interval.
The divisor estimate is supplied separately, uniformly for d ≤ n.
-/

namespace Six.PeakRatio

open Real Diameter250 MomentTraining
noncomputable section

variable {n d F t : ℕ} {α δ β : ℝ}

private lemma leading (hn : Room n)
    (hd : (d.divisors.card : ℝ) ≤ (n : ℝ) ^ (0.000001 : ℝ)) :
    3 * (1 + log (n : ℝ)) * d.divisors.card ≤
      (10 : ℝ) ^ (-42 : ℤ) * (n : ℝ) ^ (0.000005 : ℝ) := by
  have hl := hn.plus
  have h9 : (10 : ℝ)^60 ≤ log (n : ℝ)^9 :=
    hn.long.trans (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have h10 : 3 * (1 + log (n : ℝ)) ≤ (10 : ℝ) ^ (-42 : ℤ) * log (n : ℝ)^10 := by
    norm_num
    linarith only [hn.long, mul_le_mul_of_nonneg_right h9 hl.le]
  calc
    _ ≤ ((10 : ℝ)^(-42 : ℤ) * log (n : ℝ)^10) * (n : ℝ)^(0.000001 : ℝ) :=
      mul_le_mul h10 hd (Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hn.power (by norm_num)) (by positivity)

private lemma block_constant (hn : Room n) (ht : t ≤ 23) :
    (3 : ℝ) ^ (t + 1) ≤ (10 : ℝ)^(-42 : ℤ) * (n : ℝ)^(0.000005 : ℝ) := by
  have h : (10 : ℝ)^60 ≤ log (n : ℝ)^10 :=
    hn.long.trans (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  calc
    _ ≤ (3 : ℝ)^24 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (10 : ℝ)^(-42 : ℤ) * (10 : ℝ)^60 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (h.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
      (by positivity)

/-- Rewriting the finite class size as a power does not introduce a
rounding allowance. -/
lemma exponent (hn : Room n) (hF : 1 ≤ F)
    (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.507 : ℝ)) :
    ∃ f : ℝ, f ≤ 0.507 ∧ (n : ℝ)^f = F := by
  have hf : 0 < (F : ℝ) := Nat.cast_pos.mpr hF
  refine ⟨log F / log n, ?_, ?_⟩
  · rw [div_le_iff₀ hn.plus, ← log_rpow hn.pos]
    exact log_le_log hf hmax
  · rw [rpow_def_of_pos hn.pos, mul_div_cancel₀ _ hn.plus.ne', exp_log hf]

/-- For a positive number of wide tests this uses the saving 0.00005 of
line 3037. The zero-test column has exactly the boundary contribution
3 F R², which the same estimate covers. -/
lemma boundary (hn : Room n) (hF : 1 ≤ F)
    (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.507 : ℝ))
    (hz : t = 0 → δ = 1) (hb : 0 < t → β = PeakTail.beta δ t) :
    (n : ℝ) * ((n : ℝ)^((t : ℝ)*β) * ((n : ℝ)^α)^2 *
        (3 * ((F : ℝ) / (n : ℝ)^δ))^(t + 1)) ≤
      3^(t + 1) * (F * (n : ℝ)^(2*α)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hz rfl]
    have h := hn.pos
    simp only [Nat.cast_zero, zero_mul, rpow_zero, one_mul, rpow_one,
      Nat.zero_add, pow_one]
    rw [show 2 * α = α * (↑(2 : ℕ) : ℝ) by push_cast; ring, rpow_mul_natCast hn.pos.le]
    exact le_of_eq (by field_simp)
  · obtain ⟨f, hf, hpow⟩ := exponent hn hF hmax
    rw [← hpow, ← rpow_sub hn.pos]
    refine (PromoShift.peak_false_power hn.one.le hf ht δ α β ?_).trans ?_
    · rw [hb ht, PeakTail.beta, ite_eq_right ht.ne']
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
          (by positivity)) (by positivity)


/-- The upper bound required by `PromoBudget.often` with true-hit
fraction 10⁻⁴⁰ and list-width exponent 2α + 0.000005. -/
theorem ratio (hn : Room n)
    (hd : (d.divisors.card : ℝ) ≤ (n : ℝ) ^ (0.000001 : ℝ))
    (hF : 1 ≤ F) (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.507 : ℝ))
    (ht : t ≤ 23) (hz : t = 0 → δ = 1)
    (hb : 0 < t → β = PeakTail.beta δ t) :
    let R := (n : ℝ)^α
    let K := (n : ℝ)^((t : ℝ)*β)
    let Δ := (F : ℝ)/(n : ℝ)^δ
    3 * R^2 * (F * (1 + Real.log n) * d.divisors.card) +
      (n : ℝ) * (K * R^2 * (3 * Δ)^(t + 1)) ≤
      (n : ℝ)^(2*α + 0.000005) * ((10 : ℝ)^(-40 : ℤ) * F - 10^4 / C₁ * F) := by
  dsimp only
  have hpow : ((n : ℝ)^α)^2 = (n : ℝ)^(2*α) := by
    rw [← rpow_mul_natCast hn.pos.le]
    push_cast
    rw [mul_comm α]
  let q := (F : ℝ) * (n : ℝ)^(2*α)
  have hq : 0 ≤ q := by unfold q; positivity
  have hc : (10 : ℝ)^(-42 : ℤ) + (10 : ℝ)^(-42 : ℤ) ≤
      (10 : ℝ)^(-40 : ℤ) - 10^4 / C₁ := by norm_num [C₁]
  calc
    _ ≤ 3 * ((n : ℝ)^α)^2 * (F * (1 + Real.log n) * d.divisors.card) +
        3^(t + 1) * q :=
      add_le_add (le_refl _) (boundary hn hF hmax hz hb)
    _ = (3 * (1 + log (n : ℝ)) * d.divisors.card + 3^(t + 1)) * q := by
      rw [hpow]
      unfold q
      ring
    _ ≤ ((10 : ℝ)^(-42 : ℤ) * (n : ℝ)^(0.000005 : ℝ) +
        (10 : ℝ)^(-42 : ℤ) * (n : ℝ)^(0.000005 : ℝ)) * q :=
      mul_le_mul_of_nonneg_right (add_le_add (leading hn hd) (block_constant hn ht)) hq
    _ ≤ ((10 : ℝ)^(-40 : ℤ) - 10^4 / C₁) * (n : ℝ)^(0.000005 : ℝ) * q := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hq
    _ = _ := by
      rw [rpow_add hn.pos]
      unfold q
      ring

end
end Six.PeakRatio

#print axioms Six.PeakRatio.ratio
end
section
/- Six/PeakFinal.lean -/
/-! Prediction success from the actual training data. Combine the cycle
selector, two independent narrow tests, rejection counts and estimate for
oversized lists, paper.tex 3019–3040 and 3050–3076. -/
noncomputable section
open Real Finset Babai.Alt Diameter250
open Six.PromoMass Six.PromoBudget Six.PromoHistories Six.PromoDecoder
open Six.PromoAverage Six.PromoRecovery Six.CyclePredict Six.PromoCert
open Six.PromoRetention Six.PromoStrong Six.PromoKernel Six.PromoSuccess Six.PromoTrials
open Six.PromoReindex Six.MomentTraining
open scoped Classical

namespace Six.PeakFinal
set_option maxHeartbeats 300000

variable {n s t w h m d D l a : ℕ} {X : Type}
  {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)] [Fintype X] [DecidableEq X] [Nonempty X]
  (P : Setup u d X D s t w h m)

theorem success (room : Room n) (peak : Peak u d)
    (divs : (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.000001:ℝ))
    (maxF : ((colour u d).card:ℝ) ≤ (n:ℝ)^(0.507:ℝ))
    (ht : t ≤ 23) {α β δ : ℝ} (hz : t=0 → δ=1)
    (hb : 0<t → β=PeakTail.beta δ t)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (hN : 1 < P.N) (he : ∀ x, P.e x = x.val)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hne : P.B.Nonempty)
    (hn : 0 < D) (cut : ((colour u d).card:ℝ) ≤ 2 * ((colour u d).card/(n:ℝ)^δ) * D)
    (hc : ((colour u d).card:ℝ) ≤ P.N)
    (len : h+l=m) (hh : 0 < h) (ha : a ≤ t)
    {U b ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε)
    (himages : ∀ y : Fin (m+1) → Fin n, log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (htail : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → Fin n,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (hα : 0 < α) (hlen : U/(0.9999*(α*log n)) ≤ (↑(m+1:ℕ):ℝ))
    (hsize : 100000/(P.N-1) ≤ α*log n)
    (herr : 0 < l → error P.N ((colour u d).card/(n:ℝ)^δ) b ε u d l a ≤ (10:ℝ)^(-100:ℤ))
    (hw : ∀ g : Fin t → Equiv.Perm (Fin n), (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w), 0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible P ⟨g,x,g₁,g₂⟩ hn (β*log n) v ∧
        Cover P (broad P ⟨g,x,g₁,g₂⟩ v) (β*log n))
    (G : Finset (PromoMoment.Aux (colour u d) (Fin D) X t w m))
    (hG : G = (draws P).filter ((actual P).Good len a (colour u d).card b
      (β*log n) (allowance U P.N ε m h l) ε (Equiv.refl _)))
    (ready : G.Nonempty) :
    1000 / C₁ ≤ (Babai.Law.uniform ready).prob (fun y => ((colour u d).card:ℝ) ≤
      (PromoCert.certified P (1/(n:ℝ)^α) (1/Real.exp (t*(β*log n))) ((n:ℝ)^(2*α+0.000005)) y).card * C₁) := by
  have hf : 1 ≤ (colour u d).card := card_pos.mpr (nonempty_coe_sort.mp inferInstance)
  have hp := room.pos
  have hR : 1 < (n:ℝ)^α := Real.one_lt_rpow room.one hα
  have hK : 0 < exp (t * (β * log n)) := exp_pos _
  have hk0 : t=0 → exp (t * (β * log n)) = 1 := by intro h; simp [h]
  have hΔ : (0:ℝ) ≤ (colour u d).card/(n:ℝ)^δ := by positivity
  have hpairs := PromoPairs.all_pairs P hσ hτ hN peak hn cut hΔ
    (zero_lt_one.trans hR) hK hk0 stable
  have hk : exp (t * (β * log n)) = (n:ℝ)^((t:ℝ)*β) := by
    rw [rpow_def_of_pos hp]
    congr 1
    ring
  have sub : G ⊆ draws P := by rw [hG]; exact filter_subset _ _
  refine PromoBudget.often P _ _ (by positivity) ready sub hf
    (p:=(10:ℝ)^(-40:ℤ)*(colour u d).card) ?_ hpairs ?_
  · rw [hG]
    apply PromoCombine.combine
    intro g hg
    obtain ⟨S,hs,hok⟩ := hw g (Fintype.mem_piFinset.mp hg)
    refine ⟨S,hs,fun x hx => PromoCombine.preserve P _ _ _ g x ?_ ?_⟩
    · have tr := sum_le_sum (s:=univ) fun v _ =>
        PromoTrue.truth_count P (broad P ⟨g,x,1,1⟩ v) (hok x hx 1 1 v).2
          hσ hτ hN he (stable _) hB hne hn hR
          (by rw [log_rpow hp]; exact hlen)
          (by rw [log_rpow hp]; exact hsize) himages
      rw [sum_const, card_univ, nsmul_eq_mul] at tr
      refine le_trans ?_ tr
      change _ ≤ (Fintype.card (Shifts t D):ℝ) *
        ((10:ℝ)^(-24:ℤ) * (colour u d).card * Fintype.card (T P) * Fintype.card (T P))
      unfold PromoCombine.count
      exact le_of_eq (by ring)
    · apply PromoCombine.rejects
      intro y hy y' hy'
      let Z : Original u d t w := ⟨g,x,y,y'⟩
      by_cases hl : 0 < l
      · exact PromoBad.fraction P Z hσ hτ peak hn cut hΔ
          (fun v => stable (broad P Z v)) len hh hl ha hN hc hB hy hy' b hε hU htail
          (fun v => (hok x hx y y' v).1) (herr hl)
      · have zl : l=0 := by omega
        have hg (z : Short t D m X) :
            (actual P).Good len a (colour u d).card b (β*log n)
              (allowance U P.N ε m h l) ε (Equiv.refl _)
              (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2) :=
          Training.full_pass P len zl (Training.full_allowance hε len zl) hε.le _ hy hy'
        rw [filter_false_of_mem (fun z _ h => h (hg z)),card_empty,Nat.cast_zero]
        positivity
  · rw [hk]
    exact PeakRatio.ratio room divs hf maxF ht hz hb

#print axioms success

end Six.PeakFinal
end
end

