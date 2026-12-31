import Formation.Step11

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CostTrainTail.lean -/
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
end

section
/- Six/PromoPairRatio.lean -/
/-!
# Discarding oversized lists

Paper.tex 3030–3040. Compare the finite pair estimate with the pruning
threshold, including the case of no wide tests at the full shift interval.
The divisor estimate is supplied separately, uniformly for d ≤ n.
-/

namespace Six.PromoPairRatio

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
    (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ)) :
    ∃ f : ℝ, f ≤ 0.524 ∧ (n : ℝ)^f = F := by
  have hf : 0 < (F : ℝ) := Nat.cast_pos.mpr hF
  refine ⟨log F / log n, ?_, ?_⟩
  · rw [div_le_iff₀ hn.plus, ← log_rpow hn.pos]
    exact log_le_log hf hmax
  · rw [rpow_def_of_pos hn.pos, mul_div_cancel₀ _ hn.plus.ne', exp_log hf]

/-- For a positive number of wide tests this uses the saving 0.00005 of
line 3037. The zero-test column has exactly the boundary contribution
3 F R², which the same estimate covers. -/
lemma boundary (hn : Room n) (hF : 1 ≤ F)
    (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (hz : t = 0 → δ = 1) (hb : 0 < t → β = CostTrainTail.beta δ t) :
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
    refine (PromoShift.false_power hn.one.le hf ht δ α β ?_).trans ?_
    · rw [hb ht, CostTrainTail.beta, ite_eq_right ht.ne']
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
          (by positivity)) (by positivity)


/-- The upper bound required by `PromoBudget.often` with true-hit
fraction 10⁻⁴⁰ and list-width exponent 2α + 0.000005. -/
theorem ratio (hn : Room n)
    (hd : (d.divisors.card : ℝ) ≤ (n : ℝ) ^ (0.000001 : ℝ))
    (hF : 1 ≤ F) (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (ht : t ≤ 23) (hz : t = 0 → δ = 1)
    (hb : 0 < t → β = CostTrainTail.beta δ t) :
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
end Six.PromoPairRatio

#print axioms Six.PromoPairRatio.ratio
end

section
/- Six/PromoBad.lean -/
/-! Exceptional draws for fixed words and wide data, paper.tex lines 3050–3058
and 3076. The full shift space is available when every shift is eligible. -/

noncomputable section
namespace Six.PromoBad

open Finset Real PromoAverage PromoHistories PromoRetention PromoCross PromoKernel
open PromoMass PromoSuccess CyclePredict
open scoped Classical

variable {n d t m w D s h k a : ℕ} {X : Type} [Fintype X]

/-- Recover the rejected fraction from the estimate for the retained set. -/
theorem discarded (hn : 0 < D) (f : Short t D m X → Prop) {δ : ℝ}
    (h : avg (fun v i j => ((univ.filter (fun x => ¬ f (v,i,j,x))).card : ℝ)) ≤
      Fintype.card (TwoLists m X) * δ) :
    ((univ.filter fun z => ¬ f z).card : ℝ) ≤ δ * Fintype.card (Short t D m X) := by
  have keep := retain hn f h
  have split : ((univ.filter f).card : ℝ) + ((univ.filter fun z => ¬ f z).card : ℝ) =
      Fintype.card (Short t D m X) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) f).trans card_univ
  linarith only [keep, split]

variable {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)] [DecidableEq X] [Nonempty X]
variable (P : Setup u d X D s t w h m) (Z : Original u d t w)

/-- For each eligible unshifted dataset, the rejected draws occupy at
most ten to the minus one hundred of the shifts and the two training lists. -/
theorem fraction
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card : ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U V ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → Fin n,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (hS : ∀ v, eligible P Z hn V v)
    (herror : error P.N Δ b ε u d k a ≤ (10 : ℝ)^(-100 : ℤ)) :
    ((univ.filter fun z : Short t D m X =>
      ¬ (actual P).Good len a (colour u d).card b V (allowance U P.N ε m h k) ε
        (Equiv.refl _) (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)).card : ℝ) ≤
      (10 : ℝ)^(-100 : ℤ) * Fintype.card (Short t D m X) := by
  have hb := bad_average P Z hσ hτ peak hn hcut hΔ stable len hh hk ha hN hc hB hg hg'
    b hε hU himages univ (fun v _ => hS v)
  simp only [mem_univ, ite_true] at hb
  refine discarded hn (fun z : Short t D m X =>
    (actual P).Good len a (colour u d).card b V (allowance U P.N ε m h k) ε
      (Equiv.refl _) (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)) ?_
  exact hb.trans (mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg _))

#print axioms fraction

end Six.PromoBad
end
end

section
/- Six/PromoReindex.lean -/
/-! Two ways of counting the auxiliary draws in paper.tex 3028–3040
and 3050–3076. One exposes the wide histories and then two independent
narrow tests. The other fixes both words before comparing all shifts. -/

noncomputable section
namespace Six.PromoReindex
open scoped Classical
open Finset CyclePredict PromoMass PromoTrials PromoAverage PromoHistories
open PromoRetention PromoMoment PromoCross

variable {n d D s t w h m : ℕ} {X : Type} {u : Equiv.Perm (Fin n)}
variable (P : Setup u d X D s t w h m)

abbrev WideSet := Fintype.piFinset (fun _ : Fin t => P.B)

abbrev T := Fin D × P.B × (Fin m → X)

private def regroup :
    Shifts t D × T P × T P ≃ P.B × P.B × Short t D m X where
  toFun
    | (v,(i,y,a),(j,y',b)) => (y,y',v,i,j,a,b)
  invFun
    | (y,y',v,i,j,a,b) => (v,(i,y,a),(j,y',b))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem block_card :
    Fintype.card (Shifts t D) * Fintype.card (T P) * Fintype.card (T P) =
      P.B.card * P.B.card * Fintype.card (Short t D m X) := by
  have he := Fintype.card_congr (regroup P)
  simpa only [Fintype.card_prod, Fintype.card_coe, mul_assoc] using he

theorem card :
    (draws P).card = (WideSet P).card * Fintype.card (Lists u d t w) *
      Fintype.card (Shifts t D) * Fintype.card (T P) * Fintype.card (T P) := by
  rw [draws, card_image_of_injective _ (PromoMass.injective P)]
  rw [tuples, card_product, card_product, card_product, card_univ, Fintype.card_prod]
  change ((WideSet P).card * (P.B.card * P.B.card)) *
    (Fintype.card (Lists u d t w) * Fintype.card (Short t D m X)) = _
  rw [mul_assoc (_ * _ * _), mul_assoc (_ * _), ← mul_assoc (Fintype.card (Shifts t D)),
    block_card]
  ring

variable (f : Aux (colour u d) (Fin D) X t w m → ℝ)

/-- Expose the two narrow words first, leaving the wide histories fixed. -/
theorem per_block (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w) :
    (∑ v : Shifts t D, ∑ p : T P, ∑ q : T P,
      f (broad P ⟨g,x,1,1⟩ v, (p.1,p.2.1.val,p.2.2), (q.1,q.2.1.val,q.2.2))) =
    ∑ y ∈ P.B, ∑ y' ∈ P.B, ∑ z : Short t D m X,
      f (draw (fixed P ⟨g,x,y,y'⟩ z.1 z.2.1 z.2.2.1) z.2.2.2) := by
  let F := fun (y y' : Equiv.Perm (Fin n)) (z : Short t D m X) =>
    f (draw (fixed P ⟨g,x,y,y'⟩ z.1 z.2.1 z.2.2.1) z.2.2.2)
  have he := Equiv.sum_comp (regroup P) (fun q => F q.1.val q.2.1.val q.2.2)
  rw [Fintype.sum_prod_type (α₁ := Shifts t D), Fintype.sum_prod_type (α₁ := P.B)] at he
  simp_rw [Fintype.sum_prod_type (α₁ := T P) (α₂ := T P),
    Fintype.sum_prod_type (α₁ := P.B) (α₂ := Short t D m X)] at he
  refine he.trans ?_
  rw [← sum_coe_sort P.B]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_coe_sort P.B]

/-- Reindex the actual finite set of draws with no multiplicity, so the
identity applies to every statistic of the retained or abandoned draws. -/
theorem reindex :
    (∑ y ∈ draws P, f y) =
    ∑ g ∈ WideSet P, ∑ x : Lists u d t w, ∑ v : Shifts t D, ∑ p : T P, ∑ q : T P,
      f (broad P ⟨g,x,1,1⟩ v, (p.1,p.2.1.val,p.2.2), (q.1,q.2.1.val,q.2.2)) := by
  rw [draws, sum_image (PromoMass.injective P).injOn, tuples, sum_product, sum_product]
  simp_rw [per_block P f]
  refine sum_congr rfl fun g _ => ?_
  simp_rw [sum_product, Fintype.sum_prod_type (α₁ := Lists u d t w) (α₂ := Short t D m X)]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  rfl

#print axioms reindex
end Six.PromoReindex
end
end

section
/- Six/PromoCombine.lean -/
/-! Simultaneous lower bound after discarding failed tests, paper.tex
3023–3028 and 3050–3076. -/

noncomputable section
namespace Six.PromoCombine
open Finset Real PromoMass PromoBudget PromoHistories PromoTrials PromoMoment PromoReindex
open PromoAverage PromoRecovery CyclePredict PromoRetention
open scoped Classical

variable {n s t w h m d D : ℕ} {X : Type} [Fintype X]
  {u : Equiv.Perm (Fin n)} (P : Setup u d X D s t w h m)
  (f : Aux (colour u d) (Fin D) X t w m → ℝ)

abbrev Pred (_P : Setup u d X D s t w h m) := Aux (colour u d) (Fin D) X t w m → Prop

def block (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w) :=
  ∑ v : Shifts t D, ∑ p : T P, ∑ q : T P,
    f (broad P ⟨g,x,1,1⟩ v, (p.1,p.2.1.val,p.2.2), (q.1,q.2.1.val,q.2.2))

abbrev count : ℝ :=
  (Fintype.card (Shifts t D):ℝ) * Fintype.card (T P) * Fintype.card (T P)

theorem rejects (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w) (good : Pred P)
    (hbad : ∀ y ∈ P.B, ∀ y' ∈ P.B,
      ((univ.filter fun z : Short t D m X => ¬ good
        (draw (fixed P ⟨g,x,y,y'⟩ z.1 z.2.1 z.2.2.1) z.2.2.2)).card : ℝ) ≤
      (10:ℝ)^(-100:ℤ) * Fintype.card (Short t D m X)) :
    block P (fun z => if ¬ good z then 1 else 0) g x ≤ (10:ℝ)^(-100:ℤ) * count P := by
  rw [block, per_block P (fun z => if ¬ good z then 1 else 0)]
  calc
    _ ≤ ∑ _ ∈ P.B, ∑ _ ∈ P.B, (10:ℝ)^(-100:ℤ) * Fintype.card (Short t D m X) := by
      refine sum_le_sum fun y hy => sum_le_sum fun y' hy' => ?_
      simpa only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
        hbad y hy y' hy'
    _ = _ := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,count, ← Nat.cast_mul,← Nat.cast_mul,
        block_card,Nat.cast_mul,Nat.cast_mul]
      ring

omit [Fintype X] in
lemma bounded (A B : ℝ) (z : Aux (colour u d) (Fin D) X t w m) :
    truth P A B z ≤ (colour u d).card := by
  unfold truth
  exact Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_coe _))

lemma preserve (A B : ℝ) (good : Pred P)
    (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w)
    (tr : (10:ℝ)^(-24:ℤ) * (colour u d).card * count P ≤ block P (truth P A B) g x)
    (bad : block P (fun z => if ¬ good z then 1 else 0) g x ≤ (10:ℝ)^(-100:ℤ) * count P) :
    (10:ℝ)^(-25:ℤ) * (colour u d).card * count P ≤
      block P (fun z => if good z then truth P A B z else 0) g x := by
  have hd : block P (truth P A B) g x ≤
      block P (fun z => if good z then truth P A B z else 0) g x +
      (colour u d).card * block P (fun z => if ¬ good z then 1 else 0) g x := by
    have e (z) : truth P A B z ≤ (if good z then truth P A B z else 0) +
        (colour u d).card * (if ¬ good z then 1 else 0) := by
      by_cases hz : good z
      · simp [hz]
      · simpa [hz] using bounded P A B z
    simp only [block,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => e _
  norm_num at tr bad hd ⊢
  linarith only [tr,hd,mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α:=ℝ) (colour u d).card),
    show 0 ≤ ((colour u d).card:ℝ) * count P by unfold count; positivity]

theorem combine (A B : ℝ) (good : Pred P)
    (h : ∀ g ∈ WideSet P, ∃ S : Finset (Lists u d t w),
      0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, (10:ℝ)^(-25:ℤ) * (colour u d).card * count P ≤
        block P (fun z => if good z then truth P A B z else 0) g x) :
    (10:ℝ)^(-40:ℤ) * (colour u d).card * (draws P).card ≤
      ∑ z ∈ (draws P).filter good, truth P A B z := by
  let a := (10:ℝ)^(-25:ℤ) * (colour u d).card * count P
  let b := (10:ℝ)^(-40:ℤ) * (colour u d).card * count P
  have ha : 0 ≤ a := by unfold a count; positivity
  have hb : b ≤ 0.00002 * a := by
    unfold a b
    norm_num
    linarith only [show 0 ≤ ((colour u d).card:ℝ) * count P by unfold count; positivity]
  rw [sum_filter,reindex P]
  calc
    _ = ∑ _g ∈ WideSet P, Fintype.card (Lists u d t w) * b := by
      rw [sum_const,nsmul_eq_mul,PromoReindex.card]
      simp only [b,count,Nat.cast_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨S,hs,he⟩ := h g hg
      calc
        _ ≤ Fintype.card (Lists u d t w) * (0.00002 * a) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ S.card * a := by
          rw [← mul_assoc,mul_comm _ (0.00002:ℝ)]
          exact mul_le_mul_of_nonneg_right hs ha
        _ = ∑ _x ∈ S, a := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
            dsimp only; unfold truth; split <;> positivity))

#print axioms combine

end Six.PromoCombine
end
end

section
/- Six/PromoHit.lean -/
/-! A fresh test rank and all preceding training ranks are drawn uniformly
from the selected cycles. The decoder continues to use the entire alphabet
as in paper.tex 3028. -/

noncomputable section
namespace Six.PromoHit
open Finset Real PromoInsert PromoTrials

variable {α β X : Type*} {m : ℕ} [Fintype α] [DecidableEq α]

private def rankWeight [Fintype X] (f : X ↪ α) (b : α) : ℝ :=
  if b ∈ univ.map f then (Fintype.card X : ℝ)⁻¹ else 0

private theorem mass [Fintype X] [Nonempty X] (f : X ↪ α) :
    ∑ b, rankWeight f b = 1 := by
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  simp only [rankWeight, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    card_map, card_univ, mul_inv_cancel₀ hx.ne']

private theorem ranks [Fintype X] (f : X ↪ α) (P : (Fin m → α) → Prop)
    [DecidablePred P] :
    (∑ a, if P a then (∏ j, rankWeight f (a j)) else 0) =
      (∑ z : Fin m → X, if P (f ∘ z) then (1:ℝ) else 0) / (Fintype.card X : ℝ)^m := by
  let lift : (Fin m → X) ↪ (Fin m → α) :=
    ⟨fun z => f ∘ z, fun _ _ h => funext fun j => f.injective (congrFun h j)⟩
  have hf (x : X) : rankWeight f (f x) = (Fintype.card X : ℝ)⁻¹ :=
    ite_eq_left (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
  have off (a : Fin m → α) (_ : a ∈ univ) (ha : a ∉ univ.map lift) :
      (if P a then (∏ j, rankWeight f (a j)) else 0) = 0 := by
    have hb : ∃ j, a j ∉ univ.map f := by
      by_contra! h
      have hall (j : Fin m) : ∃ x, f x = a j := by
        obtain ⟨x, _, hx⟩ := mem_map.mp (h j)
        exact ⟨x, hx⟩
      choose z hz using hall
      exact ha (mem_map.mpr ⟨z, mem_univ _, funext hz⟩)
    obtain ⟨j,hj⟩ := hb
    split
    · exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
    · rfl
  rw [← sum_subset (subset_univ _) off, sum_map, sum_div]
  refine sum_congr rfl fun z _ => ?_
  change (if P (f ∘ z) then (∏ j, rankWeight f (f (z j))) else 0) = _
  simp only [hf, prod_const, card_univ, Fintype.card_fin, inv_pow]
  split <;> simp

omit [DecidableEq α] [Fintype α] in
private theorem snoc_map (f : X ↪ α) (x : X) (y : Fin m → X) :
    f ∘ Fin.snocEquiv (fun _ : Fin (m+1) => X) (x,y) =
    Fin.snocEquiv (fun _ : Fin (m+1) => α) (f x, f ∘ y) := by
  funext j
  change f (Fin.snoc (α:=fun _ : Fin (m+1) => X) y x j) =
    Fin.snoc (α:=fun _ : Fin (m+1) => α) (f ∘ y) (f x) j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

variable [Nonempty α] [DecidableEq β]

/-- Count successful unshifted queries before either narrow shift is exposed. -/
theorem hit (e : α ↪ β) (B : Finset (Equiv.Perm β)) (hB : ∀ g ∈ B, g.symm ∈ B)
    {g : Equiv.Perm β} (hg : g ∈ B) (f : X ↪ α) [Fintype X] [Nonempty X]
    {N K U : ℝ} (hN : 1 < N) (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(m+1:ℕ) : ℝ))
    (hsize : 100000 / (N-1) ≤ log K)
    (hU : ∀ y : Fin (m+1) → β, log (imagesIn e B y).card ≤ U) :
    0.00009 * Fintype.card X * Fintype.card (Fin m → X) ≤
      ∑ x : X, ∑ y : Fin m → X,
        if 1/K ≤ lastScore e B N g (f ∘ y) (f x) then (1:ℝ) else 0 := by
  have hn (b : α) : 0 ≤ rankWeight f b := by
    unfold rankWeight
    split <;> positivity
  have hs := narrow_success e B hB hg (Fin.last m) hn (mass f) hN hK hlength hsize hU
  rw [ranks f, le_div_iff₀ (by positivity),
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m+1) => X)), Fintype.sum_prod_type] at hs
  simp only [snoc_map, accepted, mem_filter, mem_univ, true_and] at hs
  simp only [snoc_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact le_trans (le_of_eq (by ring)) hs

#print axioms hit

end Six.PromoHit
end
end

section
/- Six/PromoTrue.lean -/
/-!
Truth count conditional on fixed wide data, paper.tex 3023–3028.
The unshifted probability averages over the word and the training ranks.
Shift invariance of the selected cycles permits a change of training ranks
for each individual shift. Independence then gives a square.
-/
noncomputable section

namespace Six.PromoTrue

open Real Finset CyclePredict PromoDecoder PromoRecovery PromoCert PromoBudget
open PromoHistories PromoSelector PromoStrong PromoTrials PromoAverage PromoDistribution
open PromoInsert

set_option maxHeartbeats 350000

variable {n d D t w s h m : ℕ} {X : Type} {u : Equiv.Perm (Fin n)}
variable (P : Setup u d X D s t w h m)
variable (A : Wide (colour u d) (Fin n) (Fin D) t w)

abbrev Base := ↥P.B × (Fin m → X)
abbrev Narrow := Fin D × Base P

abbrev narrowTest (a : Narrow P) : Test X (Fin n) (Fin D) m :=
  (a.1,a.2.1.val,a.2.2)

abbrev pairedDraw (a b : Narrow P) : Draw (colour u d) (Fin n) (Fin D) X t w m :=
  (A, narrowTest P a, narrowTest P b)

def indicator (R : ℝ) (x : colour u d) (a : Base P) : ℝ :=
  if 1 / R ≤ lastScore P.e P.B P.N a.1.val (P.select A ∘ a.2) x then 1 else 0

def pass (R : ℝ) (x : colour u d) (a : Narrow P) : ℝ :=
  if 1 / R ≤ checkTest P
    (encodeTest P.e P.σ (Equiv.refl _) (P.select A) (narrowTest P a)) x x.val then 1 else 0

variable [Fintype X]

/-- Probability of unshifted narrow success, extended by zero away from the colour. -/
def prob (R : ℝ) (z : Fin n) : ℝ :=
  if hz : z ∈ colour u d then
    (∑ a : Base P, indicator P A R ⟨z,hz⟩ a) / Fintype.card (Base P)
  else 0

lemma prob_eq (R : ℝ) (x : colour u d) :
    prob P A R x.val = (∑ a : Base P, indicator P A R x a) / Fintype.card (Base P) := by
  simp only [prob, x.property, dite_true]

lemma prob_nonneg (R : ℝ) (z : Fin n) : 0 ≤ prob P A R z := by
  unfold prob
  split
  · exact div_nonneg (sum_nonneg fun _ _ => by unfold indicator; split <;> norm_num)
      (Nat.cast_nonneg _)
  · exact le_rfl

variable [Nonempty X]

lemma prob_le (hb : P.B.Nonempty) (R : ℝ) (z : Fin n) : prob P A R z ≤ 1 := by
  let _ : Nonempty ↥P.B := hb.to_subtype
  unfold prob
  split
  · rw [div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _a : Base P, (1:ℝ) := by
        apply sum_le_sum
        intro a _
        unfold indicator
        split <;> norm_num
      _ = _ := by simp
  · exact zero_le_one

variable [Nonempty (colour u d)]

/-- Average the insertion estimate over all narrow words. -/
theorem prob_mean (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hb : P.B.Nonempty)
    {R U : ℝ} (hR : 1 < R)
    (hlength : U / (0.9999 * log R) ≤ (↑(m+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log R)
    (himages : ∀ y : Fin (m+1) → Fin n, log (imagesIn P.e P.B y).card ≤ U) :
    0.00009 * Fintype.card X ≤ ∑ x : X, prob P A R (P.select A x) := by
  let _ : Nonempty ↥P.B := hb.to_subtype
  simp only [prob_eq, ← sum_div]
  rw [le_div_iff₀ (by positivity)]
  unfold Base
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [sum_comm]
  calc
    _ = ∑ _g : ↥P.B, 0.00009 * (Fintype.card X : ℝ) * Fintype.card (Fin m → X) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun g _ =>
      PromoHit.hit P.e P.B hB g.property (P.select A) hN hR hlength hsize himages

omit [Fintype X] [Nonempty X] [Nonempty (colour u d)] in
lemma score_shifted (hσ : ∀ i, P.σ i = u ^ i.val) (he : ∀ x, P.e x = x.val)
    (i : Fin D) (a : Base P) (z : colour u d) :
    checkTest P (encodeTest P.e P.σ (Equiv.refl _) (P.select A) (narrowTest P (i,a))) z z.val =
      lastScore P.e P.B P.N a.1.val ((P.τ i) ∘ (P.select A ∘ a.2)) (P.τ i z) := by
  let x := (P.τ i) ∘ (P.select A ∘ a.2)
  let rows := fun j : Fin m =>
    let y := record (P.select A) P.e (a.2 j)
    (y,y)
  have hr (j : Fin m) (_ : j.val < m) :
      (rows j).1 = ((P.τ i).symm (x j), P.e ((P.τ i).symm (x j))) := by
    simp [rows, x, record]
  change query P.e P.B P.N Prod.fst (P.τ i) (a.1.val ∘ P.σ i) (m, rows) (z,z.val) = _
  rw [← he z, hσ, previous_eq P.e P.B P.N P.τ (restrict P hσ) a.1.val x le_rfl
    Prod.fst rows i hr, shifted, query_back]
  have eq : shiftLetter (P.τ i) (u ^ i.val) (z,P.e z) =
      (P.τ i z,P.e (P.τ i z)) := by rw [← restrict P hσ]; rfl
  rw [eq]
  rfl



omit [Nonempty X] [Nonempty (colour u d)] in
lemma sum_pass_fixed (hσ : ∀ i, P.σ i = u ^ i.val) (he : ∀ x, P.e x = x.val)
    (stable : ∀ i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (R : ℝ) (z : colour u d) (i : Fin D) :
    (∑ a : Base P, pass P A R z (i,a)) =
      ∑ a : Base P, indicator P A R (P.τ i z) a := by
  choose f hf using stable i
  have hi : Function.Injective f := by
    intro x y hxy
    apply (P.select A).injective
    apply (P.τ i).injective
    rw [← hf, ← hf, hxy]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  let E : Equiv.Perm (Base P) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) e)
  refine Eq.trans ?_ (Equiv.sum_comp E (indicator P A R (P.τ i z)))
  refine sum_congr rfl fun a _ => ?_
  have hlist : P.select A ∘ (E a).2 = (P.τ i) ∘ (P.select A ∘ a.2) :=
    funext fun j => hf (a.2 j)
  rw [pass, score_shifted P A hσ he, indicator, hlist]
  rfl

omit [Nonempty (colour u d)] in
lemma sum_pass (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (he : ∀ x, P.e x = x.val)
    (stable : ∀ i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (hb : P.B.Nonempty) (hn : 0 < D) (R : ℝ) (z : colour u d) :
    (∑ a : Narrow P, pass P A R z a) =
      PromoCycles.shifted u D (prob P A R) z.val * Fintype.card (Narrow P) := by
  let _ : Nonempty ↥P.B := hb.to_subtype
  have hc : 0 < (Fintype.card (Base P) : ℝ) := by positivity
  have hd : 0 < (D : ℝ) := by positivity
  have step (i : Fin D) :
      (∑ a : Base P, pass P A R z (i,a)) =
        prob P A R ((⇑u)^[i.val] z.val) * Fintype.card (Base P) := by
    rw [sum_pass_fixed P A hσ he stable, ← Equiv.Perm.coe_pow, ← hτ i z,
      prob_eq, div_mul_cancel₀ _ hc.ne']
  rw [Fintype.sum_prod_type]
  simp_rw [step]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun j => prob P A R ((⇑u)^[j] z.val)),
    PromoCycles.shifted, show Fintype.card (Narrow P) = D * Fintype.card (Base P) by
      rw [Fintype.card_prod, Fintype.card_fin], Nat.cast_mul,
    ← mul_assoc, div_mul_cancel₀ _ hd.ne']

omit [Fintype X] [Nonempty X] in
lemma wide_cut (hN : 1 < P.N) (he : ∀ x, P.e x = x.val)
    (V : ℝ) (z : colour u d) (x y : Narrow P) :
    (1 / exp (t * V) ≤ ∏ i, checkTest P ((P.code (Equiv.refl _) (pairedDraw P A x y)).1 i)
       z z.val) ↔ loss P A z ≤ t * V := by
  have hp : 0 < ∏ i, before P A z i :=
    prod_pos fun _ _ => query_pos _ _ hN _ _ _ _ _
  have eq (i) : checkTest P ((P.code (Equiv.refl _) (pairedDraw P A x y)).1 i)
      z z.val = before P A z i := by
    rw [← he z]
    rfl
  simp_rw [eq]
  rw [← log_le_log_iff (by positivity) hp, one_div, log_inv, log_exp, loss]
  constructor <;> intro h <;> linarith only [h]

omit [Fintype X] [Nonempty X] in
lemma truth_expand (hN : 1 < P.N) (he : ∀ x, P.e x = x.val)
    (V R : ℝ) (x y : Narrow P) :
    truth P (1 / R) (1 / exp (t * V)) (pairedDraw P A x y) =
      ∑ z : colour u d, if loss P A z ≤ t * V then
        pass P A R z x * pass P A R z y else 0 := by
  rw [truth, PromoFalse.certified, Finset.card_filter]
  rw [Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let test (a : Narrow P) := (1 / R ≤ checkTest P
    (encodeTest P.e P.σ (Equiv.refl _) (P.select A) (narrowTest P a)) z z.val)
  have iff₁ : z.val ∈ lists P (1 / R) (1 / exp (t * V)) (pairedDraw P A x y) z ↔
      test x ∧ test y ∧ loss P A z ≤ t * V := by
    classical
    rw [lists, answers, mem_filter, and_iff_right (mem_univ _), permitted, wide_cut P A hN he]
    rfl
  rw [if_congr iff₁ rfl rfl]
  change (if test x ∧ test y ∧ loss P A z ≤ t * V then (1:ℝ) else 0) =
    if loss P A z ≤ t * V then
      (if test x then (1:ℝ) else 0) * (if test y then (1:ℝ) else 0) else 0
  by_cases hx : test x <;> by_cases hy : test y <;> simp [hx,hy]












/-- The two narrow draws are independent, conditional on the wide data. -/
lemma square_sum {T I : Type*} [Fintype T] [Fintype I]
    (test : I → T → ℝ) (good : I → Prop) [DecidablePred good] :
    (∑ x : T, ∑ y : T, ∑ i : I, if good i then test i x * test i y else 0) =
      ∑ i : I, if good i then (∑ x : T, test i x)^2 else 0 := by
  simp_rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset I))]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : good i
  · simp only [hi, ite_true, ← mul_sum, ← sum_mul, sq]
  · simp [hi]

/-- Line 3028, averaged on the actual pool of two narrow shifts, words and lists. -/
theorem truth_count {V R U : ℝ} (hcover : Cover P A V)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (he : ∀ x, P.e x = x.val)
    (stable : ∀ i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hb : P.B.Nonempty) (hn : 0 < D)
    (hR : 1 < R)
    (hlength : U / (0.9999 * log R) ≤ (↑(m+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log R)
    (himages : ∀ y : Fin (m+1) → Fin n, log (imagesIn P.e P.B y).card ≤ U) :
    (10:ℝ)^(-24:ℤ) * (colour u d).card * Fintype.card (Narrow P) * Fintype.card (Narrow P) ≤
      ∑ x : Narrow P, ∑ y : Narrow P,
        truth P (1 / R) (1 / exp (t * V)) (pairedDraw P A x y) := by
  have hc := hcover (prob P A R) (prob_nonneg P A R) (prob_le P A hb R)
    (prob_mean P A hN hB hb hR hlength hsize himages)
  simp_rw [truth_expand P A hN he]
  rw [square_sum (pass P A R) (fun z => loss P A z ≤ t * V)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [sum_pass P A hσ hτ he stable hb hn]
  split
  · exact le_of_eq (by ring)
  · simp

#print axioms truth_count

end Six.PromoTrue
end
end

section
/- Six/TrainingRetained.lean -/
/-! Retaining the actual samples on the selected wide fibres, including a
zero-length tail, short-conjugates.tex lines 3050–3076. -/
noncomputable section
namespace Six.Training
open Real Finset CyclePredict PromoHistories PromoTrials PromoMass PromoRetention
open PromoStrong PromoSuccess PromoKernel PromoSplit PromoRecovery
open scoped Classical

variable {n d s D t w m h l a : ℕ} {X : Type} [Fintype X]

/-- When the entire word is given by its initial letters the decoder has
neither loss sums nor normalisers to pay for. -/
theorem full_pass {α β θ : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (P : Plan α β θ X s t w h m) (len : h+l=m) (hl : l=0)
    {K J F b v : ℝ} (hK : 0 < K) (hJ : 0 ≤ J)
    (z : Draw α β θ X t w m) (hg : z.2.1.2.1 ∈ P.B) (hg' : z.2.2.2.1 ∈ P.B) :
    (actual P).Good len a F b v K J (Equiv.refl β) z := by
  have he : PromoDiagonal.rounds h m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  refine ⟨hg,hg',?_,?_,?_⟩
  · simp [PromoCross.failed,he,not_le.mpr hK]
  · simp [PromoCross.failed,he,not_le.mpr hK]
  · simp [PromoTraining.Decoder.passes,he,hl,hJ]

theorem full_allowance {U N ε : ℝ} (hε : 0 < ε) (len : h+l=m) (hl : l=0) :
    0 < allowance U N ε m h l := by
  have : m = h := by omega
  rw [allowance,this,hl]
  by_cases hh : h=0
  · simp [hh,hε]
  · simp [div_self (by positivity : (h:ℝ) ≠ 0),hε]

variable {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)] [Nonempty X]

/-- The selector must supply the wide mean bound and jointly cover
the true answers for every admissible tuple of test words. -/
def Coverage (P : Setup u d X D s t w h m) (hn : 0 < D) (V : ℝ) : Prop :=
  ∀ g : Fin t → Equiv.Perm (Fin n), (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w), 0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible P ⟨g,x,g₁,g₂⟩ hn V v ∧
        Cover P (broad P ⟨g,x,g₁,g₂⟩ v) V

set_option maxHeartbeats 280000 in
theorem retention [DecidableEq X] (P : Setup u d X D s t w h m)
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card:ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (len : h+l=m) (hh : 0 < h) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    {U V ε b : ℝ} (hε : 0 < ε) (hU : 0 ≤ U)
    (images : ∀ {k : ℕ} (y : Fin k → Fin n), log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (ok : Coverage P hn V)
    (herr : error P.N Δ b ε u d l a ≤ (10:ℝ)^(-100:ℤ)) :
    (10:ℝ)^(-100:ℤ) * (draws P).card ≤
      (((draws P).filter ((actual P).Good len a (colour u d).card b V
        (allowance U P.N ε m h l) ε (Equiv.refl _))).card:ℝ) := by
  apply draws_fraction P len
  intro g hg hg₁ hg₂
  by_cases hl : l=0
  · have all : univ.filter (success P len a b V (allowance U P.N ε m h l) ε g) =
        (univ : Finset (Bundle u d t w D m X)) := by
      apply filter_true_of_mem
      intro z _
      exact full_pass P len hl (full_allowance hε len hl) hε.le (pack P g z) hg₁ hg₂
    rw [all,card_univ]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  obtain ⟨S,hs,ok⟩ := ok g.1 hg
  have herr' : (10:ℝ)^(-100:ℤ) ≤ 0.00002 * (1-error P.N Δ b ε u d l a) :=
    le_trans (by norm_num : (10:ℝ)^(-100:ℤ) ≤ 0.00002 * (1-(10:ℝ)^(-100:ℤ)))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left herr _) (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_right herr' (by positivity))
    (portion (success P len a b V (allowance U P.N ε m h l) ε g) S
      (sub_nonneg.mpr (herr.trans (by norm_num))) hs (fun x hx => retain hn _ ?_))
  let Z : Original u d t w := ⟨g.1,x,g.2.1,g.2.2⟩
  have hbad := bad_average P Z hσ hτ peak hn hcut hΔ
    (fun v => stable (broad P Z v)) len hh (Nat.pos_of_ne_zero hl)
    ha hN hc hB hg₁ hg₂ b hε hU (fun _ _ => images)
    univ (fun v _ => (ok x hx g.2.1 g.2.2 v).1)
  simp only [mem_univ, ite_true] at hbad
  exact hbad

end Six.Training
#print axioms Six.Training.retention
end
end

section
/- Six/PromoFinal.lean -/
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

namespace Six.PromoFinal
set_option maxHeartbeats 300000

variable {n s t w h m d D l a : ℕ} {X : Type}
  {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)] [Fintype X] [DecidableEq X] [Nonempty X]
  (P : Setup u d X D s t w h m)

theorem success (room : Room n) (peak : Peak u d)
    (divs : (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.000001:ℝ))
    (maxF : ((colour u d).card:ℝ) ≤ (n:ℝ)^(0.524:ℝ))
    (ht : t ≤ 23) {α β δ : ℝ} (hz : t=0 → δ=1)
    (hb : 0<t → β=CostTrainTail.beta δ t)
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
    exact PromoPairRatio.ratio room divs hf maxF ht hz hb

#print axioms success

end Six.PromoFinal
end
end
