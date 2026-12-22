import Reduction.Clipping

/-! Weak cubic tails and concentration of the clipped density, §3.
The tail integral is evaluated by finite summation over successive values.
-/

noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Slot

variable {X : Type} {U : Finset X} (μ : Law U) (f : X → ℝ)

private lemma cubic_step {a b M : ℝ} (ha : 0 < a) (hab : a < b) (hm : 0 ≤ M) :
    2 * (b-a) * (M / b^3) + M / b^2 ≤ M / a^2 := by
  have hb := ha.trans hab
  field_simp
  linarith only [mul_nonneg (mul_nonneg hm (sq_nonneg (b-a))) (show 0 ≤ b+2*a by positivity)]

/-- The weak cubic tail controls twice the discarded mean, with exact constant. -/
theorem cubicExcess {M T : ℝ} (hm : 0 ≤ M) (ht : 0 < T)
    (tail : ∀ u : ℝ, 0 < u → u^3 * μ.prob (fun x => u ≤ f x) ≤ M) :
    2 * μ.mean (fun x => f x - min T (f x)) ≤ M / T^2 := by
  classical
  let above (a : ℝ) := U.filter fun x => a < f x
  suffices h : ∀ N : ℕ, ∀ a : ℝ, 0 < a → (above a).card = N →
      2 * μ.mean (fun x => f x - min a (f x)) ≤ M / a^2 from h _ T ht rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a ha hn
    by_cases ne : (above a).Nonempty
    · obtain ⟨y, hy, hymin⟩ := exists_min_image (above a) f ne
      let b := f y
      have ab : a < b := (mem_filter.mp hy).2
      have hb := ha.trans ab
      have lt : (above b).card < N := by
        rw [← hn]
        refine card_lt_card ⟨?_,?_⟩
        · intro x hx
          obtain ⟨hu, hbx⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hu, ab.trans hbx⟩
        · intro sub
          exact (lt_irrefl b) (mem_filter.mp (sub hy)).2
      have e : μ.mean (fun x => f x - min a (f x)) =
          (b-a) * μ.prob (fun x => b ≤ f x) + μ.mean (fun x => f x - min b (f x)) := by
        rw [Law.prob, ← μ.scale, ← μ.mean_add]
        apply μ.congr
        intro x hx
        by_cases h : a < f x
        · have hbx : b ≤ f x := hymin x (mem_filter.mpr ⟨hx,h⟩)
          rw [bit_yes hbx, min_eq_left h.le, min_eq_left hbx]
          ring
        · have xle := le_of_not_gt h
          rw [bit_no (xle.trans_lt ab).not_ge, min_eq_right xle, min_eq_right (xle.trans ab.le)]
          ring
      have p : μ.prob (fun x => b ≤ f x) ≤ M / b^3 :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact tail b hb)
      rw [e, mul_add, ←mul_assoc]
      exact (add_le_add (mul_le_mul_of_nonneg_left p
        (mul_nonneg (by norm_num) (sub_nonneg.mpr ab.le))) (ih _ lt b hb rfl)).trans
        (cubic_step ha ab hm)
    · have z : μ.mean (fun x => f x - min a (f x)) ≤ 0 := by
        apply μ.cap
        intro x hx
        have h : f x ≤ a := le_of_not_gt fun hx' => ne ⟨x, mem_filter.mpr ⟨hx,hx'⟩⟩
        rw [min_eq_right h, sub_self]
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) z).trans (by positivity)

/-- Clipping costs the standard deviation times the cutoff, plus twice the discarded mass. -/
theorem clippedL1 {T M s : ℝ} (ht : 0 < T) (hm : 0 ≤ M) (hs : 0 ≤ s)
    (tail : ∀ u : ℝ, 0 < u → u^3 * μ.prob (fun x => u ≤ f x) ≤ M)
    (variance : μ.mean (fun x => (clip T (f x) - μ.mean (fun y => clip T (f y)))^2) ≤ s^2) :
    deviation μ f ≤ T*s + M/T^2 := by
  let g (x : X) := clip T (f x)
  let z (x : X) := f x - min T (f x)
  have hsplit (x : X) : f x = T*g x + z x := by
    unfold g z clip
    rw [mul_min_of_nonneg _ _ ht.le, mul_one, mul_div_cancel₀ _ ht.ne']
    ring
  have hmean : μ.mean f = T * μ.mean g + μ.mean z := by
    rw [← μ.scale, ← μ.mean_add]
    exact μ.congr fun x _ => hsplit x
  have nz (x : X) : 0 ≤ z x := sub_nonneg.mpr (min_le_right _ _)
  have mz := μ.lower z 0 (fun x _ => nz x)
  have hd : deviation μ g ≤ s := by
    apply le_of_sq_le_sq _ hs
    refine (Slot.square μ (fun x => |g x - μ.mean g|)).trans ?_
    simpa only [sq_abs] using (show μ.mean (fun x => (g x - μ.mean g)^2) ≤ s^2 from variance)
  have hpt (x : X) : |f x - μ.mean f| ≤ T*|g x - μ.mean g| + z x + μ.mean z := by
    have p := mul_le_mul_of_nonneg_left (le_abs_self (g x - μ.mean g)) ht.le
    have q := mul_le_mul_of_nonneg_left (neg_le_abs (g x - μ.mean g)) ht.le
    apply abs_le.mpr
    constructor <;> linarith only [p,q,hsplit x,hmean,nz x,mz]
  unfold deviation
  refine (μ.mono (fun x _ => hpt x)).trans ?_
  rw [μ.mean_add, μ.mean_add, μ.scale, μ.const]
  have ht' : 2 * μ.mean z ≤ M / T^2 := cubicExcess μ f hm ht tail
  unfold deviation at hd
  linarith only [ht',mul_le_mul_of_nonneg_left hd ht.le]

private lemma truncatePrice {H : ℝ} (hh : 10000 ≤ H) :
    exp (10*H) * exp (-50*H) + (10:ℝ)^30 / exp (10*H)^2 ≤ exp (-19*H) := by
  have big : 1+(10:ℝ)^30 ≤ exp H := by
    have h : (1001:ℝ) ≤ exp 1000 := by linarith only [add_one_le_exp 1000]
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1001) h 10
    rw [← exp_nat_mul] at w
    exact le_trans (by norm_num : 1+(10:ℝ)^30 ≤ 1001^10)
      (w.trans (exp_le_exp.mpr (by norm_num; linarith only [hh])))
  rw [← exp_add, sq, ← exp_add, div_eq_mul_inv, ← exp_neg]
  have p := mul_le_mul_of_nonneg_right big (exp_pos (-(10*H+10*H))).le
  rw [add_mul,one_mul,← exp_add] at p
  refine le_trans (add_le_add_left (exp_le_exp.mpr
    (show 10*H + -50*H ≤ -(10*H+10*H) by linarith only [hh])) _) ?_
  exact p.trans_eq (congrArg exp (by ring))

/-- The constants of §3, with no moment assumption beyond the weak tail bound. -/
theorem weakCubicL1 {H : ℝ} (hh : 10000 ≤ H) (mean : μ.mean f = 1)
    (tail : ∀ u : ℝ, 0 < u → u^3 * μ.prob (fun x => u ≤ f x) ≤ (10:ℝ)^30)
    (variance : μ.mean (fun x => (clip (exp (10*H)) (f x) -
      μ.mean (fun y => clip (exp (10*H)) (f y)))^2) ≤ exp (-100*H)) :
    μ.mean (fun x => |f x - 1|) ≤ exp (-19*H) := by
  have h := clippedL1 μ f (exp_pos (10*H)) (by norm_num : (0:ℝ) ≤ 10^30)
    (exp_pos (-50*H)).le tail (by
      rw [sq, ← exp_add, show -50*H + -50*H = -100*H by ring]
      exact variance)
  unfold deviation at h
  rw [mean] at h
  exact h.trans (truncatePrice hh)

/-- Apply the variance criterion to the clipped smooth density.
The law may in particular be uniform on the injective lists. -/
theorem smoothWeakCubicL1 {n t : ℕ} {S : Finset (A n)} {r ε H : ℝ}
    {D : Finset (Listing n t)} (ν : Law D) {F : Listing n t → ℝ}
    (hh : 10000 ≤ H) (he : 0 ≤ ε) (hsmall : ε ≤ exp (-200*H))
    (smooth : Smooth S r ε F) (mean : ν.mean F = 1)
    (tail : ∀ u : ℝ, 0 < u → u^3 * ν.prob (fun x => u ≤ F x) ≤ (10:ℝ)^30)
    (vary : ∀ g : Listing n t → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      Stable S r (exp (-200*H)) g →
      ν.mean (fun x => (g x - ν.mean g)^2) ≤ exp (-100*H)) :
    ν.mean (fun x => |F x - 1|) ≤ exp (-19*H) := by
  apply weakCubicL1 ν F hh mean tail
  have ht := exp_pos (10*H)
  exact vary _ (fun x => clip_unit ht (smooth.pos x)) (fun w hw x =>
    (smooth.stable ht he w hw x).trans hsmall)

end Babai.Alt.Reading
end
