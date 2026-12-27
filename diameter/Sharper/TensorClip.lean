import Coordinates
import TensorFaces

/-!
In the fixed-degree induction apply `clip_loss` to the unit slow vector and
the mixing law from degree p.  Each retained face has squared mass at most
τ by `clip_marginal`.  In particular τ = 2 / |Tuples n p| costs at most
30 (p+1) times the mean squared defect, with no error from a union over
individual tuples.  The bound uses no inverse-law hypothesis.
-/
noncomputable section
open Finset
open Babai.Alt hiding face
namespace Diameter250.Faster.Independent.TensorClip
open Core Coord TensorFaces
variable {n p : ℕ} {B : Finset (A n)} {τ : ℝ}

/-- Simultaneous deletion never puts more mass on a face than deleting
that face alone. -/
theorem clip_marginal (f : Tuples n (p+1) → ℝ) (hτ : 0 ≤ τ)
    (c : Option (Fin p)) (y : Tuples n p) :
    FixedMass.marginal (face c) (clip f τ) y ≤ τ := by
  classical
  refine le_trans ?_ (FixedMass.cut_bound (face c) f hτ y)
  unfold FixedMass.marginal
  apply sum_le_sum
  intro t _
  by_cases h : face c t = y
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hx : ∃ d, face d t ∈ FixedMass.heavy (face d) f τ
    · simp only [clip, ite_eq_left hx]
      rw [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · have hc : face c t ∉ FixedMass.heavy (face c) f τ := fun hh => hx ⟨c,hh⟩
      simp only [clip, FixedMass.cut, ite_eq_right hc, ite_eq_right hx, le_refl]
  · rw [ite_eq_right h, ite_eq_right h]

lemma clip_union (f : Tuples n (p+1) → ℝ) (τ : ℝ) :
    Babai.energy (f - clip f τ) ≤
      ∑ c : Option (Fin p), FixedMass.loss (face c) f τ := by
  classical
  unfold Babai.energy FixedMass.loss
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [Pi.sub_apply]
  by_cases hx : ∃ c, face c t ∈ FixedMass.heavy (face c) f τ
  · simp only [clip, ite_eq_left hx, sub_zero]
    obtain ⟨c,hc⟩ := hx
    refine le_trans ?_ (single_le_sum
      (f := fun d : Option (Fin p) => (FixedMass.cut (face d) f τ t - f t)^2)
      (fun _ _ => sq_nonneg _) (mem_univ c))
    simp [FixedMass.cut, hc]
  · simp only [clip, ite_eq_right hx, sub_self]
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _

private lemma face_loss (μ : Babai.Law B) (f : Tuples n (p+1) → ℝ)
    (hf : Babai.energy f = 1) (hm : μ.Mixes (Tuples n p) (1/100))
    (hτ : 2/(Fintype.card (Tuples n p):ℝ) ≤ τ) (c : Option (Fin p)) :
    FixedMass.loss (face c) f τ ≤ 30 * μ.mean (dev f) := by
  classical
  let H := FixedMass.heavy (face c) f τ
  have ht (t : Tuples n (p+1)) (y : Tuples n p) :
      μ.prob (fun g => face c (liftAct g t) = y) ≤ (2/3)*τ := by
    have hh := (abs_le.mp (Babai.Law.mixes_iff.mp hm (face c t) y)).2
    have he : μ.prob (fun g => face c (liftAct g t) = y) =
        μ.mean (fun g => if g • face c t = y then 1 else 0) := by
      unfold Babai.Law.prob
      apply congrArg μ.mean
      funext g
      change Babai.bit (face c (g • t) = y) = _
      rw [face_smul]
      by_cases h : g • face c t = y <;> simp [h]
    rw [he]
    have hi : 0 ≤ (Fintype.card (Tuples n p) : ℝ)⁻¹ := by positivity
    rw [div_eq_mul_inv] at hτ
    refine le_trans (sub_le_iff_le_add.mp hh) ?_
    linarith! only [hi, hτ]
  have hu (t : Tuples n (p+1)) :
      μ.prob (fun g => face c (liftAct g t) ∈ H) ≤ (H.card:ℝ) * ((2/3)*τ) :=
    μ.union_bound H (fun y g => face c (liftAct g t) = y)
      (fun _ _ hg => ⟨_,hg,rfl⟩) (fun y _ => ht t y)
  have hex : FixedMass.exposure μ liftAct (face c) f τ ≤
      (2/3) * FixedMass.loss (face c) f τ + 0 := by
    calc
      _ ≤ ∑ t, f t ^ 2 * ((H.card:ℝ) * ((2/3)*τ)) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hu t) (sq_nonneg _)
      _ = (2/3) * ((H.card:ℝ) * τ) := by
        rw [← sum_mul, ← Babai.energy, hf]
        ring
      _ ≤ _ := by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (FixedMass.count_heavy (face c) f τ) (by norm_num)
  have hl := FixedMass.loss_of_exposure μ liftAct (face c) f hex
  rw [mul_zero, zero_add] at hl
  exact hl

theorem clip_loss (μ : Babai.Law B) (f : Tuples n (p+1) → ℝ)
    (hf : Babai.energy f = 1) (hm : μ.Mixes (Tuples n p) (precision n p))
    (_hpn : p+2 ≤ n) (hp : 2 ≤ p) (hn : 100 ≤ n)
    (hτ : 2/(Fintype.card (Tuples n p):ℝ) ≤ τ) :
    Babai.energy (f - clip f τ) ≤ 30 * ((p:ℝ)+1) * μ.mean (dev f) := by
  have hm' := hm.weaken (precision_small hn (by omega : 1 ≤ p))
  calc
    _ ≤ ∑ c : Option (Fin p), FixedMass.loss (face c) f τ := clip_union f τ
    _ ≤ ∑ _c : Option (Fin p), 30 * μ.mean (dev f) :=
      sum_le_sum fun c _ => face_loss μ f hf hm' hτ c
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

end Diameter250.Faster.Independent.TensorClip
end
