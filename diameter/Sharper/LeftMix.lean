import OpenCore

/-!
Output marginal in the opening gap argument. Take H = ker X τ and μ
the pair law. Apply the marginal lower bound to the absolute difference
of two output averages, before taking the expectation in the first
letter. In this order no term proportional to precision times the
weight of H remains. The argument also applies to signed arrays.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.LeftMix
open Diameter250.Faster.Independent.Core

variable {n : ℕ} [NeZero n] {B : Finset (A n)} {μ : Babai.Law B}
  {P : Type} [Fintype P] {H : Arr P n}

/-- Every nonnegative test of one output letter receives at least
half its uniform mean under the pair law. -/
theorem one_letter (hn : Room n) (hmix : μ.Mixes (Tuples n 2) (precision n 2))
    (a : Fin n) (f : Fin n → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (unif (Fin n)).ex f ≤ 2 * μ.mean (fun g => f (g.val a)) := by
  let e : Tuples n 1 ≃ Fin n := Equiv.embeddingUnique
  have hprec : precision n 2 ≤ (1 : ℝ) / 2 :=
    (precision_small (by have := hn.size; omega) (by decide : 1 ≤ 2)).trans (by norm_num)
  have m := (marginal hmix (by have := hn.size; omega) (by decide : 1 ≤ 2)).weaken hprec
  have t := (abs_le.mp (m (fun z => f (e z)) (fun _ => hf _) (e.symm a))).1
  have u : Babai.unif (fun z => f (e z)) = (unif (Fin n)).ex f := by
    rw [Babai.unif, Equiv.sum_comp e f, Fintype.card_congr e, ex_unif, inv_mul_eq_div]
  rw [u] at t
  change -(1 / 2 * (unif (Fin n)).ex f) ≤
    μ.mean (fun g => f (g.val a)) - (unif (Fin n)).ex f at t
  linarith only [t]

/-- Commute the uniform draw and the positive linear mean without
converting the latter to a second presentation of the same law. -/
private lemma swap (μ : Babai.Law B) (f : Fin n → A n → ℝ) :
    (unif (Fin n)).ex (fun a => μ.mean (f a)) =
      μ.mean (fun g => (unif (Fin n)).ex fun a => f a g) := by
  simp only [ex_unif, div_eq_inv_mul, μ.scale]
  rw [μ.linear_sum univ f]

theorem mean_deviation (hn : Room n) (hmix : μ.Mixes (Tuples n 2) (precision n 2))
    (f : Fin n → ℝ) :
    (unif (Fin n)).ex (fun a => |f a - (unif (Fin n)).ex f|) ≤
      2 * μ.mean (fun g => (unif (Fin n)).ex fun a => |f a - f (g.val a)|) := by
  have pt (a : Fin n) : |f a - (unif (Fin n)).ex f| ≤
      2 * μ.mean (fun g => |f a - f (g.val a)|) := by
    apply le_trans _ (one_letter hn hmix a (fun b => |f a - f b|) (fun _ => abs_nonneg _))
    have h := (unif (Fin n)).abs_ex_le (fun b => f a - f b)
    rwa [Law.ex_sub, Law.ex_const] at h
  apply ((unif (Fin n)).ex_mono pt).trans_eq
  rw [Law.ex_const_mul, swap μ (fun a g => |f a - f (g.val a)|)]

theorem left_average (H : Arr P n) : (unif (Fin n)).ex (left H) = weight H := by
  have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [ex_unif, Fintype.card_fin, weight, Law.ex_sum _ univ (fun a z => H z a)]
  simp only [left, ← mul_sum, mul_div_cancel_left₀ _ np]

/-- Pull the second array back by the input permutation before taking
absolute values. The factor n in left cancels the uniform letter weight. -/
theorem left_variation (H : Arr P n) (g : A n) :
    (unif (Fin n)).ex (fun a => |left H a - left H (g.val a)|) ≤ variation H g := by
  have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have reindex (a : Fin n) :
      (unif (Input P n)).ex (fun z => shift H g z a) =
      (unif (Input P n)).ex (fun z => H z (g.val a)) :=
    ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) g.val) (fun z => H z (g.val a))
  have diff (a : Fin n) : left H a - left H (g.val a) =
      (n : ℝ) * (unif (Input P n)).ex (fun z => H z a - shift H g z a) := by
    rw [left, left, Law.ex_sub, reindex, mul_sub]
  rw [ex_unif, Fintype.card_fin, variation,
    Law.ex_sum _ univ (fun a z => |H z a - shift H g z a|)]
  simp only [diff, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← mul_sum,
    mul_div_cancel_left₀ _ np]
  exact sum_le_sum fun _ _ => Law.abs_ex_le _ _

theorem left_mix (hn : Room n) (hmix : μ.Mixes (Tuples n 2) (precision n 2)) :
    (unif (Fin n)).ex (fun a => |left H a - weight H|) ≤
      2 * μ.mean (variation H) := by
  rw [← left_average H]
  exact (mean_deviation hn hmix (left H)).trans
    (mul_le_mul_of_nonneg_left (μ.mono fun g _ => left_variation H g) (by norm_num))


end Diameter250.Faster.Independent.LeftMix
end
