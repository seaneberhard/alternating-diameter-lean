import Reduction.OverlapSquare
import Reduction.OverlapHarmonic

/-!
Both estimates use the same overlap bound. On the light side few shared labels
leave the harmonic saving intact, and many shared labels pay for themselves.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h q k : ℕ} {T : Type} {D : Finset T} {B : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U : ℝ} {u : Tuples n q → ℝ}

theorem heavy_moment (hn : 1 ≤ n) (hU : 0 ≤ U) (joint : Joint ρ E P U)
    (win : Window μ P q J) (le : h ≤ 2*q) (x : Tuples n h) (off : Apart P x) :
    ρ.mean (fun t => energy (corr μ (E t) (mark x))) ≤ U * (J * (slots n h)⁻¹) := by
  have pos (v w : A n) : 0 ≤ pairing (mark x v) (mark x w) := by
    rw [mark_pair]
    exact bit_pos _
  refine (corr_square μ joint (mark x) pos).trans (mul_le_mul_of_nonneg_left ?_ hU)
  apply μ.cap
  intro w _
  refine le_trans ?_ (win le x off w)
  apply μ.mono
  intro v _
  rw [mark_pair]
  apply mul_le_mul_of_nonneg_right _ (bit_pos _)
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

private lemma no_suffix (win : Window μ P q J) (w : A n) :
    μ.mean (fun v => wt P (64/100) v w) ≤ J := by
  let x : Tuples n 0 := Fin.castLEEmb (Nat.zero_le n)
  have off : Apart P x := fun _ j => Fin.elim0 j
  have same (v : A n) : v⁻¹ • x = w⁻¹ • x := Function.Embedding.ext fun i => Fin.elim0 i
  simpa only [fun v => bit_yes (same v),mul_one,slots,Nat.descFactorial_zero,Nat.cast_one,inv_one]
    using win (Nat.zero_le (2*q)) x off w

private lemma split_hits (hn : 1 ≤ n) (v w : A n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    wt P (53/100) v w * a ≤
      (n:ℝ)^((53/100:ℝ)*q) * a + (n:ℝ)^(-(11/100:ℝ)*q) * wt P (64/100) v w := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  unfold wt
  rcases le_total (hits P v w) q with small | large
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le one
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) (by norm_num))) ha
  refine le_add_of_nonneg_of_le (by positivity) ((mul_le_of_le_one_right (by positivity) ha').trans ?_)
  rw [← rpow_add (zero_lt_one.trans_le one)]
  exact rpow_le_rpow_of_exponent_le one (by
    linarith only [show (q:ℝ) ≤ hits P v w from Nat.cast_le.mpr large])

theorem light_moment (hn : 1 ≤ n) (hU : 0 ≤ U) (joint : Joint ρ E P U)
    (win : Window μ P q J) (hk : k+2 ≤ n) (large : 2*k ≤ n) (hq : 2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hu : Harmonic u) (norm : energy u ≤ 1) :
    ρ.mean (fun t => energy (corr μ (E t) (fun v => squareVec (moved u v)))) ≤
      U * ((n:ℝ)^((53/100:ℝ)*q) * (patternLoss q * (slots n q)⁻¹) +
        (n:ℝ)^(-(11/100:ℝ)*q)*J) := by
  have pos (v w : A n) : 0 ≤ pairing (squareVec (moved u v)) (squareVec (moved u w)) := by
    rw [square_pair]
    exact sq_nonneg _
  have bound (v : A n) : energy (moved u v) ≤ 1 := (energy_action u v).trans_le norm
  refine (corr_square μ joint (fun v => squareVec (moved u v)) pos).trans
    (mul_le_mul_of_nonneg_left ?_ hU)
  apply μ.cap
  intro w _
  simp_rw [square_pair]
  have small (v : A n) : pairing (moved u v) (moved u w) ^ 2 ≤ 1 :=
    (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (bound v)).trans (bound w))
  refine le_trans (μ.mono (fun v _ => split_hits (P:=P) (q:=q) hn v w (sq_nonneg _) (small v))) ?_
  rw [μ.mean_add,μ.scale,μ.scale]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (harmonic_bound hk large hq hm hu norm w) (by positivity))
    (mul_le_mul_of_nonneg_left (no_suffix win w) (by positivity))

end Babai.Alt.Overlap
end
