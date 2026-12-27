import OpenCore

/-!
For the fixed-degree argument apply `lower` to the array obtained after
trimming and to h = b'⁻¹ b on a nontrivial restriction fibre.  The array
uses the uniform distribution of input tuples and counting measure on the
output.  The conversion to the counting measure in `Covariance` is exact.
In particular the bound is uniform over h, including h chosen from the grid.
-/

noncomputable section
open Finset Babai.Alt Equiv Classical
namespace Diameter250.Faster.Independent.PairScore
open Diameter250.Faster.Independent.Core
variable {n : ℕ} {P : Type} [Fintype P] [NeZero n] {B : Finset (A n)} {μ : Babai.Law B}

private def raw (X : Arr P n) : Fin n → Input P n → ℝ := fun i z => X z i

private def relabel (g : A n) : Perm (Input P n) :=
  Equiv.arrowCongr (Equiv.refl P) g.val

private lemma raw_mass (X : Arr P n) :
    Covariance.mass (raw X) = (Fintype.card (Input P n) : ℝ) * mass X := by
  unfold Covariance.mass raw mass
  rw [← sum_eq_card_mul_ex_unif, sum_comm]

private lemma raw_centre (X : Arr P n) :
    Covariance.constantMass (raw X) = (Fintype.card (Input P n) : ℝ) * centre X := by
  unfold Covariance.constantMass raw centre
  rw [← sum_eq_card_mul_ex_unif, Finset.sum_div]

private lemma raw_err (μ : Babai.Law B) (X : Arr P n) :
    μ.mean (fun g => Covariance.error (raw X)
      (Covariance.relabel (raw X) g.val (relabel g))) =
      (Fintype.card (Input P n) : ℝ) * μ.mean (err X) := by
  rw [← μ.scale]
  apply μ.congr
  intro g _
  rw [Covariance.error, err, Core.dist, ← sum_eq_card_mul_ex_unif, sum_comm]
  rfl

private lemma raw_score (X : Arr P n) (h : Perm (Fin n)) :
    (Fintype.card (Input P n) : ℝ) * score X h =
      2 * (Covariance.mass (raw X) - Covariance.test (raw X) h) := by
  rw [← Covariance.edge_test]
  calc
    _ = ∑ i, Covariance.edge (raw X) i (h i) := by
      rw [Core.score, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold Core.edge Covariance.edge raw
      rw [← sum_eq_card_mul_ex_unif]
    _ = _ := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have e : h i = i := by simpa using hi
      simp [e, Covariance.edge]

/-- A bound for all support sizes, with the original relative mixing error. -/
theorem estimate {ε : ℝ} (hn : 2 ≤ n) (mix : μ.Mixes (Tuples n 2) ε)
    (X : Arr P n) {t : ℝ} (ht : 0 < t) (h : Perm (Fin n)) :
    2 * (1 - ε) * (h.support.card * ((mass X - centre X) / (n - 1 : ℝ))) ≤
      score X h + 2 * (t * mass X + μ.mean (err X) / t) := by
  have hc := (abs_le.mp (Covariance.tested_covariance mix hn (raw X) relabel h ht)).1
  have hs := raw_score X h
  rw [raw_mass, raw_centre, raw_err] at hc
  rw [raw_mass] at hs
  have hp : 0 < (Fintype.card (Input P n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc,hs]

/-- Any permutation moving a fifth of the letters has a detectable score
once the array retains nonconstant mass and has sufficiently small error. -/
theorem lower (hn : Room n) (mix : μ.Mixes (Tuples n 2) (precision n 2))
    {X : Arr P n} {m A t : ℝ} (hm : 0 < m) (low : m ≤ mass X - centre X)
    (high : mass X ≤ A) (ht : 0 < t) (h : Perm (Fin n)) (supp : n ≤ 5 * h.support.card) :
    m / 4 ≤ score X h + 2 * (t * A + μ.mean (err X) / t) := by
  have hn' := hn.size
  have hp : 0 < (n : ℝ) - 1 := sub_pos.mpr hn.one
  have hs : (n : ℝ) ≤ 5 * h.support.card := by exact_mod_cast supp
  have hx : m / 5 ≤ h.support.card * ((mass X - centre X) / (n - 1 : ℝ)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    linarith only [hm, mul_le_mul_of_nonneg_right hs hm.le,
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg h.support.card)]
  have he : precision n 2 ≤ 1 / 100 := precision_small (by omega) (by decide)
  have hq := mul_le_mul_of_nonneg_right he ((by positivity : 0 ≤ m / 5).trans hx)
  have hc := estimate (by omega) mix X ht h
  linarith only [hm,hx,hq,hc,mul_le_mul_of_nonneg_left high ht.le]


end Diameter250.Faster.Independent.PairScore
