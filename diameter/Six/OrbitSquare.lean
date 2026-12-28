import Six.OrbitAverage
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Averaging over squared block permutations

Spectral reduction of paper.tex lines 467–479. The projection argument
uses GroupDiameter/Halves.lean at af8021f with the unequal exponents
255 and 256. All eigenspaces are counted with their true dimension.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Matrix UnitaryRep
open Six.OrbitAverage
open scoped ComplexOrder

namespace Six.OrbitSquare

variable {n t h s m b ℓ : ℕ}

def Character (d : Draw t ℓ h s m b) : Prop :=
  ∀ {r : ℕ} (V : UnitaryRep (Perm (Fin ℓ)) (Fin r)),
    (r:ℝ)^(255/256:ℝ) ≤ d.law.ex fun z =>
      (unif (Perm (Fin h))).ex fun ξ => (V.character ((d.g z ξ)^2)).re

theorem concave {ι : Type*} (I : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, f i)^(255/256:ℝ) ≤ ∑ i ∈ I, f i^(255/256:ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by norm_num : (255/256:ℝ) ≠ 0)]
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have h := fun j (hj : j ∈ I) => hf j (mem_insert_of_mem hj)
    exact (Real.rpow_add_le_add_rpow (hf i (mem_insert_self _ _)) (sum_nonneg h)
      (by norm_num) (by norm_num)).trans (add_le_add le_rfl (ih h))

private theorem factor {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (x^256 * r) ^ (255/256:ℝ) = x^255 * (r:ℝ)^(255/256:ℝ) := by
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hx]
  norm_num

theorem power {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι ℂ}
    (R : UnitaryRep (Perm (Fin ℓ)) ι) (pd : Y.PosSemidef)
    (comm : ∀ τ, Y * R τ = R τ * Y)
    (d : Draw t ℓ h s m b) (hc : Character d) :
    (Y^256).trace.re ^ (255/256:ℝ) ≤ d.law.ex fun z =>
      (unif (Perm (Fin h))).ex fun ξ => (Y^255 * R ((d.g z ξ)^2)).trace.re := by
  let spectrum := univ.image pd.1.eigenvalues
  let P (β : ℝ) := cfc (fun x => if x = β then 1 else 0) Y
  have hP (β) : IsStarProjection (P β) := pd.1.isProjection_cfc (· = β)
  choose V hV using fun β => exists_subrepresentation R (hP β) fun τ =>
    pd.1.commute_cfc (comm τ) _
  have spectral (k : ℕ) : Y ^ k = ∑ β ∈ spectrum, β ^ k • P β :=
    (pd.1.cfc_pow_id k).symm.trans (pd.1.cfc_eq_sum_projections _)
  have nonneg : ∀ β ∈ spectrum, 0 ≤ β := forall_mem_image.2 fun i _ => pd.eigenvalues_nonneg i
  have twisted (τ) : (Y^255 * R τ).trace.re =
      ∑ β ∈ spectrum, β^255 * ((V β).character τ).re := by
    rw [spectral]
    simp [sum_mul, trace_sum, hV, -Complex.ofReal_pow]
  have tr : (Y^256).trace.re = ∑ β ∈ spectrum, β^256 * (P β).rank := by
    rw [spectral]
    simp [trace_sum,(hP _).trace_eq_rank, -Complex.ofReal_pow]
  rw [tr]
  simp only [twisted, Law.ex_sum, Law.ex_const_mul]
  refine (concave _ _ (fun β hβ => by have := nonneg β hβ; positivity)).trans ?_
  refine sum_le_sum fun β hβ => ?_
  rw [factor (nonneg β hβ)]
  exact mul_le_mul_of_nonneg_left (hc (V β)) (pow_nonneg (nonneg β hβ) _)

theorem square (d : Draw t ℓ h s m b) (hc : Character d)
    (Y : Law (Perm (Fin n))) (pd : PositiveDefinite Y) :
    fixedTuples ℓ (Y^256) ≤ (d.mean (Y^255))^(256/255:ℝ) := by
  have lhs : 0 ≤ fixedTuples ℓ (Y^256) := (Y^256).ex_nonneg _ (fun _ => Nat.cast_nonneg _)
  have h : fixedTuples ℓ (Y^256) ^ (255/256:ℝ) ≤ d.mean (Y^255) := by
    have X := power (reorder n ℓ) (pd (tuples n ℓ)) (transform_mul_reorder (ν:=Y)) d hc
    rw [← map_pow] at X
    simp only [← map_pow, ← twistedTrace_eq_trace] at X
    rw [fixedTuples_eq_tr]
    exact X
  have H := Real.rpow_le_rpow (by positivity) h (by norm_num : 0 ≤ (256/255:ℝ))
  rwa [← Real.rpow_mul lhs,show (255/256:ℝ)*(256/255)=1 by norm_num,Real.rpow_one] at H

end Six.OrbitSquare
