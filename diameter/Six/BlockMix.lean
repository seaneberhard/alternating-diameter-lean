import Six.AltReturn
import Six.WalkCondition
import GroupDiameter.Tuples
import Mathlib.Algebra.Order.Star.Real

/-! Transfer the Gram walks of paper.tex 2799–2803 and 2833–2842 to
the tuple-mixing and regular-walk conventions used by the return bound. -/
namespace Six.BlockMix
open GroupDiameter Babai.Alt Six.WalkCondition Six.OnAlt Six.TraceRegular
open scoped Matrix
noncomputable section

variable {G : Type} [Group G] [Fintype G]

theorem mass_symmetrize (ν : Law G) : (symmetrize ν).mass = gram ν.mass := by
  funext h
  change (ν.bind (fun g => ν.map (fun u => g⁻¹ * u))).mass h = _
  rw [Law.mass_bind, ν.ex_eq_sum_mass]
  refine Finset.sum_congr rfl fun g _ => congrArg (ν.mass g * ·) ?_
  rw [Law.mass_map, Law.mass]
  simp only [inv_mul_eq_iff_eq_mul]

theorem symmetrize_of_gram {μ : Law G} {ν : G → ℝ} (hν : IsLaw ν) (hμ : μ.mass = gram ν) :
    μ = symmetrize (Law.ofMass ν hν.1 hν.2) := by
  apply Law.ext_mass
  intro g
  rw [mass_symmetrize, hμ]
  simp only [gram, Law.mass_ofMass]

theorem K_gram (ν : G → ℝ) : K (gram ν) = (K ν)ᴴ * K ν := by
  ext i j
  rw [K_apply, gram, Matrix.mul_apply]
  refine (Fintype.sum_equiv (Equiv.mulRight i⁻¹) _ _ (fun k => ?_)).symm
  simp [Matrix.conjTranspose_apply, K_apply, mul_assoc]

theorem K_posSemidef {μ : Law G} {ν : G → ℝ} (hμ : μ.mass = gram ν) :
    (K μ.mass).PosSemidef := by
  rw [hμ, K_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

variable {n t : ℕ}

theorem extend_symmetrize (μ : Law (A n)) :
    extend (symmetrize μ) = symmetrize (extend μ) := rfl

theorem tuple_trace (μ : Law (A n)) (t : ℕ) :
    fixedTuples t (extend μ) = fixedTrace (Tuple n t) μ.mass := by
  unfold fixedTuples extend fixedTrace
  rw [Law.ex_map, μ.ex_eq_sum_mass]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  rw [← Finset.sum_boole]
  rfl

theorem of_gram {μ : Law (A n)} {ν : A n → ℝ} (ht : t ≤ n) (hν : IsLaw ν)
    (hμ : μ.mass = gram ν) (htrace : fixedTrace (Tuple n t) μ.mass ≤ 3/2) :
    Mixes (extend μ) t ∧ PositiveDefinite (extend μ) ∧ (K μ.mass).PosSemidef := by
  let ξ := Law.ofMass ν hν.1 hν.2
  have he : extend μ = symmetrize (extend ξ) :=
    (congrArg extend (symmetrize_of_gram hν hμ)).trans (extend_symmetrize _)
  refine ⟨⟨ht, ?_⟩, he.symm ▸ positiveDefinite_symmetrize _, K_posSemidef hμ⟩
  have hcol : collisions t (extend ξ) ≤ 2 := by
    rw [collisions_eq_fixedTuples, ← he, tuple_trace]
    exact htrace.trans (by norm_num)
  rw [he]
  exact collisions_mul_le_min.trans (min_le_of_right_le hcol)

end

end Six.BlockMix
