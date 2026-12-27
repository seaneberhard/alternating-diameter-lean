import PowerBase

/-! Dirichlet forms and positivity for the three short walks. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerMix
open BuildWalk PowerBase

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

private theorem corr_one (f : X → ℝ) : corr f f (1 : G) = Babai.energy f := by
  simp only [corr, one_smul, Babai.energy, sq]

private theorem D_step (μ : Law G) (f : X → ℝ) : D (step μ) f = D μ f / 2 := by
  have invcorr : (μ.ex fun g => corr f f g⁻¹) = μ.ex (corr f f) :=
    μ.ex_congr (corr_inv f f)
  unfold D
  rw [step_ex, moving_ex, corr_one, invcorr]
  ring

theorem D_M (ζ τ : Law G) (f : X → ℝ) :
    D (M ζ τ) f = (D ζ f + D τ f) / 4 := by
  unfold D M
  rw [half_ex, Law.ex_pure, corr_one, half_ex]
  ring

theorem D_W₀ (b V : Law G) (f : X → ℝ) :
    D (W₀ b V) f = (D b f + D V f) / 4 := by
  rw [W₀, D_step]
  unfold D
  rw [half_ex]
  ring

theorem D_W₁ (b V : Law G) (f : X → ℝ) :
    D (W₁ b V) f = D (conv b V) f / 2 :=
  D_step (conv b V) f

theorem M_symm {ζ τ : Law G} (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ) :
    PowerBase.Symm (M ζ τ) := by
  intro f
  simp only [M, half_ex, Law.ex_pure, inv_one, hζ f, hτ f]

theorem M_pos (ζ τ : Law G) (f : X → ℝ) :
    0 ≤ (M ζ τ).ex (corr f f) := by
  rw [M, half_ex, Law.ex_pure, corr_one]
  apply div_nonneg _ (by norm_num)
  have lower (g : G) : 0 ≤ Babai.energy f + corr f f g := by
    have norm : ∑ x, f (g • x)^2 = Babai.energy f :=
      Equiv.sum_comp (MulAction.toPerm g) (fun x => f x ^ 2)
    have h : 0 ≤ ∑ x, ((f (g • x))^2 + (f x)^2 + 2 * (f x * f (g • x))) := by
      apply sum_nonneg
      intro x _
      nlinarith only [sq_nonneg (f x + f (g • x))]
    rw [sum_add_distrib, sum_add_distrib, norm, ← mul_sum] at h
    unfold Babai.energy corr
    unfold Babai.energy at h
    linarith only [h]
  have h := (half ζ τ).ex_nonneg (fun g => Babai.energy f + corr f f g) lower
  rw [Law.ex_add, Law.ex_const] at h
  exact h

end Diameter250.Faster.Independent.PowerMix
end
