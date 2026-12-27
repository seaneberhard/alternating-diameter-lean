import PowerWalk
import PowerMix
import PowerDom

/-! Both comparisons use the energy of the same short walk M. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerPrice
open PowerBase PowerMix

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {ζ τ b : Law G} {K H T : ℕ} {c : ℝ}

theorem M_support {S : Finset G} {R : ℝ}
    (sζ : ζ.support ⊆ ball S R) (sτ : τ.support ⊆ ball S R) :
    (M ζ τ).support ⊆ ball S R := by
  classical
  refine BuildWalk.half_support ?_ (BuildWalk.half_support sζ sτ)
  intro g hg
  rw [Law.mem_support, Law.mass_pure] at hg
  by_cases e : 1 = g
  · exact e ▸ one_ball S R
  simp [e] at hg

theorem pair_gap (hτ : Gap τ X (1/(128*(H:ℝ)))) :
    Gap (M ζ τ) X (1/(512*(H:ℝ))) := by
  intro f hf
  rw [D_M]
  have e : 1/(512*(H:ℝ)) = (1/(128*(H:ℝ)))/4 := by
    rw [div_div, show (512:ℝ) * H = 128 * (H:ℝ) * 4 by ring]
  rw [e]
  linarith only [hτ f hf, D_nonneg ζ f]

theorem D_b_le (hζ : PowerBase.Symm ζ)
    (hb : ∀ g, b.mass g ≤ 2 * (walk ζ K).mass g) (f : X → ℝ) :
    D b f ≤ 8 * (K:ℝ) * D (M ζ τ) f := by
  rw [D_M]
  linarith only [PowerDom.D_dom hb f, PowerWalk.D_walk_le ζ hζ K f,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (D_nonneg τ f)]

theorem fixed_cmp (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : ∀ g, b.mass g ≤ 2 * (walk ζ K).mass g) (T : ℕ) (f : X → ℝ) :
    D (W₀ b (walk (M ζ τ) T)) f ≤ (8 * (K:ℝ) + T) * D (M ζ τ) f / 4 := by
  rw [D_W₀]
  linarith only [D_b_le (τ := τ) hζ hb f,
    PowerWalk.D_walk_le _ (M_symm hζ hτ) T f]

theorem growing_cmp (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : ∀ g, b.mass g ≤ 2 * (walk ζ K).mass g) (T : ℕ) (f : X → ℝ) :
    D (W₁ b (walk (M ζ τ) T)) f ≤ (8 * (K:ℝ) + T) * D (M ζ τ) f := by
  rw [D_W₁]
  linarith only [PowerDom.D_conv_le b (walk (M ζ τ) T) f,
    D_b_le (τ := τ) hζ hb f, PowerWalk.D_walk_le _ (M_symm hζ hτ) T f]

theorem fixed_gap (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : ∀ g, b.mass g ≤ 2 * (walk ζ K).mass g) (hp : 0 < K)
    (h : Gap (W₀ b (walk (M ζ τ) T)) X c) :
    Gap (M ζ τ) X (4*c/(8*(K:ℝ)+T)) := by
  intro f hf
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [h f hf, fixed_cmp hζ hτ hb T f]

theorem growing_gap (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : ∀ g, b.mass g ≤ 2 * (walk ζ K).mass g) (hp : 0 < K)
    (h : Gap (W₁ b (walk (M ζ τ) T)) X c) :
    Gap (M ζ τ) X (c/(8*(K:ℝ)+T)) := by
  intro f hf
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [h f hf, growing_cmp hζ hτ hb T f]

end Diameter250.Faster.Independent.PowerPrice
end
