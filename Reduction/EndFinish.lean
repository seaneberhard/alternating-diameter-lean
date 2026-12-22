import Reduction.EndVolume
import Reduction.Terminal

/-! The original opening law remains available at the final radius. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Endgame
open Overlap
variable {n k K m : ℕ} {S : Finset (A n)} {g : A n} {R r C D δ : ℝ}

theorem after_opening :
    ∃ (a : ℝ) (N : ℕ), ∀ n ≥ N, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ →
        ∀ R ≥ (1:ℝ), Level S R (start n) → diam S ≤ (n:ℝ)^a*R := by
  obtain ⟨δ,b,N,hd,hb,hb0,vol⟩ := prop15_1_volume
  obtain ⟨M,finish⟩ := volume_exit δ hd hb
  obtain ⟨J,ready⟩ := eventually_large
  refine ⟨Finish.exponent (Finish.expense δ)+b,max J (max N M),?_⟩
  intro n large S gen R hr level
  obtain ⟨j,h⟩ := max_le_iff.mp large
  obtain ⟨p,q⟩ := max_le_iff.mp h
  have hn := ready n j
  have up : R ≤ (n:ℝ)^b*R :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_rpow hn.one.le hb0)
  rw [rpow_add hn.pos,mul_assoc]
  exact finish n q S gen _ (hr.trans up) (level.radius up) (vol n p S gen R hr level)

end Babai.Alt.Endgame
end
