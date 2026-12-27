import FixedOpening

/-! The opening estimate at radius n^2.22. -/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.NinePages

theorem early : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(11/100:ℝ) ≤ volume S ((n:ℝ)^(222/100:ℝ)) →
    diam S ≤ (n:ℝ)^5 := FixedOpening.early

end Diameter250.Faster.Independent.NinePages
end
