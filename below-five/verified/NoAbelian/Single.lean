import NoAbelian.Volume

/-!
# A short seed with commuting conjugates would itself be a failure pair

No condition on the position of the seed inside either of the two
previous normal subgroups is needed.
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


theorem pair :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b g : A n} {X : Finset (Fin n)},
      ShortCycles.Remaining W ξ → Output (motion ξ) X U a b →
      g ∈ Subgroup.closure U → g ≠ 1 → (motion ξ).dist g ≤ (n:ℝ)^(1.092:ℝ) →
      IsMulCommutative (span U g) → Pair U g g := by
  filter_upwards [sizeLarge,familySize,BatchCost.sizes,
    shiftPower (by norm_num : (1.092:ℝ) < 1.11) 6] with n large size h six
  intro k W U ξ a b g X bad out mem ne cost comm
  have cheap : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(1.092:ℝ) :=
    fun _ hu => (out.outside hu).1.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))
  have room : 2*(n:ℝ)^(1.092:ℝ)+4*(n:ℝ)^(1.092:ℝ) ≤ (n:ℝ)^(1.11:ℝ) :=
    by linarith only [six]
  have fixed := fromFixed bad.tests.close cost cheap room
  have many := out.fail.many g mem ne cost
  have ab : Across (span U g) (span U g) :=
    fun _ hx _ hy => Subgroup.mem_centralizer_iff.mp
      (Subgroup.le_centralizer (span U g) hy) _ hx
  have f := makeFamily large (zero_lt_one.trans_le h.one) size ab many many fixed fixed
  exact ⟨ab,f,f⟩

theorem seeds :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b g : A n} {X : Finset (Fin n)},
      ShortCycles.Remaining W ξ → Output (motion ξ) X U a b →
      (motion ξ).dist g ≤ (n:ℝ)^(0.520:ℝ) →
        ∃ Y : Set (A n), span U g = Subgroup.closure Y ∧
          ∀ y ∈ Y, (motion ξ).dist y ≤ (n:ℝ)^(0.521:ℝ) := by
  filter_upwards [normal_price (by norm_num : (0.043:ℝ) ≤ 0.521),BatchCost.sizes] with n price h
  intro k W U ξ a b g X bad out short
  rw [show (0.521:ℝ)-0.001=0.520 by norm_num] at price
  have cheap : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ) :=
    fun _ hu => (out.outside hu).1.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))
  have seed : ∀ u ∈ ({g} : Set (A n)), (motion ξ).dist u ≤ (n:ℝ)^(0.520:ℝ) := by
    rintro y (rfl : y=g)
    exact short
  have eq := bad.early U {g} out.reverse
    (fun _ m => (seed _ m).trans (rpow_le_rpow_of_exponent_le h.one (by norm_num)))
    (fun _ m => (cheap _ m).trans (rpow_le_rpow_of_exponent_le h.one (by norm_num)))
  exact ⟨layer U {g} (steps n 0.037),eq,fun _ m =>
    (ShortNormal.cost seed cheap (by positivity) _ _ m).trans price⟩

#print axioms pair
#print axioms seeds
end NoAbelian
end
