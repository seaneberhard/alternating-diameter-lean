import NoAbelian.Single

/-!
# Excluding a single short element in any abelian normal subgroup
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


def Strict (d : Gauge (A n)) (U : Set (A n)) :=
  ∀ g ∈ Subgroup.closure U, d.dist g ≤ (n:ℝ)^(0.520:ℝ) →
    IsMulCommutative (span U g) → g = 1

theorem lone (growth : SeePrime.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b : A n} {X : Finset (Fin n)},
      ShortCycles.Remaining W ξ → Output (motion ξ) X U a b → Strict (motion ξ) U := by
  filter_upwards [pair,seeds,inexpensive,tighten,SeePrime.order growth,eliminate,BatchCost.sizes]
    with n both get all periods limit stop h
  intro k W U ξ a b X bad out g mem price ab
  by_contra ne
  have p := both bad out mem ne
    (price.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))) ab
  have cheap : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ) :=
    fun _ hu => (out.outside hu).1.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))
  have short : SeePrime.Limited (motion ξ) (span U g) :=
    fun _ m => limit bad p mem cheap m
  have bound := periods bad p.first.small short
  obtain ⟨Y,gen,cost⟩ := get bad out price
  have low := all bad ab gen cost bound
  have nor : Subgroup.closure U ≤ Subgroup.normalizer (span U g:Set (A n)) :=
    Subgroup.le_normalizer_iff.mpr (Intersections.normal _ _)
  have bot := stop bad out _ ab (RegularCells.span_sub mem) nor low
  have gg : g ∈ span U g := Subgroup.subset_closure
    ⟨1,Subgroup.one_mem _,g,rfl,by simp⟩
  rw [bot,Subgroup.mem_bot] at gg
  exact ne gg

theorem sub (nor : Normal (Subgroup.closure U) H) (mem : g ∈ H) : span U g ≤ H := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,y,(rfl : y=g),rfl⟩
  exact nor w hw _ mem

theorem Strict.abelian {d : Gauge (A n)} (s : Strict d U)
    (subgroup : H ≤ Subgroup.closure U) (nor : Normal (Subgroup.closure U) H)
    [IsMulCommutative H] (mem : g ∈ H) (price : d.dist g ≤ (n:ℝ)^(0.520:ℝ)) : g=1 := by
  apply s g (subgroup mem) price
  have below := sub nor mem
  exact Subgroup.le_centralizer_iff_isMulCommutative.mp
    (below.trans ((Subgroup.le_centralizer H).trans (Subgroup.centralizer_le below)))

theorem Strict.common {d : Gauge (A n)} (s : Strict d U) (p : Pair U a b)
    (ha : a ∈ Subgroup.closure U)
    (u : g ∈ span U a) (v : g ∈ span U b)
    (price : d.dist g ≤ (n:ℝ)^(0.520:ℝ)) : g=1 := by
  apply s g (RegularCells.span_sub ha u) price
  have l := sub (Intersections.normal _ _) u
  have r := sub (Intersections.normal _ _) v
  apply Subgroup.le_centralizer_iff_isMulCommutative.mp
  intro z hz
  exact Subgroup.mem_centralizer_iff.mpr (fun x hx => p.commute x (l hx) z (r hz))

#print axioms lone
#print axioms Strict.abelian
#print axioms Strict.common
end NoAbelian
end
