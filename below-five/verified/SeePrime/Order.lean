import SeePrime.Labels
import SeePrime.Words
import SeePrime.Image

/-!
# The extended order bound

A hypothetical missing prime already divides the order of the image
of a cell stabilizer. Its order is small enough for the short series
and the index is small enough to lift a word back to the ambient group.
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
open RegularCells
namespace SeePrime
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit

theorem no_gap (growth : Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {H K : Subgroup (A n)} {d : Gauge (A n)} {U : Set (A n)}
      {x : Fin n} {p : ℕ}, (∀ u ∈ U, d.dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      ¬ Gap (Subgroup.closure U) H K d x p := by
  filter_upwards [detect growth,BatchCost.sizes,shiftPower (by norm_num : (0.0995:ℝ)<0.0996) 3]
    with n get h fit
  intro H K d U x p cost s
  let J := Subgroup.closure U
  let I := cell H K x
  let f := (action J I).rangeRestrict
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨t,e⟩ := MonoidHom.mem_range.mp y.property
    exact ⟨t,Subtype.ext e⟩
  have gen := mark_top onto (generated s h.one cost fit)
  have dv := s.divides.trans (multiple s.setup x)
  obtain ⟨y,hy,hp⟩ := get _ gen (small s.setup h x) p s.prime dv
  obtain ⟨g,hg,b,t⟩ := lift_ball (by positivity) (by positivity) hy hp
  apply s.missing g (mem_keep.mp hg).1 _ t
  rw [←rpow_add (zero_lt_one.trans_le h.one)] at b
  exact b.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))

theorem order (growth : Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b g : A n},
      ShortCycles.Remaining W ξ → Pair U a b → a ∈ Subgroup.closure U →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      g ∈ span U a → (motion ξ).dist g ≤ (n:ℝ)^(0.55:ℝ) → orderOf g ≤ n := by
  filter_upwards [no_gap growth,RegularCells.forced] with n exclude find
  intro k W U ξ a b g bad pair ha cost hg short
  by_contra! big
  obtain ⟨x,p,s⟩ := find bad pair ha hg short big
  exact exclude cost s

#print axioms no_gap
#print axioms order
end SeePrime
end
