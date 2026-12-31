import InnerClass.Count

/-!
# A marking with polynomially many letters including the identity
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical commutatorElement
noncomputable section
namespace InnerClass
open NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


def Marked (d : Gauge (A n)) (H : Subgroup (A n)) :=
  ∃ T : Finset (A n), 1 ∈ T ∧ T.card ≤ steps n 0.037+1 ∧
    Subgroup.closure (T:Set (A n)) = H ∧ ∀ g ∈ T, d.dist g ≤ (n:ℝ)^(0.312:ℝ)

theorem marked :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
      {a b : A n} {X : Finset (Fin n)}, ShortCycles.Remaining W ξ →
      Output (motion ξ) X U a b → Marked (motion ξ) (span U a) := by
  filter_upwards [normal_price (by norm_num : (0.043:ℝ) ≤ 0.312),BatchCost.sizes,
    NoAbelian.limited_size] with n price s pick
  intro k W U ξ a b X bad out
  rw [show (0.312:ℝ)-0.001=0.311 by norm_num] at price
  have cheap : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ) :=
    fun _ hu => (out.outside hu).1.trans (rpow_le_rpow_of_exponent_le s.one (by norm_num))
  have seed : ∀ u ∈ ({a} : Set (A n)), (motion ξ).dist u ≤ (n:ℝ)^(0.311:ℝ) := by
    rintro y (rfl : y=a)
    rcases out.choice with l|r
    · exact l.1
    exact r.1.trans (rpow_le_rpow_of_exponent_le s.one (by norm_num))
  let Z := layer U {a} (steps n 0.037)
  have eq : span U a = Subgroup.closure Z := bad.early U {a} out.reverse
    (fun _ m => (seed _ m).trans (rpow_le_rpow_of_exponent_le s.one (by norm_num)))
    (fun _ m => (cheap _ m).trans (rpow_le_rpow_of_exponent_le s.one (by norm_num)))
  have c : ∀ x ∈ Z, (motion ξ).dist x ≤ (n:ℝ)^(0.312:ℝ) :=
    fun _ m => (ShortNormal.cost seed cheap (by positivity) _ _ m).trans price
  obtain ⟨T,sub,card,h⟩ := pick (Y:=Z) bad
    (fun _ m => (c _ m).trans (rpow_le_rpow_of_exponent_le s.one (by norm_num)))
  refine ⟨insert 1 T,mem_insert_self _ _,(card_insert_le _ _).trans (Nat.succ_le_succ card),?_,?_⟩
  · rw [eq,←h]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono
      (fun _ m => mem_insert_of_mem m))
    intro g m
    rcases mem_insert.mp m with rfl|e
    · exact Subgroup.one_mem _
    exact Subgroup.subset_closure e
  intro g m
  rcases mem_insert.mp m with rfl|e
  · rw [(motion ξ).unit];positivity
  exact c _ (sub e)

#print axioms marked
end InnerClass
end
