import PowerBound
import PowerGap.Main

/-!
# Numerical diameter from the superquadratic growth certificate

Both ball definitions use the same symmetric alphabet with identity and
real radius rounded down. No conversion of a generating-set size or a
step probability is involved.
-/

open Real Vtlean.NonVN Vtlean.FiniteSimple
noncomputable section
namespace Babai
open Alt

theorem same_ball {G : Type} [Group G] (S : Finset G) (r : ℝ) :
    BGT.Gap.Power.ball S r = Vtlean.NonVN.ball S r := rfl

def powerCoefficient := BGT.Gap.Power.commonCoefficient
def powerExponent : ℝ := 49/19
def powerConstant := growthOverhead powerCoefficient powerExponent

theorem endpoint_growth (n : ℕ) (hn : 5 ≤ n) (S : Finset (A n))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    GrowthAt S powerCoefficient powerExponent := by
  let := simple hn
  intro R hR hd
  have a := BGT.Gap.Power.certified_endpoint.{0}.simple S gen (Alt.noncommutative hn) R hR hd.le
  rw [same_ball,show (1+(3000000:ℝ)/1900000) = powerExponent by norm_num [powerExponent]] at a
  exact a.le

/-- The numerical form for all generating sets and all degrees. -/
theorem alternating_powergap (n : ℕ) (S : Set (alternatingGroup (Fin n)))
    (gen : Subgroup.closure S = ⊤) :
    (SimpleGraph.mulCayley S).diam ≤ powerConstant * n^(75000:ℕ) ∧
    ∀ g : alternatingGroup (Fin n),
      ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ powerConstant * n^(75000:ℕ) ∧ w.prod = g := by
  classical
  have hp : 0 < powerCoefficient := BGT.Gap.Power.certified_endpoint.{0}.positive
  have d := conditional_diameter hp (by norm_num [powerExponent] : 2 < powerExponent)
    endpoint_growth n S gen
  refine ⟨d,?_⟩
  intro g
  rcases subsingleton_or_nontrivial (A n) with trivialGroup|nontrivialGroup
  · exact ⟨[],by simp,by simp,Subsingleton.elim _ _⟩
  have h : Subgroup.closure (S.toFinset : Set (A n)) = ⊤ := by
    simpa only [Set.coe_toFinset] using gen
  have e : (SimpleGraph.mulCayley (S.toFinset : Set (A n))).diam ≤
      powerConstant * n^(75000:ℕ) := by
    simpa only [Set.coe_toFinset,powerConstant] using d
  have m := (diam_le_iff h (Nat.cast_nonneg (α:=ℝ) (powerConstant * n^(75000:ℕ)))).mp
    (Nat.cast_le.mpr e) g
  obtain ⟨w,p,l,r⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp m
  exact ⟨w,by simpa only [Set.mem_toFinset] using p,Nat.cast_le.mp l,r⟩

end Babai
