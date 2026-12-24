import Reduction.Laws
import PowerGap.Main

/-!
# Growth for the alternating groups

The two definitions of a word ball coincide, including identity padding
and the floor on a real radius. No bound on generator weights is used.
-/

open Real Vtlean.NonVN Vtlean.FiniteSimple
noncomputable section
namespace Babai
open Alt

def GrowthAt {n : ℕ} (S : Finset (A n)) (c α : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → R < diam S → c * (log R)^α ≤ volume S R

lemma Alt.noncommutative {n : ℕ} (hn : 5 ≤ n) : ¬ IsMulCommutative (A n) := by
  let := simple hn
  intro h
  exact bot_ne_top ((alternatingGroup.center_eq_bot
    (α:=Fin n) (by rw [Nat.card_fin]; omega)).symm.trans (Subgroup.center_eq_top_iff.mpr h))

theorem same_ball {G : Type} [Group G] (S : Finset G) (r : ℝ) :
    BGT.Gap.Power.ball S r = Vtlean.NonVN.ball S r := rfl

def powerCoefficient := BGT.Gap.Power.commonCoefficient
def powerExponent : ℝ := 763/263

theorem endpoint_growth (n : ℕ) (hn : 5 ≤ n) (S : Finset (A n))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    GrowthAt S powerCoefficient powerExponent := by
  let := simple hn
  intro R hR hd
  have a := BGT.Gap.Power.certified_endpoint.{0}.simple S gen (Alt.noncommutative hn) R hR hd.le
  rw [same_ball,show (1+(3000000:ℝ)/1578000) = powerExponent by norm_num [powerExponent]] at a
  exact a.le

end Babai
