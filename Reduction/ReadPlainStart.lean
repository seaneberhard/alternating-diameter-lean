import Reduction.DirectSymmetric
import Reduction.DirectEnd
import Reduction.ReadPlainInduction
import Reduction.ReadPlainTransfer

/-! Apply the general statement to the original generators of Aₙ. Including
these generators in Sₙ leaves every ball and every tuple probability unchanged. -/
open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Reading.Plain
open Direct Overlap Endgame Opening

/-- Proposition 2.1 is the growth estimate supplied by the pinned project. -/
theorem proposition2_1_sean {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ IsMulCommutative G) (X : Finset G)
    (gen : Subgroup.closure (X : Set G) = ⊤) (R : ℝ) (hr : 2 ≤ R) :
    (∀ x, x ∈ ball X R) ∨ 1/10^8 * (log R)^2 ≤ volume X R :=
  or_iff_not_imp_left.mpr (Babai.simple_proper hna gen (by linarith))

def FromBall : Prop :=
  ∃ (a b : ℝ) (N : ℕ), 1 ≤ a ∧ 0 ≤ b ∧
    ∀ n ≥ N, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ R ≥ (1:ℝ), a * log (n:ℝ)^2 ≤ volume S R →
      Babai.Alt.Level S ((n:ℝ)^b * R) (start n)

theorem opening {c : ℝ} (build : FromBall) (hc : 0 < c) :
    ∃ (d b : ℝ) (N : ℕ), 1 ≤ d ∧ d ≤ b ∧
      ∀ n ≥ N, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
      Opening.Test S c ((n:ℝ)^d) → Babai.Alt.Level S ((n:ℝ)^b) (start n) := by
  obtain ⟨a,p,N₀,ha,hp,run⟩ := build
  obtain ⟨q,hq,bound⟩ := choose_power ha hc
  obtain ⟨N,ready⟩ := eventually_large
  let d := max 1 q
  have high : a ≤ c*d^2 := bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq (le_max_right 1 q) 2) hc.le)
  have db : d ≤ p+d := le_add_of_nonneg_left hp
  refine ⟨d,p+d,max N N₀,le_max_left _ _,db,?_⟩
  intro n large S gen h
  obtain ⟨i,j⟩ := max_le_iff.mp large
  have hn := ready n i
  rcases le_or_gt (diam S) ((n:ℝ)^d) with full|proper
  · exact full_law hn gen (full.trans (rpow_le_rpow_of_exponent_le hn.one.le db))
  rw [rpow_add hn.pos]
  exact run n j S gen _ (one_le_rpow hn.one.le (hq.trans (le_max_right _ _)))
    (square_size hn.one high (h proper))


theorem opening_from_growth : FromBall := by
  obtain ⟨a,ha,law⟩ := proposition5_1
  refine ⟨a,10^38,1000000002,ha,by positivity,?_⟩
  intro n hn S gen R hr big
  apply alt_level
  apply law n (by omega) (altMark S) (alt_transitive gen (by omega)) R hr
  rwa [alt_volume]

#print axioms opening_from_growth

end Babai.Alt.Reading.Plain
end
