import Reduction.StartLaw
import Reduction.StartSquare
import Reduction.StartFull
import Reduction.EndFinish

/-! A single test at a polynomial radius replaces the two degree ranges in (7.1).
We keep the input from Proposition 2.1 visible. The proof uses the new
doubling and volume argument after obtaining the opening law. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Opening
variable {n : ℕ} {S : Finset (A n)} {R c : ℝ}

/-- The only instance of log-squared growth needed at a chosen radius. -/
def Test (S : Finset (A n)) (c R : ℝ) : Prop :=
  R < diam S → c * (log R)^2 ≤ volume S R

/-- The opening law, conditional on growth at one radius. -/
theorem prop7_13 (hc : 0 < c) :
    ∃ (d b : ℝ) (N : ℕ), 1 ≤ d ∧ d ≤ b ∧
      ∀ n ≥ N, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
      Test S c ((n:ℝ)^d) → Level S ((n:ℝ)^b) (start n) := by
  obtain ⟨a,p,ha,hp,run⟩ := from_ball
  obtain ⟨q,hq,bound⟩ := choose_power ha hc
  obtain ⟨N,ready⟩ := eventually_large
  let d := max 1 q
  have high : a ≤ c*d^2 := bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq (le_max_right 1 q) 2) hc.le)
  have db : d ≤ p+d := le_add_of_nonneg_left hp
  refine ⟨d,p+d,max N 1000002,le_max_left _ _,db,?_⟩
  intro n large S gen h
  obtain ⟨i,j⟩ := max_le_iff.mp large
  have hn := ready n i
  rcases le_or_gt (diam S) ((n:ℝ)^d) with full|proper
  · exact full_law hn gen (full.trans (rpow_le_rpow_of_exponent_le hn.one.le db))
  rw [rpow_add hn.pos]
  exact run n j S gen _ (one_le_rpow hn.one.le (hq.trans (le_max_right _ _)))
    (square_size hn.one high (h proper))

/-- No use of the draft's smaller-degree diameter induction. -/
theorem single_radius (hc : 0 < c) :
    ∃ (d : ℝ) (C : ℕ), 1 ≤ d ∧ ∀ n ≥ 5, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ →
      Test S c ((n:ℝ)^d) → diam S ≤ (n:ℝ)^C := by
  obtain ⟨d,b,N,hd,hb,startLaw⟩ := prop7_13 hc
  obtain ⟨a,M,close⟩ := Endgame.after_opening
  let C : ℕ := max (max N M) ⌈a+b⌉₊
  refine ⟨d,C,hd,?_⟩
  intro n five S gen h
  have ng : 1 < (n:ℝ) := Nat.one_lt_cast.mpr (by omega)
  by_cases small : n ≤ C
  · exact (crude gen).trans (pow_le_pow_right₀ ng.le small)
  have large : max N M ≤ n := (le_max_left _ _).trans (le_of_not_ge small)
  obtain ⟨i,j⟩ := max_le_iff.mp large
  have law := startLaw n i S gen h
  have up : 1 ≤ (n:ℝ)^b := one_le_rpow ng.le (zero_le_one.trans (hd.trans hb))
  refine (close n j S gen _ up law).trans ?_
  rw [← rpow_add (zero_lt_one.trans ng),← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le ng.le
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

/-- The consequence of the alternating-group part of Proposition 2.1. -/
theorem polynomial_of_square (growth :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ 5, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ → ∀ r ≥ (2:ℝ), Test S c r) :
    ∃ C : ℕ, ∀ n ≥ 5, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
      (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C := by
  obtain ⟨c,hc,h⟩ := growth
  obtain ⟨d,C,hd,finish⟩ := single_radius hc
  refine ⟨C,?_⟩
  intro n five S gen
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have q := finish n five S gen (h n five S gen _
    (h2.trans (self_le_rpow_of_one_le (by linarith) hd)))
  rw [← Nat.cast_pow] at q
  exact Nat.cast_le.mp q

end Babai.Alt.Opening
end
