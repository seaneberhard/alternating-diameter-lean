import Six.WalkSource

/-! The reading input of the last walk follows from the seed, the
ordinary third test, and failure of the current displacement test.
No mask, count, lifting or moment hypotheses remain.
See paper.tex lines 2193–2231 and 3244–3246. -/

noncomputable section
namespace Six.WalkComplete
open Real Babai.Alt Diameter250 GroupDiameter OnAlt WalkState

variable {n k N : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k} {x s r t e d l W σ : ℝ} {ν : A n → ℝ}

theorem reading (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (h : State z (ordinary hn gen) x s N ν) (ch : Choice n x s t r e d l W σ)
    (no : ¬ Hit z s r) :
    ReadingAt z (ordinary hn gen) x s r N := by
  obtain ⟨a,b,m,p⟩ := WalkSeed.prepare hn seed cap ch.limits.rho_high
  obtain ⟨b',prep,cov⟩ := CycleProof.filter_with_coverage hn p
  exact WalkBuild.reading hn h (WalkSeed.test no) ch.limits.rho_low ch.limits.rho_high
    ((rpow_pos_of_pos hn.pos _).trans_le ch.large) prep (WalkSeed.small hn seed gen ch.large)
    (WalkSource.samples hn gen seed cap ch.large prep cov)

end Six.WalkComplete
#print axioms Six.WalkComplete.reading
