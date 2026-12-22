import Reduction.OverlapBase

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p : ℕ}

/-- The sample x is shared. The test t and training randomness d are fresh. -/
structure Batch (B : Finset (A n)) (P : Tuples n p) (lo hi U s L : ℝ) where
  Index : Type
  D : Finset Index
  law : Law D
  E : Index → A n → Prop
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  ok : Index → A n → Aux → Prop
  code : Index → A n × Aux → Symbol
  lower : ∀ v, lo ≤ law.mean (fun t => (Law.uniform ready).prob (ok t v))
  upper : ∀ v, law.prob (fun t => E t v) ≤ hi
  joint : Joint law E P U
  valid : ∀ t ∈ D, ∀ v, ∀ d ∈ pool, ok t v d → E t v
  reports : ∀ t ∈ D, Report.Lists (B ×ˢ pool) (code t) s (B.card:ℝ) (ok t) (observing P) L
  pos : 0 ≤ lo ∧ 0 ≤ hi ∧ 0 ≤ U ∧ 0 ≤ s ∧ 0 ≤ L

end Babai.Alt.Overlap
end
