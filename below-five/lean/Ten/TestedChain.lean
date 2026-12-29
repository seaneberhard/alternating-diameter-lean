import Ten.HalfSupport
import Ten.FastChain

/-!
# Trace of an accelerated walk under the fixed-letter test

This supplies all the long-tuple inputs to the iteration from one
coset bound and one test on a ball of controlled radius. The only
trace assumed is the one at the start. Scalar window choices and
the comparison of the two terms with M^j are separate inputs.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Law

open Ten.Climb Ten.Twist Ten.Involution
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} (p : Law H) (d : Gauge H)

theorem tested_climb (hn : 0 < n) {A B R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (cap : cosetBound p.w A) (near : p.inside d R)
    {m k : ℕ} (hm : 0 < m) (many : 3*m ≤ k)
    (test : ∀ u, d.dist u ≤ 2*((m+k:ℕ):ℝ)*R → u^2 ≠ 1 → (fixedCount (Fin n) u:ℝ) ≤ B)
    (t : ℕ → ℕ) (M : ℕ → ℝ)
    (bound : ∀ i < k, 1 ≤ M i)
    (cert : ∀ i < k, Window (Fintype.card (Fin n)) (m+i) (t i) (t (i+1)) (M i))
    (fee : ∀ i (hi : i < k), let j := (cert i hi).j
      2 * n.descFactorial (t i+j) * A + 12*((n:ℝ)^2+1)*B^j ≤ M i ^ j)
    (initial : traceAt p.gram.w (fun u : H => u.val) (t 0) m ≤ 3) :
    traceAt p.gram.w (fun u : H => u.val) (t k) (m+k) ≤ 2 := by
  apply fast_climb _ _ p.gram.nn p.gram.total p.op_pos hm many t M bound cert initial
  intro i hi h
  rw [half_trace] at h ⊢
  have ht := p.half_test d near (T:=m+k) (m:=m+i) (by omega) hr test
  exact (extend H _ (p.halfLaw (m+i)).nn hb ht hn (p.halfLaw (m+i)).total ha
    (p.half_cap ha cap (by omega)) h _).trans (fee i hi)

end Ten.Law

#print axioms Ten.Law.tested_climb
