import Six.OrbitReset
import Six.NestExact

/-!
# The three ordinary routing tests

Paper.tex lines 1695–1699, 2469–2474 and 3211–3226.
All three tests use the same depth and right-turn ratio. This is
also affordable for the smallest test and gives a common hypothesis
on the signed-walk estimates. -/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Diameter250
open Six.TraceOrdinary Six.OrbitReset Six.OrbitBudget Six.OrbitExactTree

namespace Six.OrbitOrdinary

variable {n : ℕ} {S : Finset (A n)} {x f u d : ℝ}

/-- The remaining signed-walk bounds only involve a permutation with
the indicated fixed counts and the two random conjugates. -/
def Counts (n : ℕ) : Prop :=
  ∀ a : A n, (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ) →
    ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ) →
    ∀ k, start n ≤ k → k ≤ size n 0.05295 →
      NestExact.Diagrams a k (turns k) ∧ NestExact.Candidates a k (turns k)

theorem routes (hn : Tall n) (o : Opening S) (counts : Counts n)
    (initial : Level S ((n:ℝ)^x) (start n)) (hx : 0 ≤ x) (hd : d ≤ 5.19)
    (hu : 0.0107 ≤ u) (hu' : u ≤ 0.05295) (hf : 0.5054 ≤ f)
    (enough : u+1+0.00002 ≤ 2*f)
    (bill : x + 3.715*u + 0.00001 ≤ d) :
    Routes S x f d u := by
  intro a ha af hs
  refine result hn o initial hx hd hu hu' bill ?_
  intro k hk hi R lo law
  have kp : 0 < k := by have := hn.start_low; omega
  have hi' : k ≤ size n 0.05295 :=
    hi.trans (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.one.le hu'))
  obtain ⟨diag,fresh⟩ := counts a
    ((rpow_le_rpow_of_exponent_le hn.one.le hf).trans af) hs k hk hi'
  exact NestExact.route hn.toLarge o.gen ((by positivity : 0 ≤ (n:ℝ)^x).trans lo)
    (ball_mono lo ha) af hs kp hi (by linarith only [hu]) hu' enough (tree kp)
    (turns_fit hn hu hu' hk hi) law diag fresh

theorem first (hn : Tall n) (o : Opening S) (counts : Counts n) :
    Routes S 2.33001 0.51999 2.479 0.03995 := by
  refine routes hn o counts (o.level.radius ?_) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem second (hn : Tall n) (o : Opening S) (counts : Counts n)
    (op : Orbit622.OpeningLaw S) : Routes S 1.1251 0.5054 1.172 0.0107 := by
  refine routes hn o counts (Level.radius op ?_) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem third (hn : Tall n) (o : Opening S) (counts : Counts n) :
    Routes S 2.54351 0.52649 2.742 0.05295 := by
  refine routes hn o counts (o.level.radius ?_) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

end Six.OrbitOrdinary
