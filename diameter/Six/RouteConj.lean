import Six.RouteLayer
import Six.NestSigned

/-!
Choosing two conjugators for the walks of paper.tex, lines 2380–2391.
The same pair is used at every level. Its cost is measured on the
common vector of the trace test.
-/

noncomputable section
namespace Six.RouteConj

open Finset Babai.Alt OnAlt TraceFinal RouteExitTuple

variable {n k : ℕ}

def law (P : _root_.Law (A n)) : RouteRec.Law (A n × A n) :=
  ⟨NestDiagram.weights (asMean P), NestCodes.nonneg (asMean P), NestCodes.total (asMean P)⟩

theorem mass (P : _root_.Law (A n)) (j : A n × A n) :
    (law P).mass j = P.mass j.1 * P.mass j.2 := rfl

theorem supported (P : _root_.Law (A n)) (j : A n × A n) (hj : 0 < (law P).mass j) :
    P.mass j.1 ≠ 0 ∧ P.mass j.2 ≠ 0 := by
  rw [mass] at hj
  exact mul_ne_zero_iff.mp hj.ne'

def cost (z : OnAlt.Vector n k) (Y : ℝ) (j : A n × A n) :=
  (D z j.1 ^ 2 + D z j.2 ^ 2) / (10 * Y^2)

theorem nonneg (z : OnAlt.Vector n k) (Y : ℝ) (j : A n × A n) :
    0 ≤ cost z Y j := by
  unfold cost
  positivity

theorem short (z : OnAlt.Vector n k) {Y : ℝ} (hy : 0 < Y) (j : A n × A n)
    (hc : cost z Y j ≤ 1) : D z j.1 ≤ 4*Y ∧ D z j.2 ≤ 4*Y := by
  rw [cost, div_le_iff₀ (by positivity), one_mul] at hc
  constructor <;> nlinarith [sq_nonneg (D z j.1), sq_nonneg (D z j.2)]

theorem mean_eq (z : OnAlt.Vector n k) (P : _root_.Law (A n)) (Y : ℝ) :
    (law P).mean (cost z Y) = (2 * Energy z P) / (10 * Y^2) := by
  rw [RouteLaw.Law.mean, Fintype.sum_prod_type, Energy, energy_eq]
  simp only [mass, cost, ← mul_div_assoc, ← sum_div]
  congr 1
  calc
    _ = ∑ a, ∑ b, ((P.mass a * D z a ^ 2) * P.mass b +
          P.mass a * (P.mass b * D z b ^ 2)) := by
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum, P.sum_mass, one_mul, mul_one, two_mul]

theorem mean (z : OnAlt.Vector n k) (P : _root_.Law (A n)) {Y : ℝ}
    (hy : 0 < Y) (he : Energy z P ≤ Y^2) : (law P).mean (cost z Y) ≤ 1/4 := by
  rw [mean_eq, div_le_iff₀ (by positivity)]
  linarith only [he, sq_nonneg Y]

end Six.RouteConj
