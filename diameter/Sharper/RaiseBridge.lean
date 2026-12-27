import StarPair
import ShortTest

noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.RaiseBridge
variable {cfg : ShortTest.Settings}
open Core

/-- The test law bounds every ordered distinct pair event as required by the star estimate. -/
theorem upper {n : ℕ} [NeZero n] {b V : Law (A n)}
    (hn : 100 ≤ n) (h : ShortTest.Inputs cfg b V) (a b' i j : Fin n)
    (hab : a ≠ b') (hij : i ≠ j) :
    V.ex (event₂ a b' i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹ := by
  have he : precision n 2 ≤ 1 := (precision_small hn (by decide : 1 ≤ 2)).trans (by norm_num)
  have hu := StarPair.pair_upper h.2.2 he a b' i j hab hij
  rw [JointWords.words_ex] at hu
  exact hu

end Diameter250.Faster.Independent.RaiseBridge
end
