import Reduction.OverlapDouble
import Reduction.OverlapScale
import Reduction.EndVolume
open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Fourth
open Overlap Rates
def Ksize {n : ℕ} (h : ℕ) {J : Finset (A n)} (ν : Law J) :=
  ∑ y : Tuples n h, ∑ z : Tuples n h, (ν.kernel z y)^2
def Small (n h : ℕ) : ℝ := 2 * (n:ℝ) ^ ((99/100:ℝ)*(h:ℝ))
def UniformK {n : ℕ} (B : Finset (A n)) (q : ℕ) (H : ℝ) : Prop :=
  ∀ h, q ≤ h → h ≤ 2*q → ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ hj : J.Nonempty,
    Ksize h (Law.uniform hj) ≤ Small n h
def term (n p h : ℕ) (U : ℝ) := U * (2:ℝ)^p * patternLoss h * (slots n h)⁻¹
def price (n p h : ℕ) (U : ℝ) := √(term n p h U * Small n h)
def Costs (n k q f b : ℕ) (s H w a : ℝ) : Prop :=
  ∀ p : ℕ, p+q ≤ 2*k →
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ h, q ≤ h → h ≤ 2*q →
        price n p h (2^4*(chargePins n f p)^2) ≤ c) ∧
      s^4 * H / (b:ℝ) * (2^4*chargePins n f p) +
        w^p * √((2^4*chargePins n f p)*(countShapes q*c)) ≤
        (1/4:ℝ)^4*((f:ℝ)/(4*n))^p * rate n (2*k) a
end Babai.Alt.Fourth
end
