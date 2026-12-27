import TrimChoice
import TrimFlexList

/-! Parameters of the observation interval with a contribution from
moving letters. All logarithms in this module are natural. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeSetup
open Diameter250.Code
variable {n m : ℕ}

def lengthT (n m : ℕ) := ⌈3155/10000*log (n:ℝ)*n/m⌉₊
def baseQ (n : ℕ) := ⌈5786/60000*log (n:ℝ)⌉₊
def quotaH (n m : ℕ) := if log (m:ℝ) ≤ 697/1000*log (n:ℝ) then 3 else 4
def width (n m : ℕ) := TrimRate.cap m (quotaH n m)
def charge (n : ℕ) := (n:ℝ)^(975/10000:ℝ)
def maxPow (n : ℕ) := ⌊(n:ℝ)^(161/100:ℝ)⌋₊

def massL (w : A n) (m : ℕ) :=
  (lengthT n m:ℝ)*(light w (width n m)).card/(n:ℝ)^2
def fullQ (w : A n) (m : ℕ) :=
  baseQ n + ⌊(massL w m - 5/10000*log (n:ℝ))/6⌋₊
def loops (T : Finset (Fin n)) (u W : A n) :=
  605*baseQ n ≤ 100*(hits T (fixed u) 1 W⁻¹).card

structure Data (n m : ℕ) : Prop where
  room : Room n
  root : √(n:ℝ) ≤ (m:ℝ)
  high : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)

variable {B : Finset (A n)} {μ : Babai.Law B}
abbrev Mask (μ : Babai.Law B) := Spread μ (fun g => g) (start n) (n:ℝ)⁻¹

lemma Data.long (h : Data n m) : Trial n m (span n m true) (thresholdCount n m true) :=
  (trial h.room h.root h.high true).1

lemma Data.draw (h : Data n m) (law : Mask μ) :
    Draw μ m (span n m true) (thresholdCount n m true) :=
  ⟨h.long,law.mono h.long.depth⟩

lemma Data.mp (h : Data n m) : 0 < (m:ℝ) := h.long.mp

lemma quota_lo (n m : ℕ) : 3 ≤ quotaH n m := by unfold quotaH; split <;> decide

end Diameter250.Faster.Independent.EdgeSetup
end
