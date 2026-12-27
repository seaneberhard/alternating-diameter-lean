import Faster.Main

/-! Separate the number of period classes used by the decoder from
the length of its observation window. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.TrimRate
open Diameter250.Code

def RateAt (n m t q H : ℕ) : Prop :=
    ∃ a : ℝ, 0 ≤ a ∧ (103/100*a)*((t:ℝ)*m/n) ≤ (H:ℝ) *
      (log (1+a)*((6*q-108:ℕ):ℝ) - log m - 98/1000*log n)

def cap (m H : ℕ) := 1000000*m/H

def power (n : ℕ) := ⌊(n:ℝ)^(197/100:ℝ)⌋₊

def short (n m : ℕ) := ⌈480/1000*log (n:ℝ)*n/m⌉₊

def probes (n : ℕ) := ⌈132/1000*log (n:ℝ)⌉₊

theorem standard {n m t q : ℕ} (h : Trial n m t q) : RateAt n m t q (quota n m t) := h.pay

end Diameter250.Faster.Independent.TrimRate
end
