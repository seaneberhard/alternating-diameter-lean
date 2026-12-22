import Reduction.ReadPlain
import Reduction.ReadOrder

/-! §5, Lemma 5.3 and its two uses. The ambient action can have degree m
while the required order is measured in the original degree n. The
prime-power prescription in ReadOrder uses only transport. -/

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Reading.Plain

/-- Realise the intermediate prescription using the existing law, at
the same radius, also when the marking has odd permutations. -/
theorem order_from_level {n m k : ℕ} {S : Finset (Perms m)} {r : ℝ}
    (hn : 1 ≤ n) (hL : 100 ≤ log (n : ℝ))
    (hk : ⌈25 * log (n : ℝ)^2 / log (log (n : ℝ))⌉₊ ≤ k)
    (l : Level S r k) : ∃ w ∈ ball S r, n^2 < orderOf w := by
  have room := l.1
  exact Babai.Alt.Reading.order_from_transport hn hL hk (by omega : k ≤ m)
    (fun _ hj fit => (l.restrict fit).transport hj)

#print axioms order_from_level

end Babai.Alt.Reading.Plain
end
