import Reduction.Laws

open Real Vtlean.NonVN Finset
namespace Babai.Alt.Opening

theorem fixed_input {n : ℕ} {S : Finset (A n)} {R : ℝ} (hn : 1000002 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R) :
    Level S ((n:ℝ)^13 * ((n:ℝ)^(1000011:ℕ) * R)) 1000000 := by
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  apply (fixed_level gen (k := 1000000) hn).radius
  exact (le_mul_of_one_le_right (by positivity) hr).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ n1))

end Babai.Alt.Opening
