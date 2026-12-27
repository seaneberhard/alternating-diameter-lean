import StarBase

noncomputable section
open Babai.Alt
namespace Diameter250.Faster.Independent.RaiseTransport
open Core StarBase

/-- Each law uses half of the error budget for the lifted array. -/
theorem transport {n : ℕ} [NeZero n] {P Q : Type} [Fintype P] [Fintype Q]
    {Y : Arr Q n} {F : Arr P n} {C δ ε : ℝ} {m q : ℕ} {b V : Law (A n)}
    (hC : 0 ≤ C)
    (hp : (2:ℝ) ^ (m*q) * (C ^ (m - 1) * m * δ) ≤ ε / 2)
    (hb : b.ex (changeF F) ≤ δ) (hv : V.ex (changeF F) ≤ δ)
    (herr : ∀ g : A n, err Y g ≤ 2 ^ (m*q) * (C ^ (m - 1) * m * changeF F g)) :
    b.ex (err Y) + V.ex (err Y) ≤ ε := by
  have half (μ : Law (A n)) (hμ : μ.ex (changeF F) ≤ δ) : μ.ex (err Y) ≤ ε / 2 := by
    have h := μ.ex_mono herr
    rw [Law.ex_const_mul, Law.ex_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hμ (by positivity)) (by positivity)).trans hp)
  exact (add_le_add (half b hb) (half V hv)).trans_eq (add_halves ε)

end Diameter250.Faster.Independent.RaiseTransport
end
