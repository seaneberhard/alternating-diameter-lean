import Reduction.ReadArrowSigned
import Reduction.ReadArrowUniform
import Reduction.ReadArrowPrice

/-! §10. Keep the prefix prescription in the expectation, so no division
by the probability of an individual prescription is needed. -/
open Finset
namespace Babai.Alt.Reading.Arrow

variable {n k p q : ℕ} {C : Finset (A n)} {ν : Law C} {u : Tuples n q → ℝ}

/-- Lemma 10.2, multiplied by the probability of the prescribed prefix. -/
theorem factorial_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (u (v • z') * u (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((m.factorial : ℝ) / slots (n-p) m) := by
  obtain ⟨X,f,small,avoids,act⟩ := signed T z z' hu norm off
  have fit := (Nat.add_le_add_left (arrow_pair_card T z z').2 p).trans room
  have bound := uniform exacts big P R X f avoids fit
  simp_rw [act] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right small (by unfold slots; positivity)) (ν.prob_nonneg _))

/-- Off-diagonal estimate in Lemma 10.3 for a single permutation T.
The sum of the terms is bounded only after averaging each signed product. -/
theorem pair (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : p ≤ k) (hq : q = k/25) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
    ν.prob (fun v => v • R = P) * (n:ℝ)^(-(9/1000:ℝ)*q) := by
  let g (z : Tuples n q) (v : A n) := u (v • z) * u (v • (T • z))
  let f (z z' : Tuples n q) (v : A n) := bit (v • R = P) * (g z v * g z' v)
  have expand (v : A n) :
      bit (v • R = P) * (∑ z, g z v)^2 = ∑ z, ∑ z', f z z' v := by
    rw [sq, sum_mul]
    simp only [f, mul_sum]
  have room : p+4*q ≤ 2*k := by omega
  change ν.mean (fun v => bit (v • R = P) * (∑ z, g z v)^2) ≤ _
  simp_rw [expand]
  rw [ν.linear_sum univ (fun z v => ∑ z', f z z' v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (arrow_off_diagonal (by omega : 1 ≤ n) (by omega : 25 ≤ k) hq small hp T hfix)
    (ν.prob_nonneg (fun v => v • R = P)))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [ν.linear_sum univ (f z), mul_sum]
  exact sum_le_sum fun z' _ => (le_abs_self _).trans
    (factorial_bound exacts big room P R hu norm off T z z')

end Babai.Alt.Reading.Arrow

