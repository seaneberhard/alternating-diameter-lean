import Reduction.ReadPlainJoint
import Reduction.ReadCompare
import Reduction.ReadPlainTensor
import Reduction.ReadPlainTail

/-! Lemma 10.5. The two-copy kernel is used at its actual mass α²θ.
The fourth tensor test costs one marginal error for the entire sum.
At the cutoff the inverse constraints alone suffice. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Plain
open Direct

variable {n k i j q : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

/-- Two signed integrals cost four times the kernel error and twice the
larger test error. Replacing the maximum by a sum gives the printed constants. -/
private lemma split_cost {M ε T : ℝ} (hM : 0 ≤ M) (he : 0 ≤ ε) (ht : 0 ≤ T) :
    2*(M*max ε (3*T)) + 4*(3*ε*M) ≤ M*(14*ε + 6*T) := by
  have h : max ε (3*T) ≤ ε + 3*T :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left he)
  calc
    _ ≤ 2*(M*(ε + 3*T)) + 4*(3*ε*M) := by gcongr
    _ = _ := by ring

/-- Before division by α² the signed tensor is computed with the indicator
of the joint event. The estimate keeps θ until the numerical step. -/
theorem difference_bound (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (qk : 4*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (norm : energy u ≤ 1) (off : Avoids P u) :
    let α := ((F.card:ℝ)/n)^(i+j)
    let θ := ((slots F.card i / slots n i) * (slots F.card j / slots n j)) / α^2
    let M := α^2 * θ
    M ≤ α^2 * (n:ℝ)^((53/100:ℝ)*↑(i+j)) ∧
    (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      M * (14*precision n k + 6*((↑(i+j):ℝ)/n)^(k-4*q)) := by
  intro α θ M
  obtain ⟨size,K,posK,bound,all⟩ := common_joint_exact hk large hk₁ hi hj hm F hf
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans (bound ∅)
  refine ⟨size,le_trans ?_ (split_cost hM he (by positivity))⟩
  refine positive_compare (b := k-4*q) P (diff_bound μ ν) (dot4_bound norm)
    he (by positivity) hM (by positivity) ?_
  intro w
  obtain ⟨D,sub,err⟩ := all P w
  refine ⟨D,K,posK,bound,err,?_,?_⟩
  · intro I small
    exact Plain.low_test hk he hm hv P D I (by omega) norm off w
  · intro I cut
    have len : I.card ≤ k := by omega
    have card : (Overlap.labels (w⁻¹ • P)).card ≤ i+j := by simp [Overlap.labels]
    exact (Plain.tail_test hk large hk₁ hm hv P D _ sub card I len norm w).trans_eq
      (by rw [cut])

/-- Both errors are bounded by n^(-.83k). The kernel then costs at most
n^(.53k) and the constant 20 costs at most n^.01. -/
private lemma difference_price {p : ℕ} {M α : ℝ} (hn : 1 ≤ n) (hk : 100 ≤ k)
    (room : 4*(k:ℝ) ≤ (n:ℝ)^(1/100:ℝ)) (pk : p ≤ k) (qk : 25*q ≤ k)
    (size : M ≤ α^2 * (n:ℝ)^((53/100:ℝ)*p)) :
    M * (14*precision n k + 6*((p:ℝ)/n)^(k-4*q)) ≤ α^2 * (n:ℝ)^(-(k:ℝ)/4) := by
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le n1
  have k0 : 100 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : (p:ℝ) ≤ k := Nat.cast_le.mpr pk
  have hq : 25*(q:ℝ) ≤ k := by exact_mod_cast qk
  have c20 : 20 ≤ (n:ℝ)^(1/100:ℝ) := by linarith only [room,k0]
  -- Each of the k-4q matches costs at most n^(-.99).
  let R := (n:ℝ)^((-83/100:ℝ)*k)
  have r0 : 0 ≤ R := by unfold R; positivity
  have pins : ((p:ℝ)/n)^(k-4*q) ≤ R := by
    have step : (p:ℝ)/n ≤ (n:ℝ)^((1/100:ℝ)-1) := by
      rw [rpow_sub np,rpow_one]
      exact div_le_div_of_nonneg_right (by linarith only [room,k0,hp]) np.le
    unfold R
    refine (pow_le_pow_left₀ (by positivity) step _).trans ?_
    rw [← rpow_mul_natCast np.le, Nat.cast_sub (show 4*q ≤ k by omega)]
    apply rpow_le_rpow_of_exponent_le n1
    push_cast
    linarith only [hq,k0]
  have eps : precision n k ≤ R := by
    unfold precision R
    rw [← rpow_natCast,← rpow_neg np.le]
    apply rpow_le_rpow_of_exponent_le n1
    push_cast
    linarith only [k0]
  have he : 0 ≤ precision n k := by unfold precision; positivity
  calc
    _ ≤ (α^2 * (n:ℝ)^((53/100:ℝ)*p)) * (14*R + 6*R) := by gcongr
    _ = α^2 * (20 * (n:ℝ)^((53/100:ℝ)*p) * R) := by ring
    _ ≤ α^2 * ((n:ℝ)^(1/100:ℝ) * (n:ℝ)^((53/100:ℝ)*p) * R) := by gcongr
    _ ≤ _ := by
      unfold R
      rw [← rpow_add np,← rpow_add np]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le n1 (by linarith only [hp,k0])) (sq_nonneg _)

/-- Lemma 10.5 in the unnormalised form used for the Gram comparison. -/
theorem positive_difference (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 200 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hq : q = k/25)
    (room : 4*(k:ℝ) ≤ (n:ℝ)^(1/100:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (norm : energy u ≤ 1) (off : Avoids P u) :
    (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^(-(k:ℝ)/4) := by
  obtain ⟨size,bound⟩ := difference_bound hk large (by omega) hi hj (by omega) hm hv F hf P norm off
  exact bound.trans (difference_price (by omega) (by omega) room (by omega) (by omega) size)

#print axioms difference_bound
#print axioms positive_difference
end Babai.Alt.Reading.Plain
end
