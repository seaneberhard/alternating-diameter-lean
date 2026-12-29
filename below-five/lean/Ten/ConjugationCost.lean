import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open scoped RealInnerProductSpace
/-!
# A weighted choice of conjugating powers

For an orthogonal operator A the mean squared displacement for powers
1,1,2 is at most three times the squared norm. This gives an exponential
bound for iterated conjugation averaged over independent choices.
-/

noncomputable section
namespace Ten.Routing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma triangle_id (x y z : E) :
    ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 + ‖x - z‖ ^ 2 + ‖x + y + z‖ ^ 2 =
         3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left]
  ring

lemma power_estimate (P : E ≃ₗᵢ[ℝ] E) (x : E) :
    2 * ‖P x - x‖ ^ 2 + ‖P (P x) - x‖ ^ 2 ≤ 9 * ‖x‖ ^ 2 := by
  have t := triangle_id (P (P x)) (P x) x
  rw [← map_sub, P.norm_map, P.norm_map, P.norm_map] at t
  linarith [sq_nonneg ‖P (P x) + P x + x‖]

omit [InnerProductSpace ℝ E] in
lemma splitting (x y : E) : ‖x + y‖ ^ 2 ≤ 1.0005 * ‖x‖ ^ 2 + 2001 * ‖y‖ ^ 2 := by
  calc
    _ ≤ (‖x‖ + ‖y‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖x‖ - 2000 * ‖y‖)]

lemma rec_step (P : E ≃ₗᵢ[ℝ] E) (v x : E) :
    (2 * ‖P v - v‖ ^ 2 + ‖P (P v) - v‖ ^ 2) / 3 ≤
          3.0015 * ‖v - x‖ ^ 2 + 4002 * ‖P x - x‖ ^ 2 := by
  have h1 := splitting (P (v-x) - (v-x)) (P x - x)
  have h2 := splitting (P (P (v-x)) - (v-x)) (P (P x) - x)
  rw [show P (v-x) - (v-x) + (P x - x) = P v - v by rw [map_sub]; abel] at h1
  rw [show P (P (v-x)) - (v-x) + (P (P x) - x) = P (P v) - v by
    rw [map_sub,map_sub]; abel] at h2
  have h3 : ‖P (P x) - x‖ ^ 2 ≤ 4 * ‖P x - x‖ ^ 2 := by
    have ht : ‖P (P x) - x‖ ≤ 2 * ‖P x - x‖ := by
      calc
        _ ≤ ‖P (P x) - P x‖ + ‖P x - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = _ := by rw [← map_sub, P.norm_map, two_mul]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2]
  linarith [power_estimate P (v-x)]

variable {G : Type*} [Group G] (π : G →* E ≃ₗᵢ[ℝ] E) (x : E)

def ell (g : G) := ‖π g x - x‖

lemma conj_dist (a b : G) :
    ell π x (b⁻¹ * a * b) = ‖π a (π b x) - π b x‖ := by
  have h : π b (π (b⁻¹*a*b) x) = π a (π b x) := by
    change (π b * π (b⁻¹*a*b)) x = (π a * π b) x
    rw [← map_mul,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  unfold ell
  rw [← (π b).norm_map (π (b⁻¹*a*b) x - x),map_sub,h]

def meanSq (a : G) : ℕ → G → ℝ
  | 0, b => ell π x b ^ 2
  | k+1, b => (2 * meanSq a k (b⁻¹*a*b) + meanSq a k (b⁻¹*(a*a)*b)) / 3

theorem iterated (a : G) (k : ℕ) (b : G) :
    meanSq π x a k b ≤ (1.733 ^ k)^2 * (ell π x b ^ 2 + 5000 * ell π x a ^ 2) := by
  induction k generalizing b with
  | zero => simp only [meanSq,pow_zero,one_pow,one_mul]; nlinarith [sq_nonneg (ell π x a)]
  | succ k ih =>
    have h1 := ih (b⁻¹*a*b)
    have h2 := ih (b⁻¹*(a*a)*b)
    have h3 : (2 * ell π x (b⁻¹*a*b) ^ 2 + ell π x (b⁻¹*(a*a)*b) ^ 2) / 3 ≤
          3.0015 * ell π x b ^ 2 + 4002 * ell π x a ^ 2 := by
      rw [conj_dist,conj_dist,map_mul]
      exact rec_step (π a) (π b x) x
    have h4 : (2 * ell π x (b⁻¹*a*b) ^ 2 + ell π x (b⁻¹*(a*a)*b) ^ 2) / 3
        + 5000 * ell π x a ^ 2 ≤ 1.733 ^ 2 * (ell π x b ^ 2 + 5000 * ell π x a ^ 2) := by
      linarith [sq_nonneg (ell π x a),sq_nonneg (ell π x b)]
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (1.733 ^ k))
    rw [meanSq,pow_succ (1.733 : ℝ) k,mul_pow]
    linarith

end Ten.Routing

