import Ten.ConjugationCost
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Routing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Type*} [Group G] (π : G →* E ≃ₗᵢ[ℝ] E) (x : E)

/-! The Fejér law for iterated conjugation.
    Sample (i,j) uniformly among different elements of {0,…,128}, and use
    the exponent |i-j|. The off-diagonal convention excludes the identity
    power even when the conjugation is repeated many times. -/

omit π x in
theorem pair_energy {ι : Type*} (s : Finset ι) (v : ι → E) (r : ℝ)
    (h : ∀ i, ‖v i‖ ^ 2 = r) :
    (∑ i ∈ s, ∑ j ∈ s, ‖v i - v j‖ ^ 2) ≤ 2 * (#s : ℝ)^2 * r := by
  simp_rw [norm_sub_sq_real, h]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← inner_sum, ← sum_inner]
  linarith [real_inner_self_nonneg (x := ∑ i ∈ s, v i)]

def powerIndex (p : ℕ × ℕ) := (p.1 - p.2) + (p.2 - p.1)

lemma ell_diff_pow (a : G) (i j : ℕ) :
    ell π x (a ^ powerIndex (i,j)) = ‖π (a^i) x - π (a^j) x‖ := by
  have hp (i j : ℕ) (h : j ≤ i) :
      ell π x (a ^ (i-j)) = ‖π (a^i) x - π (a^j) x‖ := by
    have hij : π (a^j) (π (a^(i-j)) x) = π (a^i) x := by
      change (π (a^j) * π (a^(i-j))) x = _
      rw [← map_mul, ← pow_add, Nat.add_sub_of_le h]
    unfold ell
    rw [← (π (a^j)).norm_map (π (a^(i-j)) x - x), map_sub, hij]
  change ell π x (a ^ (i-j + (j-i))) = _
  rcases le_total j i with h|h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, hp i j h]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, hp j i h, norm_sub_rev]

theorem fejer (a : G) (s : Finset ℕ) (h : #s = 129) :
    ∑ p ∈ s.offDiag, (ell π x (a ^ powerIndex p))^2 ≤
      (#s.offDiag : ℝ) * ((2 + 2/128) * ‖x‖^2) := by
  have hs : s.offDiag ⊆ s ×ˢ s := by
    intro p hp
    exact mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  simp_rw [ell_diff_pow]
  refine (pair_energy s (fun i => π (a^i) x) (‖x‖^2)
    (fun i => by rw [(π (a^i)).norm_map])).trans ?_
  rw [offDiag_card, h]
  norm_num
  linarith


lemma ell_pow (a : G) (d : ℕ) : ell π x (a^d) ≤ (d : ℝ) * ell π x a := by
  induction d with
  | zero =>
    simp [ell]
  | succ d ih =>
    have h : π (a^(d+1)) x = π a (π (a^d) x) := by
      rw [pow_succ', map_mul]; rfl
    calc
      _ ≤ ‖π (a^(d+1)) x - π a x‖ + ‖π a x - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ell π x (a^d) + ell π x a := by rw [h, ← map_sub, (π a).norm_map]; rfl
      _ ≤ _ := by rw [Nat.cast_succ, add_mul, one_mul]; exact add_le_add_left ih _

lemma split_power (a : G) (v : E) (d : ℕ) (hd : d ≤ 128) :
    ell π v (a^d) ^ 2 ≤
      1.0005 * ell π (v-x) (a^d) ^ 2 + 40000000 * ell π x a ^ 2 := by
  have h := splitting (π (a^d) (v-x) - (v-x)) (π (a^d) x - x)
  rw [show π (a^d) (v-x) - (v-x) + (π (a^d) x - x) = π (a^d) v - v by
    rw [map_sub]; abel] at h
  have hp : ell π x (a^d) ≤ 128 * ell π x a := by
    exact (ell_pow π x a d).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (norm_nonneg _))
  have hs := pow_le_pow_left₀ (show 0 ≤ ell π x (a^d) from norm_nonneg _) hp 2
  unfold ell at *
  linarith [sq_nonneg ‖π a x - x‖]

theorem wide_step (a b : G) (s : Finset ℕ) (h : #s = 129) (hs : ∀ i ∈ s, i ≤ 128) :
    ∑ p ∈ s.offDiag, ell π x (b⁻¹ * a ^ powerIndex p * b) ^ 2 ≤
      (#s.offDiag : ℝ) * (1.421 ^ 2 * ell π x b ^ 2 + 40000000 * ell π x a ^ 2) := by
  simp_rw [conj_dist]
  let v := π b x
  calc
    _ ≤ ∑ p ∈ s.offDiag, (1.0005 * ell π (v-x) (a ^ powerIndex p) ^ 2 +
        40000000 * ell π x a ^ 2) := by
      refine sum_le_sum (fun p hp => split_power π x a v _ ?_)
      have h₁ := hs p.1 (mem_offDiag.mp hp).1
      have h₂ := hs p.2 (mem_offDiag.mp hp).2.1
      unfold powerIndex
      omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have ht := fejer π (v-x) a s h
      have htv : ‖v-x‖ = ell π x b := rfl
      rw [htv] at ht
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #s.offDiag) (sq_nonneg (ell π x b))]

def wideMean (s : Finset ℕ) (a : G) : ℕ → G → ℝ
  | 0, b => ell π x b ^ 2
  | k+1, b => (∑ p ∈ s.offDiag, wideMean s a k (b⁻¹ * a ^ powerIndex p * b)) /
      (s.offDiag.card : ℝ)

theorem wide_iter (a b : G) (s : Finset ℕ) (h : #s = 129)
    (hs : ∀ i ∈ s, i ≤ 128) (k : ℕ) :
    wideMean π x s a k b ≤ (1.421 ^ k)^2 * (ell π x b ^ 2 + 40000000 * ell π x a ^ 2) := by
  induction k generalizing b with
  | zero =>
    simp only [wideMean, pow_zero, one_pow, one_mul]
    linarith [sq_nonneg (ell π x a)]
  | succ k ih =>
    have hpos : 0 < (#s.offDiag : ℝ) := by rw [offDiag_card,h]; norm_num
    rw [wideMean, div_le_iff₀ hpos]
    refine (sum_le_sum (s := s.offDiag)
      (fun p _ => ih (b⁻¹ * a ^ powerIndex p * b))).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, pow_succ (1.421 : ℝ) k, mul_pow]
    have ht := wide_step π x a b s h hs
    have hp := mul_nonneg hpos.le (sq_nonneg (ell π x a))
    rw [mul_assoc ((1.421 ^ k)^2), mul_assoc ((1.421 ^ k)^2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linarith

theorem fejer_iterated (a b : G) (k : ℕ) :
    wideMean π x (range 129) a k b ≤
      (1.421 ^ k)^2 * (ell π x b ^ 2 + 40000000 * ell π x a ^ 2) := by
  apply wide_iter π x a b _ (card_range 129)
  intro i hi
  exact Nat.le_of_lt_succ (mem_range.mp hi)

end Ten.Routing

#print axioms Ten.Routing.fejer_iterated
