import Reduction.DirectJoint
import Reduction.ReadArrowPrice

/-! Section 10. Two bounds for the mass of the prefix event (10.1).
For a fixed auxiliary pair, the inverse images in the two blocks are
sampled without replacement. For fixed v it is the two auxiliaries
which are independent. -/
noncomputable section
open Finset Real
namespace Babai.Alt.Reading.Arrow
open Classical Direct

variable {n k i j p : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

/-- Under an exact tuple law, the mass of an inverse-prefix event is
the fraction of all possible distinct tuples in its defining set. -/
private lemma inverse_mass (mix : ν.Mixes (Tuples n p) 0)
    (P : Tuples n p) (D : Finset (Tuples n p)) :
    ν.prob (fun v => v⁻¹ • P ∈ D) = D.card * (slots n p)⁻¹ := by
  have test (v : A n) : bit (v⁻¹ • P ∈ D) = ∑ T ∈ D, bit (v • T = P) := by
    have e (T : Tuples n p) : (v • T = P) = (T = v⁻¹ • P) :=
      propext eq_inv_smul_iff.symm
    simp_rw [e]
    by_cases h : v⁻¹ • P ∈ D
    · rw [bit_yes h, sum_eq_single_of_mem _ h (fun _ _ ne => bit_no ne), bit_yes rfl]
    rw [bit_no h]
    symm
    exact sum_eq_zero fun T ht => bit_no fun he => h (he ▸ ht)
  rw [Law.prob, ν.congr (fun v _ => test v),
    ν.linear_sum D (fun T v => bit (v • T = P)), ← slots_card, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro T _
  have a := mix_point mix T P
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at a
  exact a

/-- Split each admissible inverse prefix into its two blocks. This is
injective even if the two sets available to the blocks overlap. -/
theorem joint_count (mix : ν.Mixes (Tuples n (i+j)) 0)
    (F : Finset (Fin n)) (P : Tuples n (i+j)) (t : A n × A n) :
    ν.prob (jointEvent P F t) ≤ (F.card:ℝ)^(i+j) * (slots n (i+j))⁻¹ := by
  let pairs := trays i (movedSet t.1 F) ×ˢ trays j (movedSet t.2 F)
  let D := univ.filter fun T : Tuples n (i+j) => cut i j T ∈ pairs
  have eq : ν.prob (jointEvent P F t) = ν.prob (fun v => v⁻¹ • P ∈ D) := by
    apply ν.prob_congr
    intro v _
    simp only [D, pairs, mem_filter, mem_univ, true_and, mem_product, mem_trays]
    rfl
  have count : D.card ≤ pairs.card :=
    card_le_card_of_injOn (cut i j) (fun T ht => (mem_filter.mp ht).2)
      (cut_inj i j).injOn
  rw [eq, inverse_mass mix]
  apply mul_le_mul_of_nonneg_right _ (by unfold slots; positivity)
  refine (Nat.cast_le.mpr count).trans ?_
  unfold pairs
  rw [card_product, Nat.cast_mul, trays_card, trays_card,
    moved_card, moved_card, pow_add]
  exact mul_le_mul (slots_le _ _) (slots_le _ _) (by unfold slots; positivity) (by positivity)

/-- A fixed pair costs at most twice the natural density under the
exact prefix law. Neither F nor the block lengths need a lower bound. -/
theorem joint_mass_two (mix : ν.Mixes (Tuples n (i+j)) 0)
    (hn : 1 ≤ n) (hk : 25 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : i+j ≤ k) (F : Finset (Fin n)) (P : Tuples n (i+j)) (t : A n × A n) :
    ν.prob (jointEvent P F t) ≤ 2*((F.card:ℝ)/n)^(i+j) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have den : (n:ℝ)^(i+j)/2 ≤ slots n (i+j) := by
    simpa only [Nat.sub_zero] using arrow_slots hn hk small (Nat.zero_le k) hp
  refine (joint_count mix F P t).trans ?_
  rw [← div_eq_mul_inv, div_pow]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) den).trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

theorem joint_mass (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (large : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : i+j ≤ k) (F : Finset (Fin n)) (P : Tuples n (i+j)) (t : A n × A n) :
    ν.prob (jointEvent P F t) ≤ 4*((F.card:ℝ)/n)^(i+j) := by
  exact (joint_mass_two (exacts _ (by omega)) (by omega) (by omega) small hp F P t).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- Dropping the replacement restriction from a single block only
increases the probability of containment. -/
private lemma block_density {f : ℕ} (hf : f ≤ n) (hn : 1 ≤ n) (p : ℕ) :
    slots f p ≤ ((f:ℝ)/n)^p * slots n p := by
  induction p with
  | zero => simp [slots]
  | succ p ih =>
    have step : ((f-p:ℕ):ℝ) ≤ (f:ℝ)/n * ((n-p:ℕ):ℝ) := by
      by_cases h : p ≤ f
      · rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hn),
          Nat.cast_sub h, Nat.cast_sub (h.trans hf)]
        linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (Nat.cast_nonneg (α:=ℝ) p)]
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      positivity
    have succ (a : ℕ) : slots a (p+1) = ((a-p:ℕ):ℝ) * slots a p := by
      simp only [slots, Nat.descFactorial_succ, Nat.cast_mul]
    rw [succ, succ, pow_succ', mul_mul_mul_comm ((f:ℝ)/n)]
    exact mul_le_mul step ih (by unfold slots; positivity) (by positivity)

/-- For a fixed v, the two independent auxiliary draws cost at most
four times the natural density, as claimed following (10.1). -/
theorem pair_mass (hk : k+2 ≤ n) (_large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (P : Tuples n (i+j)) (v : A n) :
    (μ.independent μ).prob (fun t => jointEvent P F t v) ≤ 4*((F.card:ℝ)/n)^(i+j) := by
  have diag := joint_factor μ P F v v
  simp only [and_self] at diag
  have block {p : ℕ} (hp : 2*p ≤ k) (Q : Tuples n p) :
      μ.prob (fun V => pin Q (movedSet V F) v) ≤ 2*((F.card:ℝ)/n)^p := by
    have eq : (fun V => pin Q (movedSet V F) v) = pin (v⁻¹ • Q) F :=
      funext fun V => propext (moved_pin V v F Q)
    rw [eq]
    have cost := (pin_cost (v⁻¹ • Q) F (marginal hm hk (by omega))).2
    refine cost.trans ?_
    have d := block_density (show F.card ≤ n by simpa using card_le_univ F) (by omega) p
    have eps : 1 + precision n k ≤ 2 := by linarith only [precision_lt hk₁ (by omega : 2 ≤ n)]
    rw [← mul_assoc, mul_comm (slots F.card p), ← div_eq_mul_inv,
      div_le_iff₀ (slots_pos (by omega)), mul_assoc]
    exact mul_le_mul eps d (by unfold slots; positivity) (by norm_num)
  rw [diag]
  refine (mul_le_mul (block hi (cut i j P).1) (block hj (cut i j P).2)
    (μ.prob_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, pow_add]
  norm_num

#print axioms joint_mass
#print axioms pair_mass
end Babai.Alt.Reading.Arrow
end

