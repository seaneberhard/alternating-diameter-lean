import Six.NestExact
import Improved.Band

/-!
# Conditional loss for the signed continuations

Paper.tex lines 966–977. We restrict the original pair law to a candidate
letter without normalising. Each continuation is tested with both conjugators
fixed, and the second moment uses the same pair for both sign strings.
-/

noncomputable section
open Equiv Real Finset Babai.Alt Vtlean.NonVN Classical

namespace Six.OrbitContinuation
open NestKernel NestPass NestMoments NestLoss NestChain NestSigned NestDiagram

variable {n m e : ℕ} {B : Finset (A n)}

abbrev Draw (n : ℕ) := A n × A n
abbrev Chosen (n : ℕ) := Draw n → ℕ → Finset (Fin n)
abbrev Keep (n : ℕ) := Draw n → ℕ → Fin n → Signs (steps n) → Prop

/-- Mass restricted to a candidate. It may have total mass zero. -/
def restricted (μ : Babai.Law B) (Z : Chosen n) (j : ℕ) (x : Fin n) (g : Draw n) : ℝ :=
  if x ∈ Z g j then weights μ g else 0

def finish (h : Perm (Fin n)) (g : Draw n) (j : ℕ) (x : Fin n) (a : Signs (steps n)) :=
  eval (conj h left g) (conj h right g) (expanded j a) x

/-- Conditional counting inputs for continuations. The two distinct sign
strings are tested on the very same candidate. -/
structure Counts (h : Perm (Fin n)) (μ : Babai.Law B) (e : ℕ)
    (Z : Chosen n) (keep : Keep n) : Prop where
  valid : ∀ g j, j < e → ∀ x ∈ Z g j, ∀ a, keep g j x a →
    Retained (conj h left g) (conj h right g) (expanded j a) x
  single : ∀ j < e, ∀ x a,
    (1 - (n:ℝ)^(-0.18:ℝ)/16) * (∑ g, restricted μ Z j x g) ≤
      ∑ g, if keep g j x a then restricted μ Z j x g else 0
  double : ∀ j < e, ∀ x a b, a ≠ b →
    (∑ g, if keep g j x a ∧ keep g j x b ∧ finish h g j x a = finish h g j x b
      then restricted μ Z j x g else 0) ≤
      (1 + (n:ℝ)^(-0.18:ℝ)/16) / n * (∑ g, restricted μ Z j x g)

section FiniteRows

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X] (q : I → ℝ)
  (D : I → Signs m → Prop) (F : I → Signs m → X)

/-- Subprobability row obtained by discarding any further sign strings. -/
def row (g : I) (y : X) : ℝ := ∑ a, if D g a ∧ F g a = y then weight a else 0

omit [Fintype I] in
theorem row_mass (g : I) : ∑ y, row D F g y = ∑ a, if D g a then weight a else 0 := by
  unfold row
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by by_cases ha : D g a <;> simp [ha]

omit [Fintype I] in
theorem row_square (g : I) :
    ∑ y, row D F g y ^ 2 = ∑ a, ∑ b,
      if D g a ∧ D g b ∧ F g a = F g b then weight a * weight b else 0 := by
  let u (a : Signs m) (y : X) := if D g a ∧ F g a = y then weight a else 0
  have h (y : X) : row D F g y ^ 2 = ∑ a, ∑ b, u a y * u b y := by
    rw [sq, row, sum_mul]
    exact sum_congr rfl fun a _ => mul_sum _ _ _
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases ha : D g a
  · simp only [u, ha, true_and, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    by_cases hb : D g b <;> by_cases he : F g a = F g b <;> simp [hb,he,Ne.symm]
  · simp [u,ha]

theorem weighted_mass {L : ℝ}
    (hone : ∀ a, L ≤ ∑ g, if D g a then q g else 0) :
    L ≤ ∑ g, q g * ∑ y, row D F g y := by
  simp_rw [row_mass, mul_sum]
  rw [sum_comm]
  calc
    L = ∑ a : Signs m, weight a * L := by rw [← sum_mul, weight_total, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (hone a) (weight_nonneg a)).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by by_cases h : D g a <;> simp [h, mul_comm]

/-- A separate bound on every distinct pair leaves exactly the diagonal
penalty `2^(-m)` times the mass of the conditioning event. -/
theorem weighted_square {U : ℝ} (hq : ∀ g, 0 ≤ q g) (hU : 0 ≤ U)
    (htwo : ∀ a b, a ≠ b →
      (∑ g, if D g a ∧ D g b ∧ F g a = F g b then q g else 0) ≤ U) :
    (∑ g, q g * ∑ y, row D F g y ^ 2) ≤ U + (1 / (2:ℝ)^m) * ∑ g, q g := by
  let Q := ∑ g, q g
  let C (a b : Signs m) := ∑ g, if D g a ∧ D g b ∧ F g a = F g b then q g else 0
  have diag (a : Signs m) : C a a ≤ Q := by
    exact sum_le_sum fun g _ => by split <;> simp [hq g]
  calc
    _ = ∑ a, ∑ b, weight a * weight b * C a b := by
      simp_rw [row_square, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      unfold C
      rw [mul_sum]
      refine sum_congr rfl fun g _ => ?_
      by_cases h : D g a ∧ D g b ∧ F g a = F g b <;>
        simp [h, mul_comm (q g)]
    _ ≤ ∑ a : Signs m, ∑ b : Signs m,
        (weight a * weight b * U + (if a = b then weight a ^ 2 * Q else 0)) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases h : a = b
      · subst b
        rw [ite_eq_left rfl, sq]
        exact le_add_of_nonneg_of_le
          (mul_nonneg (mul_nonneg (weight_nonneg a) (weight_nonneg a)) hU)
          (mul_le_mul_of_nonneg_left (diag a) (mul_nonneg (weight_nonneg a) (weight_nonneg a)))
      · rw [ite_eq_right h, add_zero]
        exact mul_le_mul_of_nonneg_left (htwo a b h)
          (mul_nonneg (weight_nonneg a) (weight_nonneg b))
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul,
        ← mul_sum, weight_total, one_mul, mul_one, weight_sq]
      rfl

end FiniteRows

/-- At the prescribed number of signs the diagonal fits inside the
remaining loss allowance. -/
theorem diagonal (hn : Diameter250.Tall n) :
    (n:ℝ) * (1/(2:ℝ)^steps n) ≤ (n:ℝ)^(-0.18:ℝ) / 4 := by
  have hp := hn.pos
  have hl := hn.plus
  have hm : 20 * log n ≤ (steps n:ℝ) + 1 := by
    have he : steps n + 1 = ⌈20 * log (n:ℝ)⌉₊ :=
      Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, he]
    exact Nat.le_ceil _
  have hpow : (n:ℝ)^2 ≤ (2:ℝ)^steps n := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    have h2 : (1:ℝ)/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [hn.long, hm, mul_le_mul_of_nonneg_left h2
      (Nat.cast_nonneg (α := ℝ) (steps n))]
  have h4 : 4 ≤ (n:ℝ)^(0.82:ℝ) := by
    rw [rpow_def_of_pos hp]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ (n:ℝ) * (n:ℝ)^(0.82:ℝ) := mul_le_mul_of_nonneg_left h4 hp.le
    _ = (n:ℝ)^(-0.18:ℝ) * (n:ℝ)^2 := by
      rw [← rpow_natCast (n:ℝ) 2, ← rpow_add hp, mul_comm, ← rpow_add_one hp.ne']
      congr 1
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

variable {h : Perm (Fin n)} {μ : Babai.Law B} {Z : Chosen n} {keep : Keep n}

theorem subrow (C : Counts h μ e Z keep) {j : ℕ} (hj : j < e) {x : Fin n} {g : Draw n}
    (hx : x ∈ Z g j) (y : Fin n) :
    row (fun i => keep i j x) (fun i => finish h i j x) g y ≤
      firstK h left right (steps n) g j x y := by
  unfold row firstK NestVolume.oneKernel singleK kernel
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i ha
    split
    · exact le_rfl
    · rename_i bad
      exact (bad ⟨C.valid g j hj x hx a ha.1, ha.2⟩).elim
  · split
    · exact weight_nonneg _
    · exact le_rfl

/-- The conditional field of `NestCodes.FreshAt` for the prescribed
number of free signs. The proof includes the case of a null event. -/
theorem conditional (hn : Diameter250.Tall n) (C : Counts h μ e Z keep) :
    ∀ j < e, ∀ x,
      (∑ g, if x ∈ Z g j then weights μ g * loss n (firstK h left right (steps n) g j x)
        else 0) ≤ ((n:ℝ) ^ (-0.18:ℝ) / 2) * (∑ g, if x ∈ Z g j then weights μ g else 0) := by
  intro j hj x
  let q := restricted μ Z j x
  let Q := ∑ g, q g
  let D := fun g => keep g j x
  let F := fun g => finish h g j x
  let δ := (n:ℝ)^(-0.18:ℝ)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hq (g) : 0 ≤ q g := by
    unfold q restricted
    split
    · exact NestCodes.nonneg μ _
    · exact le_rfl
  have hQ : 0 ≤ Q := sum_nonneg fun g _ => hq g
  have hp := hn.pos
  have hl : (1-δ/16) * Q ≤ ∑ g, q g * ∑ y, row D F g y :=
    weighted_mass q D F (C.single j hj x)
  have hr : (∑ g, q g * ∑ y, row D F g y ^ 2) ≤
      (1+δ/16) / n * Q + (1 / (2:ℝ)^steps n) * Q :=
    weighted_square q D F hq (by positivity) (C.double j hj x)
  have hmul := mul_le_mul_of_nonneg_left hr hp.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne'] at hmul
  have hd : (n:ℝ) * (1 / (2:ℝ)^steps n) * Q ≤ δ/4 * Q :=
    mul_le_mul_of_nonneg_right (diagonal hn) hQ
  calc
    _ ≤ ∑ g, (2 * q g - 3 * (q g * ∑ y, row D F g y) +
        (n:ℝ) * (q g * ∑ y, row D F g y ^ 2)) := by
      refine sum_le_sum fun g _ => ?_
      by_cases hx : x ∈ Z g j
      · rw [ite_eq_left hx]
        have hbound := loss_second_moment hp (by rw [Fintype.card_fin])
          (subrow C hj hx)
        have hw : weights μ g = q g := by simp [q,restricted,hx]
        rw [hw]
        exact (mul_le_mul_of_nonneg_left hbound (hq g)).trans_eq (by ring)
      · simp [q,restricted,hx]
    _ = 2 * Q - 3 * (∑ g, q g * ∑ y, row D F g y) +
        (n:ℝ) * (∑ g, q g * ∑ y, row D F g y ^ 2) := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    _ ≤ δ / 2 * Q := by linarith only [hl, hmul, hd]

end Six.OrbitContinuation
