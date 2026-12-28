import Mathlib.Basic.Real.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Counting short cycles of the product of two involutions

The endpoint count of paper.tex, lines 617–622, also used at 1055 and 3198.
On an orbit of length j a point fixed by either reflection corresponds to
a visit to a specified point during two laps, with parity recording the
reflection. This counts an isolated point twice, as required.
-/
namespace Six.OrbitPower

open Equiv Finset Function

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def layer (g : Perm α) (j : ℕ) :=
  univ.filter fun x => minimalPeriod g x = j

omit [DecidableEq α] in
private theorem periodic (g : Perm α) (x : α) : x ∈ periodicPts g := by
  rw [injective_iff_periodicPts_eq_univ.mp g.injective]
  trivial

omit [DecidableEq α] in
private theorem fixes (g : Perm α) (j : ℕ) (x : α) (hx : x ∈ layer g j) :
    (g ^ j) x = x := by
  rw [← (mem_filter.mp hx).2, Perm.coe_pow]
  exact isPeriodicPt_minimalPeriod g x

private theorem two_laps (g h : Perm α) (j : ℕ) (x : α) (hx : x ∈ layer g j) :
    (∑ t ∈ range (2*j), if (g ^ t) x = h x then (1:ℕ) else 0) ≤ 2 := by
  have hj := (mem_filter.mp hx).2
  have once : (∑ t ∈ range j, if (g ^ t) x = h x then (1:ℕ) else 0) ≤ 1 := by
    rw [sum_boole, Nat.cast_id, card_le_one]
    intro a ha b hb
    obtain ⟨ha, ea⟩ := mem_filter.mp ha
    obtain ⟨hb, eb⟩ := mem_filter.mp hb
    have hax := mem_range.mp ha
    have hbx := mem_range.mp hb
    rw [← hj] at hax hbx
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod hax hbx).mp
    simpa only [Perm.coe_pow] using ea.trans eb.symm
  rw [two_mul, sum_range_add]
  simp only [add_comm j]
  have rep (i : ℕ) : (g ^ (i + j)) x = (g ^ i) x := by
    rw [pow_add, Perm.mul_apply, fixes g j x hx]
  simp only [rep]
  exact Nat.add_le_add once once

private theorem pair_sum (f : ℕ → ℕ) (j : ℕ) :
    (∑ t ∈ range (2*j), f t) = ∑ i ∈ range j, (f (2*i) + f (2*i+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, Nat.add_assoc]

omit [Fintype α] [DecidableEq α] in
private theorem rotate (g h : Perm α) (hgh : g * h * g = h) (i : ℕ) :
    g ^ i * h * g ^ i = h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    conv_lhs => rhs; rw [← pow_succ, pow_succ']
    rw [mul_assoc (g^i) g h, ← mul_assoc _ g (g^i),
        mul_assoc (g^i) (g*h) g, hgh, ih]

private theorem compare (g h b : Perm α) (hgh : g * h * g = h) (j i r : ℕ)
    (hb : ∀ x, b x = x → (g ^ r) x = h x) :
    ((layer g j).filter fun x => b x = x).card ≤
      ((layer g j).filter fun y => (g ^ (2*i + r)) y = h y).card := by
  apply card_le_card_of_injOn (⇑((g ^ i)⁻¹)) _ (g ^ i)⁻¹.injective.injOn
  intro x hx
  obtain ⟨hx, hbx⟩ := mem_filter.mp hx
  have hinv : (g ^ i) ((g ^ i)⁻¹ x) = x := (g ^ i).apply_symm_apply _
  have hshift : ∀ y, minimalPeriod g ((g ^ i) y) = minimalPeriod g y := by
    intro y
    rw [Perm.coe_pow]
    exact minimalPeriod_apply_iterate (periodic g y) i
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [← hshift, hinv]
    exact (mem_filter.mp hx).2
  · rw [show 2*i + r = (i+r) + i by omega, pow_add, Perm.mul_apply, hinv,
        pow_add, Perm.mul_apply, hb x hbx]
    simpa only [Perm.mul_apply, hinv] using
      congrArg (fun p : Perm α => p ((g ^ i)⁻¹ x)) (rotate g h hgh i)



private noncomputable def ends (g b : Perm α) (j : ℕ) :=
  ((layer g j).filter fun x => b x = x).card

/-- Each cycle has at most two ends, counted with multiplicity. -/
private theorem ends_le (h k : Perm α) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1) (j : ℕ) :
    j * (ends (h*k) h j + ends (h*k) k j) ≤ 2 * (layer (h*k) j).card := by
  let g := h * k
  have hgh : g * h * g = h := by
    unfold g
    rw [mul_assoc (h*k) h (h*k), ← mul_assoc h h k, ← sq, hh, one_mul,
      mul_assoc, ← sq, hk, mul_one]
  let f := fun t : ℕ => ((layer g j).filter fun y => (g ^ t) y = h y).card
  calc
    _ = ∑ _i ∈ range j, (ends g h j + ends g k j) := by simp [g]
    _ ≤ ∑ t ∈ range (2*j), f t := by
        rw [pair_sum]
        refine sum_le_sum fun i _ => Nat.add_le_add ?_ ?_
        · exact compare g h h hgh j i 0 (by intro x hx; simp [hx])
        · exact compare g h k hgh j i 1 (by intro x hx; simp [g, Perm.mul_apply, hx])
    _ = ∑ y ∈ layer g j, ∑ t ∈ range (2*j),
          if (g ^ t) y = h y then (1:ℕ) else 0 := by
        rw [sum_comm]
        simp [f]
    _ ≤ ∑ _y ∈ layer g j, 2 := sum_le_sum fun y hy => two_laps g h j y hy
    _ = _ := by simp [g, mul_comm]

private theorem sum_ends (g b : Perm α) :
    (∑ j ∈ Icc 1 (Fintype.card α), ends g b j) = (univ.filter fun x => b x = x).card := by
  have rearrange (j : ℕ) : ends g b j =
      ((univ.filter fun x => b x = x).filter fun x => minimalPeriod g x = j).card := by
    unfold ends layer
    congr 1
    ext
    simp [and_comm]
  simp_rw [rearrange]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  exact filter_true_of_mem fun x _ =>
    mem_Icc.mpr ⟨minimalPeriod_pos_of_mem_periodicPts (periodic g x), minimalPeriod_le_card⟩


omit [Fintype α] [DecidableEq α] in
theorem conjugate_involution (h v : Perm α) (hh : h ^ 2 = 1) :
    (v * h * v⁻¹) ^ 2 = 1 := by
  rw [sq, mul_assoc, ← mul_assoc v⁻¹, inv_mul_cancel_left, ← mul_assoc, mul_assoc v h h,
    ← sq, hh, mul_one, mul_inv_cancel]

private theorem short_ends (h k : Perm α) (D : ℕ) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1)
    (hfk : (univ.filter fun x => h x = x).card ≤ (univ.filter fun x => k x = x).card)
    (hD : 2 * Fintype.card α < (D+1)*(univ.filter fun x => h x = x).card) :
    (univ.filter fun x => h x = x).card < ∑ j ∈ Icc 1 D, (ends (h*k) h j + ends (h*k) k j) := by
  let U := Icc 1 (Fintype.card α)
  let W := Icc 1 D
  let e := fun j => ends (h*k) h j + ends (h*k) k j
  have long : (∑ j ∈ U \ W, e j) < (univ.filter fun x => h x = x).card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (D+1))
    refine lt_of_le_of_lt ?_ hD
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ U \ W, 2 * (layer (h*k) j).card := by
          refine sum_le_sum fun j hj => le_trans (Nat.mul_le_mul_right _ ?_) (ends_le h k hh hk j)
          have lo := (mem_Icc.mp (mem_sdiff.mp hj).1).1
          exact Nat.lt_of_not_ge fun hj' => (mem_sdiff.mp hj).2 (mem_Icc.mpr ⟨lo, hj'⟩)
      _ ≤ 2 * Fintype.card α := by
          rw [← mul_sum]
          apply Nat.mul_le_mul_left
          unfold layer
          rw [sum_card_fiberwise_eq_card_filter]
          exact card_le_univ _
  have all : (∑ j ∈ U, e j) = (univ.filter fun x => h x = x).card +
      (univ.filter fun x => k x = x).card := by
    unfold e U
    rw [sum_add_distrib, sum_ends, sum_ends]
  have part : (∑ j ∈ U \ W, e j) + (∑ j ∈ U ∩ W, e j) = ∑ j ∈ U, e j :=
    by rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have small : (∑ j ∈ U ∩ W, e j) ≤ ∑ j ∈ W, e j := sum_le_sum_of_subset (inter_subset_right)
  change _ < ∑ j ∈ W, e j
  omega



/-- The short powers of a product of two conjugate involutions collectively
fix many points, weighted by reciprocal exponents. -/
theorem short_sum (h v : Perm α) (D : ℕ) (hh : h ^ 2 = 1)
    (hD : 2 * Fintype.card α < (D+1)*(univ.filter fun x => h x = x).card) :
    (((univ.filter fun x => h x = x).card : ℝ) / 2) <
      ∑ j ∈ Icc 1 D, (((univ.filter fun x => ((h * (v * h * v⁻¹)) ^ j) x = x).card : ℝ) / (j : ℝ)) := by
  let k := v * h * v⁻¹
  have hfk : (univ.filter fun x => h x = x).card ≤ (univ.filter fun x => k x = x).card := by
    refine card_le_card_of_injOn v ?_ v.injective.injOn
    intro x hx
    obtain ⟨_, hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by simp [k, Perm.mul_apply, hx]⟩
  have H := short_ends h k D hh (conjugate_involution h v hh) hfk hD
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have H' : ((univ.filter fun x => h x = x).card : ℝ) <
      ∑ j ∈ Icc 1 D, ((ends (h*k) h j + ends (h*k) k j : ℕ) : ℝ) := by exact_mod_cast H
  refine H'.trans_le ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have pj : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  rw [div_mul_eq_mul_div, le_div_iff₀ pj, mul_comm, mul_comm _ (2:ℝ)]
  have hsub : layer (h*k) j ⊆ univ.filter (fun x => ((h*k)^j) x = x) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, fixes _ _ _ hx⟩
  exact_mod_cast (ends_le h k hh (conjugate_involution h v hh) j).trans
    (Nat.mul_le_mul_left 2 (card_le_card hsub))
end Six.OrbitPower
