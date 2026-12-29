import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From character coefficients to a trace at the next power

C indexes tensor copies, B indexes m + 1 blocks and A indexes the
isomorphism types on a block. A copy c has eigenvalue z c and block
dimensions d c i. The weighted character coefficient counts that copy
with the dimensions of all OTHER blocks. No assumption on centrality
or on relative sizes of the blocks is needed here.

We sum upper bounds over all blocks after bounding the contribution
of a single copy by its term at a smallest block. This avoids a choice
of assignments in the event of ties.
-/

open Finset
namespace Ten.TraceBlocks
noncomputable section
variable {B C A : Type*} [Fintype B] [DecidableEq B] [Fintype C] [Fintype A]
    [DecidableEq A]

def weight (m : ℕ) (z : ℝ) (d : B → ℝ) (i : B) : ℝ :=
  z ^ m * ∏ j ∈ univ.erase i, d j

theorem weight_ge_zero (m : ℕ) {z : ℝ} (hz : 0 ≤ z)
    {d : B → ℝ} (hd : ∀ i, 0 ≤ d i) (i : B) :
    0 ≤ weight m z d i :=
  mul_nonneg (pow_nonneg hz _) (prod_nonneg fun j _ => hd j)

theorem smallest {m : ℕ} (hm : 0 < m) (hb : Fintype.card B = m + 1)
    (z : ℝ) (hz : 0 ≤ z) (d : B → ℝ) (hd : ∀ i, 0 ≤ d i)
    (i : B) (hi : ∀ j, d i ≤ d j) :
    z ^ (m + 1) * ∏ j, d j ≤ weight m z d i * max 1 (weight m z d i) := by
  have hcard : (univ.erase i).card = m := by rw [card_erase_of_mem (mem_univ i), card_univ, hb, Nat.add_sub_cancel]
  have bound : (z * d i)^m ≤ weight m z d i := by
    rw [mul_pow, weight]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
    calc
      d i ^ m = ∏ _j ∈ univ.erase i, d i := by rw [prod_const, hcard]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hd i) fun j _ => hi j
  have h : z * d i ≤ max 1 (weight m z d i) := by
    rcases le_total (z*d i) 1 with H|H
    · exact H.trans (le_max_left _ _)
    · exact ((le_self_pow₀ H hm.ne').trans bound).trans (le_max_right _ _)
  calc
    _ = weight m z d i * (z*d i) := by
      rw [← prod_erase_mul univ d (mem_univ i), pow_succ, weight]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (weight_ge_zero m hz hd i)

def coeff (w : C → ℝ) (label : C → A) (a : A) : ℝ :=
  ∑ c, if label c = a then w c else 0

theorem collect (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (label : C → A) :
    ∑ c, w c * max 1 (w c) ≤ ∑ a, (1 + coeff w label a ^ 2) := by
  have hw' (c : C) : w c ≤ coeff w label (label c) := by
    have h := single_le_sum (s := univ)
      (f := fun c' => if label c' = label c then w c' else (0:ℝ))
      (fun c' _ => by split <;> [exact hw c'; exact le_rfl]) (mem_univ c)
    simpa [coeff] using h
  calc
    _ ≤ ∑ c, w c * max 1 (coeff w label (label c)) := by
      exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (max_le_max le_rfl (hw' c)) (hw c)
    _ = ∑ a, coeff w label a * max 1 (coeff w label a) := by
      unfold coeff
      simp only [sum_mul]
      rw [sum_comm (s := (univ : Finset A))]
      apply sum_congr rfl
      intro c _
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      rcases le_total 1 (coeff w label a) with h|h
      · rw [max_eq_right h]
        nlinarith
      · rw [max_eq_left h]
        nlinarith [sq_nonneg (coeff w label a)]

/-- Trace bound independent of the number of copies. The right hand side
is controlled by the number of types and blockwise character orthogonality. -/
theorem next_power {m : ℕ} (hm : 0 < m) (hb : Fintype.card B = m + 1)
    (z : C → ℝ) (hz : ∀ c, 0 ≤ z c) (d : C → B → ℝ)
    (hd : ∀ c i, 0 ≤ d c i) (label : B → C → A) :
    ∑ c, z c ^ (m + 1) * ∏ j, d c j ≤
      ∑ i, ∑ a, (1 + coeff (fun c => weight m (z c) (d c) i) (label i) a ^ 2) := by
  let w := fun (i : B) (c : C) => weight m (z c) (d c) i
  have hw (i : B) (c : C) : 0 ≤ w i c := weight_ge_zero m (hz c) (hd c) i
  have hB : Nonempty B := Fintype.card_pos_iff.mp (hb.symm ▸ Nat.succ_pos m)
  calc
    _ ≤ ∑ c, ∑ i, w i c * max 1 (w i c) := by
      apply sum_le_sum
      intro c _
      obtain ⟨i,_,hi⟩ := exists_min_image univ (d c) univ_nonempty
      exact (smallest hm hb (z c) (hz c) (d c) (hd c) i
        (fun j => hi j (mem_univ _))).trans
        (single_le_sum (f := fun j => w j c * max 1 (w j c))
          (fun j _ => mul_nonneg (hw j c) ((hw j c).trans (le_max_right _ _))) (mem_univ i))
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => collect (w i) (hw i) (label i)

end
end Ten.TraceBlocks

#print axioms Ten.TraceBlocks.smallest
#print axioms Ten.TraceBlocks.collect
#print axioms Ten.TraceBlocks.next_power

