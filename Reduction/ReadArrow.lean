import Reduction.Queries

/-! The weight for exposing one arrow counts each new endpoint once.
An old endpoint costs at most one. A fresh loop and a fresh nonloop
consume respectively one and two powers of the weight. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading

theorem arrow_step {n : ℕ} (T : Equiv.Perm (Fin n)) (D : Finset (Fin n)) {w : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1) :
    (∑ x, w ^ ((insert x (insert (T x) D)).card - D.card)) ≤ 2 * (D.card : ℝ) + 2 := by
  have point (x : Fin n) :
      w ^ ((insert x (insert (T x) D)).card - D.card) ≤
        bit (x ∈ D) + bit (T x ∈ D) + w * bit (T x = x) + w^2 := by
    have hlo := mul_nonneg hw (bit_pos (T x = x))
    by_cases hx : x ∈ D
    · rw [bit_yes hx]
      exact (pow_le_one₀ hw hw1).trans
        (((le_add_of_nonneg_right (bit_pos _)).trans (le_add_of_nonneg_right hlo)).trans
          (le_add_of_nonneg_right (sq_nonneg _)))
    rw [bit_no hx, zero_add]
    by_cases ht : T x ∈ D
    · rw [bit_yes ht]
      exact (pow_le_one₀ hw hw1).trans
        ((le_add_of_nonneg_right hlo).trans (le_add_of_nonneg_right (sq_nonneg _)))
    rw [bit_no ht, zero_add]
    by_cases he : T x = x
    · rw [bit_yes he, mul_one, he, insert_eq_of_mem (mem_insert_self _ _),
        card_insert_of_notMem hx, show D.card + 1 - D.card = 1 by omega, pow_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hf : x ∉ insert (T x) D := by simp [hx, Ne.symm he]
    rw [card_insert_of_notMem hf, card_insert_of_notMem ht,
      show D.card + 1 + 1 - D.card = 2 by omega]
    exact le_add_of_nonneg_left hlo
  have old : (∑ x, bit (x ∈ D)) = (D.card : ℝ) := by
    rw [bit_sum, show univ.filter (fun x => x ∈ D) = D by ext; simp]
  refine (sum_le_sum fun x _ => point x).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp T (fun x => bit (x ∈ D)), old, ← mul_sum, bit_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hfix, hn]

end Babai.Alt.Reading
end

