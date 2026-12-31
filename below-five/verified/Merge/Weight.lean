import Merge.Balance

/-!
# From disjoint sizes to a binary depth bound

The argument uses one extra binary level per refinement, regardless
of the number of children or the ratio of their sizes.
-/
open Finset
open scoped Classical
namespace WeightedTree
variable {ι α : Type*} {k s d : ℕ}

theorem ceiling (h : 0 < s) : 2^Nat.clog 2 s ≤ 2*s := by
  by_cases e : s = 1
  · subst s
    decide
  have h' : 1 < s := by omega
  have lo := Nat.pow_pred_clog_lt_self 2 h'
  calc
    _ ≤ (2:ℕ)^((Nat.clog 2 s).pred+1) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
    _ = 2*2^(Nat.clog 2 s).pred := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ lo.le

theorem capacity {J : Finset ι} {w : ι → ℕ} (d : ℕ)
    (pos : ∀ i ∈ J, 0 < w i) (total : ∑ i ∈ J, w i ≤ s) :
    (∑ i ∈ J, 2^(Nat.clog 2 (w i)+d)) ≤ (2:ℕ)^(Nat.clog 2 s+d+1) := by
  simp only [pow_add]
  rw [← sum_mul,pow_one]
  calc
    _ ≤ (∑ i ∈ J, 2*w i)*2^d :=
      Nat.mul_le_mul_right _ (sum_le_sum fun i hi => ceiling (pos i hi))
    _ ≤ (2*2^Nat.clog 2 s)*2^d := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (total.trans (Nat.le_pow_clog (by decide) s)))
    _ = _ := by ring

theorem combine {J : Finset ι} {w : ι → ℕ} {Z : ι → Set α}
    (P : Set α → ℕ → Prop)
    (up : ∀ Z i j, i ≤ j → j ≤ k → P Z i → P Z j)
    (merge : ∀ X Y i, i+1 ≤ k → P X i → P Y i → P (X ∪ Y) (i+1))
    (room : Nat.clog 2 s+d+1 ≤ k) (nonempty : J.Nonempty)
    (pos : ∀ i ∈ J, 0 < w i) (total : ∑ i ∈ J, w i ≤ s)
    (leaf : ∀ i ∈ J, P (Z i) (Nat.clog 2 (w i)+d)) :
    P (enclose J Z) (Nat.clog 2 s+d+1) :=
  balance P (fun Z i j l h => up Z i j l (h.trans room))
    (fun X Y i h => merge X Y i (h.trans room)) J nonempty Z _
    (capacity d pos total) leaf

theorem quadratic (h : 0 < s) :
    4^(Nat.clog 2 s+d) ≤ (2*s)^2 * 4^d := by
  rw [pow_add,show (4:ℕ)=2^2 by decide,← pow_mul,mul_comm 2 (Nat.clog 2 s),pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (ceiling h) _)

#print axioms combine
#print axioms quadratic
end WeightedTree

