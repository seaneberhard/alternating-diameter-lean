import Ten.InvolutionTrace
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Embedding
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Involutions on ordered tuples

Theorem `estimate` specializes the fibre inequality to ordered tuples in any
permutation group of degree n. The resulting coefficient is 4(n²+1).
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Involution
variable {G X : Type*} [Group G] [MulAction G X]

def equivFixed (l : ℕ) (u : G) :
    {z : Fin l ↪ X // u • z = z} ≃ (Fin l ↪ {x : X // u • x = x}) where
  toFun z := ⟨fun i => ⟨z.val i,congrArg (fun v : Fin l ↪ X => v i) z.property⟩,
    fun _ _ e => z.val.injective (congrArg Subtype.val e)⟩
  invFun z := ⟨⟨fun i => (z i).val,fun _ _ e => z.injective (Subtype.ext e)⟩,by
    apply Function.Embedding.ext
    intro i
    exact (z i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixed_embedding [Fintype X] (l : ℕ) (u : G) :
    fixedCount (Fin l ↪ X) u = (fixedCount X u).descFactorial l := by
  unfold fixedCount
  rw [← Fintype.card_subtype, Fintype.card_congr (equivFixed l u),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype]

def keep (u v : G) (r : ℝ) := if (u⁻¹*v)^2 ≠ 1 then r else 0

variable {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))

theorem size_bound (hn : 0 < n) : Fintype.card H < 2^(n*n) := by
  have h (m : ℕ) : m < 2^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      omega
  have h₁ : Fintype.card H ≤ Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_le_of_injective (fun u : H => u.val) Subtype.val_injective
  rw [Fintype.card_perm, Fintype.card_fin] at h₁
  rw [pow_mul]
  exact (h₁.trans n.factorial_le_pow).trans_lt (Nat.pow_lt_pow_left (h n) hn.ne')

theorem estimate (hn : 0 < n) (l : ℕ) (w : H → ℝ)
    (hw : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1)
    {A : ℝ} (ha : 0 ≤ A) (cap : cosetBound w A) :
    (∑ u, w u * ∑ v, w v * ((fixedCount (Fin n) (u⁻¹*v)).descFactorial l)) ≤
      2 * n.descFactorial l * A + 4 * ((n:ℝ)^2 + 1) *
      ∑ u, w u * ∑ v, keep u v (w v) *
        ((fixedCount (Fin n) (u⁻¹*v)).descFactorial l) := by
  have h := trace w hw total ha cap _ (size_bound H hn) (Fin l ↪ Fin n)
  simpa only [keep, fixed_embedding, Fintype.card_embedding_eq, Fintype.card_fin, Nat.cast_mul,
    pow_two (n:ℝ)] using h

end Ten.Involution
end
#print axioms Ten.Involution.estimate
