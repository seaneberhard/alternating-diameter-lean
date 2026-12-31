import Ten.TupleDelete

/-!
# Weighted permutation matrices on ordered injective tuples

Place permutations act by composing on the right with the inverse. The
kernel commutes with all these place permutations for arbitrary weights
on the letter permutations.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {I X : Type*} (Ω : Type*)

def pre (X : Type*) : Perm Ω →* Perm (Ω ↪ X) where
  toFun p := {
    toFun := fun x => (p⁻¹).toEmbedding.trans x
    invFun := fun x => p.toEmbedding.trans x
    left_inv := by
      intro x
      apply Function.Embedding.ext
      intro i
      exact congrArg x (Chains.cancel1 p i)
    right_inv := by
      intro x
      apply Function.Embedding.ext
      intro i
      exact congrArg x (Chains.cancel2 p i) }
  map_one' := rfl
  map_mul' p q := rfl

variable [Fintype I] (w : I → ℝ) (g : I → Perm X)

def matrix : Matrix (Ω ↪ X) (Ω ↪ X) ℝ :=
  Matrix.of (fun x y => ∑ i, if ∀ a, x a = g i (y a) then w i else 0)

theorem matrix_inv (p : Perm Ω) (x y : Ω ↪ X) :
    matrix Ω w g (pre Ω X p x) (pre Ω X p y) = matrix Ω w g x y := by
  unfold matrix
  simp only [Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  have h : (∀ a, pre Ω X p x a = g i (pre Ω X p y a)) ↔ ∀ a, x a = g i (y a) := by
    constructor
    · intro h a
      have e : x (p⁻¹ (p a)) = g i (y (p⁻¹ (p a))) := h (p a)
      rwa [Chains.cancel1] at e
    · exact fun h a => h (p⁻¹ a)
  simp only [h]

variable [Fintype Ω] [DecidableEq Ω] [Fintype X]

def value (p : Perm Ω) := tw (pre Ω X) (matrix Ω w g) p

omit [DecidableEq Ω] in
theorem twisted_count (p : Perm Ω) :
    value Ω w g p = ∑ i, w i * (Fintype.card {x // Good p (g i) x} : ℝ) := by
  unfold value tw matrix
  simp only [Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h (x : Ω ↪ X) : (∀ a, x a = g i (pre Ω X p x a)) ↔ Good p (g i) x := by
    constructor
    · intro h a
      have e : x (p a) = g i (x (p⁻¹ (p a))) := h (p a)
      rwa [Chains.cancel1] at e
    · intro h a
      have e := h (p⁻¹ a)
      rwa [Chains.cancel2] at e
  simp only [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype,mul_comm]

theorem deleted (hw : ∀ i, 0 ≤ w i) (p : Perm Ω) {u : ℕ}
    (hp : p.support.card ≤ u) (hu : u ≤ Fintype.card Ω) :
    0 ≤ value Ω w g p ∧
    value Ω w g p ≤ (Fintype.card X : ℝ) ^ live p u *
      ∑ i, w i * (fixed (g i)).descFactorial (Fintype.card Ω - u) := by
  rw [twisted_count,mul_sum]
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hw i) (by positivity)),?_⟩
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, mul_comm ((Fintype.card X : ℝ) ^ live p u)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast drop_slots p (g i) hp hu) (hw i)

end Ten.Twist

#print axioms Ten.Twist.deleted
