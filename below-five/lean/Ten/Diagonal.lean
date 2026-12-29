import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keeping the error at a single letter on the diagonal

An estimate for the expectation of every test function valued in [0,1]
separates a counting-measure cap, a possible atom at the original letter,
and an arbitrary exceptional mass. The same letter is tested again under
composition. There is no assumption at any of the other letters. This
matters if the prescribed tuple is routed with some errors.
-/
namespace Ten.Diagonal
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

def Test (f : X → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

def Cap (P : (X → ℝ) → X → ℝ) (z : X) (c d D : ℝ) : Prop :=
  ∀ f : X → ℝ, Test f → P f z ≤ c * ∑ x, f x + d * f z + D

structure Markov (P : (X → ℝ) → X → ℝ) : Prop where
  test : ∀ f, Test f → Test (P f)
  sum : ∀ f, ∑ x, P f x = ∑ x, f x

theorem twice {P Q : (X → ℝ) → X → ℝ} {z : X}
    {c d D c' d' D' : ℝ} (hQ : Markov Q) (hd : 0 ≤ d)
    (hp : Cap P z c d D) (hq : Cap Q z c' d' D') :
    Cap (fun f => P (Q f)) z (c+d*c') (d*d') (D+d*D') := by
  intro f hf
  have a := hp (Q f) (hQ.test f hf)
  rw [hQ.sum] at a
  have b := mul_le_mul_of_nonneg_left (hq f hf) hd
  linarith

theorem reset {P : (X → ℝ) → X → ℝ} {z : X} {c d D : ℝ}
    (h : Markov P) (hd : 0 ≤ d) (hp : Cap P z c d D) :
    Cap (fun f => P (P (P f))) z (c*(1+d+d^2)) (d^3) (D*(1+d+d^2)) := by
  have b := twice h (mul_nonneg hd hd) (twice h hd hp hp) hp
  convert b using 1 <;> ring

variable {I : Type*} [Fintype I]

def walk (σ : I → Equiv.Perm X) (p : I → ℝ) (f : X → ℝ) (x : X) :=
  ∑ i, p i * f (σ i x)

theorem walk_markov (σ : I → Equiv.Perm X) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i = 1) : Markov (walk σ p) where
  test f hf x := by
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (hp _) (hf _).1
    · calc
        _ ≤ ∑ i, p i := sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hf _).2
        _ = _ := h
  sum f := by
    simp only [walk]
    rw [sum_comm]
    calc
      _ = ∑ i, p i * ∑ x, f x := by
        apply sum_congr rfl
        intro i _
        rw [← mul_sum, Equiv.sum_comp (σ i) f]
      _ = _ := by rw [← sum_mul,h,one_mul]

/-- Conjugation by a shared prefix. A bad event of probability η
costs only η on the diagonal if the middle permutation fixes that
letter. The middle distribution is allowed to depend on the prefix. -/
theorem shared {P : (X → ℝ) → X → ℝ} (z : X)
    (Q : I → (X → ℝ) → X → ℝ) (σ : I → Equiv.Perm X)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (rel : ∀ f, P f z = ∑ i, p i * Q i (fun x => f ((σ i).symm x)) (σ i z))
    (bad : I → ℝ)
    {c d D η : ℝ} (prob : ∑ i, p i * bad i ≤ η)
    (middle : ∀ i, Cap (Q i) (σ i z) c (d+bad i) D) :
    Cap P z c (d+η) D := by
  intro f hf
  rw [rel]
  calc
    _ ≤ ∑ i, p i * (c * ∑ x, f x + (d + bad i) * f z + D) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      have q := middle i (fun x => f ((σ i).symm x)) (fun _ => hf _)
      rw [Equiv.sum_comp (σ i).symm f, Equiv.symm_apply_apply] at q
      exact q
    _ = c * ∑ x, f x + (d + ∑ i, p i * bad i) * f z + D := by
      simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, h, one_mul]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right prob (hf z).1
      linarith

end
end Ten.Diagonal
#print axioms Ten.Diagonal.reset
#print axioms Ten.Diagonal.walk_markov
#print axioms Ten.Diagonal.shared

