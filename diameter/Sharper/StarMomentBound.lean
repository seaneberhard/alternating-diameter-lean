import StarBase

/-! The diagonal in the star second moment has mass exactly 1/n. -/
noncomputable section
open Babai.Alt
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.StarBase
namespace Diameter250.Faster.Independent.StarMomentBound

variable {n r : ℕ} [NeZero n]

/-- A single exceptional entry in a uniform row. -/
theorem row_bound (a : Fin n) (L : Fin n → ℝ) {C D : ℝ}
    (h0 : ∀ b, 0 ≤ L b) (hc : 0 ≤ C) (hd : L a ≤ D)
    (hoff : ∀ b, a ≠ b → L b ≤ C) :
    (unif (Fin n)).ex (fun b => L b ^ r) ≤ C ^ r + D ^ r / (n : ℝ) := by
  calc
    _ ≤ (unif (Fin n)).ex (fun b => C ^ r + if b = a then D ^ r else 0) := by
      apply Law.ex_mono
      intro b
      by_cases h : b = a
      · subst b
        rw [ite_eq_left rfl]
        exact (pow_le_pow_left₀ (h0 a) hd r).trans (le_add_of_nonneg_left (pow_nonneg hc r))
      · rw [ite_eq_right h, add_zero]
        exact pow_le_pow_left₀ (h0 b) (hoff b (Ne.symm h)) r
    _ = _ := by
      rw [Law.ex_add, Law.ex_const, ex_unif]
      simp

variable {P : Type} [Fintype P]

/-- The power cap cancels the diagonal probability. No sign assumptions
on the numerical bounds are needed beyond the stated inequalities. -/
theorem bound (ν : Law (A n)) (F : Arr P n) {A B W : ℝ}
    (h0 : ∀ z a, 0 ≤ F z a)
    (hmean : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ A)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ r ≤ B ^ r * n)
    (hoff : ∀ a b : Fin n, a ≠ b → ν.ex (fun g => Q F (g.val a) (g.val b)) ≤ 4 * A ^ 2) :
    (unif (Fin n)).ex (fun a => (unif (Fin n)).ex fun b =>
      (ν.ex (fun g => Q F (g.val a) (g.val b))) ^ r) ≤
        (4 * A ^ 2) ^ r + (A * B) ^ r := by
  apply Law.ex_le_const
  intro a
  have hm0 : 0 ≤ (unif (Input P n)).ex (fun z => F z a) :=
    Law.ex_nonneg _ _ fun z => h0 z a
  have hA : 0 ≤ A := hm0.trans (hmean a)
  have hw : 0 ≤ W := hm0.trans (Law.ex_le_const _ fun z => hmax z a)
  have hd (b : Fin n) : Q F b b ≤ A * W := by
    unfold Q
    calc
      _ ≤ (unif (Input P n)).ex (fun z => F z b * W) :=
        Law.ex_mono _ fun z => mul_le_mul_of_nonneg_left (hmax z b) (h0 z b)
      _ ≤ _ := by
        rw [Law.ex_mul_const]
        exact mul_le_mul_of_nonneg_right (hmean b) hw
  have hq (b : Fin n) : 0 ≤ ν.ex (fun g => Q F (g.val a) (g.val b)) :=
    ν.ex_nonneg _ fun g => (unif (Input P n)).ex_nonneg _ fun z =>
      mul_nonneg (h0 z (g.val a)) (h0 z (g.val b))
  refine (row_bound (r := r) a _ hq (by positivity : (0 : ℝ) ≤ 4 * A ^ 2)
    (ν.ex_le_const fun g => hd (g.val a)) (hoff a)).trans ?_
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n), mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hW (pow_nonneg hA r)

end Diameter250.Faster.Independent.StarMomentBound
end
