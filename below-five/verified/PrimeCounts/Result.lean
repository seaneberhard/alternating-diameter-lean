import PrimeCounts.Count

/-!
# A criterion excluding a sparse period distribution
-/
open Real Finset Filter Ten.Reload Ten.Passage.Chain Babai.Alt
open scoped Classical
noncomputable section
namespace PrimeCounts
variable {n k q a b t : ℕ} {r : ℝ}

variable {X : Finset (Fin n)} {g : A n} {d u M : Fin n → ℕ}

structure Data (g : A n) (X : Finset (Fin n)) (d u M : Fin n → ℕ) : Prop where
  many : (n:ℝ)/2 ≤ X.card
  period : ∀ x ∈ X, MulAction.period g x = d x*u x
  cost : ∀ x ∈ X, (d x:ℝ) ≤ (n:ℝ)^(0.15:ℝ)
  small : ∀ x ∈ X, (u x:ℝ) ≤ (n:ℝ)^(0.533:ℝ)
  nonzero : ∀ y ∈ X, M y ≠ 0
  bound : ∀ y ∈ X, (M y:ℝ) ≤ (n:ℝ)^(2:ℝ)
  detected : ∀ x ∈ X, ∀ p ∈ (u x).primeFactors,
    ((X.filter fun y => p ∉ (M y).primeFactors).card:ℝ) ≤ (n:ℝ)^(0.90:ℝ)

theorem impossible :
    ∀ᶠ n : ℕ in atTop, ∀ {g : A n} {X : Finset (Fin n)} {d u M : Fin n → ℕ},
      Sparse g 0.50695 → Data g X d u M → False := by
  filter_upwards [Ten.Periods.uniformFactors (by norm_num : (0:ℝ)<0.01)
    (by norm_num : (0:ℝ)<2),shiftPower (by norm_num : (0.93695:ℝ)<1) 5,
    eventually_ge_atTop 1] with n factors room at_least
  intro g X d u M sparse a
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast at_least
  have np := zero_lt_one.trans_le hn
  let p := fun x y => (u x).primeFactors ⊆ (M y).primeFactors
  have row (x : Fin n) (hx : x ∈ X) : ((X.filter fun y => ¬p x y).card:ℝ) ≤
      (n:ℝ)^(0.01:ℝ)*(n:ℝ)^(0.90:ℝ) := by
    apply missed _ (by positivity) (a.detected x hx)
    refine (Nat.cast_le.mpr (primes_le _)).trans (factors _ ?_)
    exact (a.small _ hx).trans (rpow_le_rpow_of_exponent_le hn (by norm_num))
  have col (y : Fin n) (hy : y ∈ X) : ((X.filter fun x => p x y).card:ℝ) ≤
      (n:ℝ)^(0.43:ℝ)*(n:ℝ)^(0.50695:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (price hn (factors _ (a.bound _ hy))) (by positivity))
    apply hits sparse
    intro x hx
    obtain ⟨m,divs⟩ := mem_filter.mp hx
    have h := Ten.Periods.positive g x
    rw [a.period x m] at h ⊢
    exact appears hn (Nat.pos_of_mul_pos_right h) (Nat.pos_of_mul_pos_left h)
      (a.cost _ m) (a.small _ m) (a.nonzero _ hy) divs
  have t := a.many.trans (matrix X p row col (Nat.cast_pos.mp ((half_pos np).trans_le a.many)))
  rw [←rpow_add np,←rpow_add np,show (0.43:ℝ)+0.50695=0.93695 by norm_num] at t
  rw [rpow_one] at room
  linarith only [t,room,np,rpow_le_rpow_of_exponent_le hn
    (show (0.01:ℝ)+0.90 ≤ 0.93695 by norm_num)]

#print axioms impossible
end PrimeCounts
end
