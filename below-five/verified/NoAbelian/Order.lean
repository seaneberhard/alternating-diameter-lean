import NoAbelian.Eliminate

/-!
# An order bound at the orbit scale

When the order is at most n and all orbits are small, a large
order would give too few possible proper periods to cover n letters.
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


theorem period_le (mem : g ∈ H) (x : Fin n) :
    MulAction.period g x ≤ (O H x).card := by
  let f : Fin n → Fin n := fun y => g • y
  have lift (i : ℕ) : f^[i] x = g^i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_smul]
  have z : (range (MulAction.period g x)).card ≤ (O H x).card := by
    refine card_le_card_of_injOn (fun i => f^[i] x) ?_ ?_
    · intro i _
      change f^[i] x ∈ O H x
      rw [lift]
      exact (Ten.LocalBreak.mem_orbit _ _ _).mpr ⟨g^i,H.pow_mem mem i,rfl⟩
    intro i hi j hj e
    have inj := Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=x)
    exact inj (mem_range.mp hi) (mem_range.mp hj) e
  rwa [card_range] at z

theorem misses (H : Subgroup (A n)) (g : A n) (mem : g ∈ H)
    {B R : ℝ} (small : ∀ x, ((O H x).card:ℝ) < B)
    (few : ∀ i : ℕ, (i:ℝ) < B → g^i ≠ 1 → ((Fix (g^i)).card:ℝ) ≤ R)
    (low : 0 ≤ R) (room : ((orderOf g).divisors.card:ℝ)*R < n) :
    (orderOf g:ℝ) ≤ B := by
  by_contra! big
  let D := (orderOf g).divisors
  let Y := fun i : ℕ => if (i:ℝ) < B then Fix (g^i) else ∅
  have cover : (univ : Finset (Fin n)) ⊆ D.biUnion Y := by
    intro x _
    have d : MulAction.period g x ∣ orderOf g := MulAction.pow_smul_eq_iff_period_dvd.mp
      (by rw [pow_orderOf_eq_one,one_smul])
    refine mem_biUnion.mpr ⟨_,Nat.mem_divisors.mpr ⟨d,(orderOf_pos g).ne'⟩,?_⟩
    rw [show Y (MulAction.period g x) = Fix (g^(MulAction.period g x)) from ite_eq_left
      ((Nat.cast_le.mpr (period_le mem x)).trans_lt (small x)),Ten.Passage.Reduce.memFixed]
    change g^(MulAction.period g x) • x = x
    exact MulAction.pow_smul_eq_iff_period_dvd.mpr (dvd_refl _)
  have bound := card_le_card cover |>.trans card_biUnion_le
  rw [card_univ,Fintype.card_fin] at bound
  apply room.not_ge
  refine (Nat.cast_le.mpr bound).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (s:=D) (g:=fun _ => R) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro i hi
  unfold Y
  split_ifs with h
  · apply few i h
    intro e
    have lt := Nat.cast_lt.mp (h.trans big)
    exact lt.not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors hi) (orderOf_dvd_of_pow_eq_one e))
  simpa using low

#print axioms period_le
#print axioms misses
end NoAbelian
end
