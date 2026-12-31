import RegularCells.Transfer

/-!
# Numerical bounds on the return and on the number of fixed points
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}
open Ten.Reload Ten.Passage.Chain
local notation "Fix" => Ten.Passage.Reduce.fixed

def heavy_point (K : Subgroup (A n)) (x : Fin n) :=
  (n:ℝ)^(0.4645:ℝ) ≤ ((orbit K x).card:ℝ)

def long_period (g : A n) (x : Fin n) :=
  (n:ℝ)^(0.49295:ℝ) ≤ (MulAction.period g x:ℝ)

structure Setting (J H K : Subgroup (A n)) (g : A n) : Prop extends Context J H K where
  hn : 1 ≤ (n:ℝ)
  hg : g ∈ H
  sparse : Sparse g 0.50695
  small : ∀ x, ((orbit H x).card:ℝ) < (n:ℝ)^(0.533:ℝ)

namespace Setting
variable (s : Setting J H K g)
include s

theorem period (x : Fin n) : MulAction.period g x = turns K g x * returning K g x :=
  (factor (s.toContext.across s.hg) x).1

theorem price (h : heavy_point K x) : (turns K g x:ℝ) ≤ (n:ℝ)^(0.04245:ℝ) := by
  have np := zero_lt_one.trans_le s.hn
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos np (0.4645:ℝ))
  have a := (factor (s.toContext.across s.hg) x).2
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [←Nat.cast_mul,←rpow_add np]
  exact (Nat.cast_le.mpr a).trans ((s.sparse _).le.trans
    (rpow_le_rpow_of_exponent_le s.hn (by norm_num)))

theorem turn_pos (x : Fin n) : 0 < turns K g x := by
  have h := Ten.Periods.positive g x
  rw [s.period x] at h
  exact Nat.pos_of_mul_pos_right h

theorem high (h : heavy_point K x) (q : long_period g x) :
    (n:ℝ)^(0.4505:ℝ) ≤ (returning K g x:ℝ) := by
  have np := zero_lt_one.trans_le s.hn
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos np (0.04245:ℝ))
  rw [←rpow_add np,show (0.04245:ℝ)+0.4505 = 0.49295 by norm_num]
  apply le_trans q
  rw [s.period,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (s.price h) (by positivity)

theorem upper (x : Fin n) : ((cell H K x).card:ℝ) ≤ (n:ℝ)^(0.533:ℝ) :=
  (Nat.cast_le.mpr (card_le_card (show cell H K x ⊆ orbit H x from inter_subset_left))).trans
    (s.small x).le

theorem low (x : Fin n) : (returning K g x:ℝ) ≤ (n:ℝ)^(0.533:ℝ) :=
  (Nat.cast_le.mpr (Nat.le_of_dvd (card_pos.mpr ⟨x,(partition_cell _ _).1 _⟩)
    (s.toContext.divides x (Subgroup.zpowers_le.mpr s.hg)))).trans (s.upper x)

theorem missing (h : heavy_point K x) (q : long_period g x)
    (prime : p.Prime) (hb : b ∈ J) (pow : b^p = 1)
    (miss : p ∉ (marker J K g x).primeFactors) :
    (n:ℝ)^(0.32:ℝ) ≤ ((orbit J x ∩ Fix b).card:ℝ) := by
  have np := zero_lt_one.trans_le s.hn
  have e : ¬ p ∣ marker J K g x := fun t => miss (Nat.mem_primeFactors.mpr
    ⟨prime,t,(positive _ _ _ _).ne'⟩)
  have z := transport_bound s.toContext s.hg prime hb pow e
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos np (0.533:ℝ))
  rw [←rpow_add np]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.upper x)
    (Nat.cast_nonneg (α:=ℝ) (orbit J x ∩ Fix b).card))
  have y : ((returning K g x):ℝ)^2 ≤ ((orbit J x ∩ Fix b).card:ℝ)*(cell H K x).card := by
    exact_mod_cast z
  refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) (s.high h q) 2).trans y)
  rw [←rpow_mul_natCast np.le]
  exact rpow_le_rpow_of_exponent_le s.hn (by norm_num)

#print axioms price
#print axioms high
#print axioms missing
end Setting
end RegularCells
end
