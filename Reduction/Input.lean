import Reduction.Volume

/-!
# Substituting a growth exponent

The growth assumption is a hypothesis on each particular marking. It
is only used when the supplied ball is proper. No hypothesis at all is
made for the finitely many trivial groups.
-/

open Real Vtlean.NonVN
noncomputable section
namespace Babai
open Alt

def GrowthAt {n : ℕ} (S : Finset (A n)) (c α : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → R < diam S → c * (log R)^α ≤ volume S R

theorem alternating_substitution :
    ∃ a : ℝ, 1 ≤ a ∧ ∃ d : ℕ, ∀ c α : ℝ, 0 < c → 0 < α →
    ∀ n ≥ 3, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
      GrowthAt S c α →
      diam S ≤ (n:ℝ)^d * exp ((a/c)^α⁻¹ * (log (n:ℝ))^(2/α)) := by
  obtain ⟨a,h,d,reduce⟩ := alternating_volume_reduction
  refine ⟨a,h,d,?_⟩
  intro c α hc hα n n3 S gen gr
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hl := log_nonneg n1
  have ha : 0 < a := zero_lt_one.trans_le h
  let L := log (n:ℝ)
  have p : 0 ≤ L := hl
  have t : (a/c)^α⁻¹ * (log (n:ℝ))^(2/α) = ((a/c)*L^2)^α⁻¹ := by
    rw [mul_rpow (by positivity) (sq_nonneg L),div_eq_mul_inv (2:ℝ),
      rpow_mul hl,Real.rpow_two]
  rw [t]
  let R := exp (((a/c)*L^2)^α⁻¹)
  have hr : 1 ≤ R := Real.one_le_exp (by positivity)
  rcases lt_or_ge R (diam S) with less|done
  · apply reduce n n3 S gen R hr
    apply le_trans _ (gr R hr less)
    unfold R
    rw [log_exp,Real.rpow_inv_rpow (by positivity) hα.ne',←mul_assoc,
      mul_div_cancel₀ _ hc.ne']
  exact done.trans (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ n1))

/-- The precise cost of substituting the 4/3 estimate into the permutation argument. -/
theorem alternating_four_thirds (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 3, ∀ S : Finset (A n),
    Subgroup.closure (S : Set (A n)) = ⊤ →
    GrowthAt S c (4/3) → diam S ≤ exp (C * (log (n:ℝ))^(3/2:ℝ)) := by
  obtain ⟨a,h,d,red⟩ := alternating_substitution
  have ha : 0 < a := zero_lt_one.trans_le h
  refine ⟨d+(a/c)^(3/4:ℝ),by positivity,?_⟩
  intro n n3 S gen gr
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 1 ≤ log (n:ℝ) := log_three.trans (Real.log_le_log (by norm_num)
    (by exact_mod_cast n3))
  have power : log (n:ℝ) ≤ (log (n:ℝ))^(3/2:ℝ) :=
    Real.self_le_rpow_of_one_le hl (by norm_num)
  have r := red c (4/3) hc (by norm_num) n n3 S gen gr
  rw [show ((4:ℝ)/3)⁻¹ = 3/4 by norm_num,show (2:ℝ)/(4/3) = 3/2 by norm_num] at r
  refine r.trans ?_
  rw [add_mul,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left power (Nat.cast_nonneg d))
  rwa [exp_nat_mul,exp_log np] at hh

/-- The square estimate needed only for alternating groups. -/
theorem alternating_from_square (c : ℝ) (hc : 0 < c) :
    ∃ C : ℕ, ∀ n ≥ 3, ∀ S : Finset (A n),
    Subgroup.closure (S : Set (A n)) = ⊤ →
    GrowthAt S c 2 → (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C := by
  obtain ⟨a,_,d,red⟩ := alternating_substitution
  refine ⟨⌈(d:ℝ)+(a/c)^(2:ℝ)⁻¹⌉₊,?_⟩
  intro n n3 S gen gr
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have np := zero_lt_one.trans_le n1
  have r := red c 2 hc (by norm_num) n n3 S gen gr
  rw [div_self (by norm_num : (2:ℝ) ≠ 0), Real.rpow_one, mul_comm _ (log (n:ℝ)),
    exp_mul, exp_log np, ←Real.rpow_natCast, ←Real.rpow_add np] at r
  have u := r.trans (rpow_le_rpow_of_exponent_le n1 (Nat.le_ceil _))
  rw [rpow_natCast,← Nat.cast_pow] at u
  exact Nat.cast_le.mp u

end Babai
