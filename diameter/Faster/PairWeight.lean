import Thirteen.Account
import Improved.FromGrowth
import Faster.CollisionMass
import Faster.FixPairs

/-! A bound on the sum of the reciprocals of the numbers of reachable pairs. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster
open Classical

private lemma sum_pair_cost {G : Type*} (B : Finset G) (f : G → G → ℝ) (H : ℝ)
    (hH : 0 ≤ H) (diag : ∀ a ∈ B, f a a ≤ (B.card:ℝ) * H)
    (off : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → f a b ≤ H) :
    (∑ a ∈ B, ∑ b ∈ B, f a b) ≤ 2*H*(B.card:ℝ)^2 := by
  have row (a : G) (ha : a ∈ B) : (∑ b ∈ B, f a b) ≤ 2*(B.card:ℝ)*H := by
    calc
      _ ≤ ∑ b ∈ B, (H + if a = b then (B.card:ℝ)*H else 0) := by
        apply sum_le_sum
        intro b hb
        by_cases h : a = b
        · subst b
          rw [if_pos rfl]
          exact (diag a ha).trans (le_add_of_nonneg_left hH)
        rw [if_neg h,add_zero]
        exact off a ha b hb h
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos ha]
        ring
  calc
    _ ≤ ∑ _a ∈ B, 2*(B.card:ℝ)*H := sum_le_sum row
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

variable {n : ℕ} {S : Finset (A n)}

theorem pair_weight (hn : Room n)
    (many : (n:ℝ)^3 ≤ ((ball S ((n:ℝ)^(1/1000:ℝ))).card:ℝ))
    (sep : XIII.Separated804 S ((n:ℝ)^(231/100:ℝ))) :
    ∃ w : Tuples n 2 → ℝ, (∀ x, 0 ≤ w x) ∧
      (∀ x, 1 ≤ w x * ((reachable S x ((n:ℝ)^(1/1000:ℝ))).card:ℝ)) ∧
      (∑ x, w x) ≤ 2*(n:ℝ)^(1608/1000:ℝ) := by
  let r := (n:ℝ)^(1/1000:ℝ)
  let B := ball S r
  let H := (n:ℝ)^(1608/1000:ℝ)
  have hH : 1 ≤ H := one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1608/1000)
  have hp : 0 < (B.card:ℝ) := lt_of_lt_of_le (pow_pos hn.pos 3) many
  have size : (Fintype.card (Tuples n 2):ℝ) ≤ (B.card:ℝ)*H := by
    have top : (Fintype.card (Tuples n 2):ℝ) ≤ (n:ℝ)^2 := by
      rw [tuple_card,←Nat.cast_pow]
      exact Nat.cast_le.mpr (Nat.descFactorial_le_pow n 2)
    exact top.trans ((pow_le_pow_right₀ hn.one.le (by decide : (2:ℕ) ≤ 3)).trans
      (many.trans (le_mul_of_one_le_right hp.le hH)))
  obtain ⟨w,nonneg,lower,mass⟩ := collision_mass_nonneg (X:=Tuples n 2) S r
  refine ⟨w,nonneg,lower,?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [mass]
  refine sum_pair_cost B (fun a b =>
    (((univ : Finset (Tuples n 2)).filter (fun x => a • x = b • x)).card:ℝ))
    H (zero_le_one.trans hH) ?_ ?_
  · intro a _
    refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
    rw [card_univ]
    exact size
  intro a ha b hb ne
  exact fix_pairs hn sep ha hb ne

end Diameter250.Faster
