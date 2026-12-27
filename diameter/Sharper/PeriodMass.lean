import ReachPromotion

/-! A proper period is a divisor of the order and its entire colour
class is fixed by a nonidentity power of exponent at most n. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Diameter250.Faster.Independent.PeriodMass
open Diameter250.XIII

variable {n : ℕ} {g : A n}

theorem divisor_count {d : ℕ} (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hd : 0 < d) (ord : d ≤ n^3) :
    Factors.count d ≤ (n:ℝ)^(1/1000:ℝ) := by
  have big : (2:ℝ)^30000 ≤ log ((n^3:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact large.trans (le_mul_of_one_le_left hn.plus.le (by norm_num))
  apply (divisor13 big hd ord).trans
  rw [Nat.cast_pow,← rpow_natCast_mul hn.pos.le]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem proper_periods
    (few : ∀ d : ℕ, 0 < d → d ≤ n → g^d ≠ 1 →
      ((fixed (g^d)).card:ℝ) < (n:ℝ)^(804/1000:ℝ)) :
    ((univ.filter fun x => period g x ≠ orderOf g).card : ℝ) ≤
      Factors.count (orderOf g) * (n:ℝ)^(804/1000:ℝ) := by
  let D := (Factors.divisors (orderOf g)).filter fun d => d ≤ n ∧ d ≠ orderOf g
  have hp := orderOf_pos g
  have cover : (univ.filter fun x => period g x ≠ orderOf g) ⊆ D.biUnion (colour g) := by
    intro x hx
    have hd : period g x ∣ orderOf g := period_dvd.mp (by rw [pow_orderOf_eq_one]; rfl)
    exact mem_biUnion.mpr ⟨period g x,
      mem_filter.mpr ⟨(Factors.mem hp).mpr hd,period_le g x,(mem_filter.mp hx).2⟩,
      mem_colour.mpr rfl⟩
  have per (d : ℕ) (hd : d ∈ D) : ((colour g d).card:ℝ) ≤ (n:ℝ)^(804/1000:ℝ) := by
    obtain ⟨h,top,ne⟩ := mem_filter.mp hd
    have dv := (Factors.mem hp).mp h
    have nontriv : g^d ≠ 1 := fun e => ne (Nat.dvd_antisymm dv (orderOf_dvd_of_pow_eq_one e))
    apply (Nat.cast_le.mpr (card_le_card (colour_fixed (w:=g) (dvd_refl d)))).trans
    exact (few d (Nat.pos_of_dvd_of_pos dv hp) top nontriv).le
  apply (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem bound (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (ord : orderOf g ≤ n^3)
    (few : ∀ d : ℕ, 0 < d → d ≤ n → g^d ≠ 1 →
      ((fixed (g^d)).card:ℝ) < (n:ℝ)^(804/1000:ℝ)) :
    ((univ.filter fun x => period g x ≠ orderOf g).card : ℝ) ≤
      (n:ℝ)^(806/1000:ℝ) ∧ orderOf g ≤ n := by
  have small : ((univ.filter fun x => period g x ≠ orderOf g).card : ℝ) ≤
      (n:ℝ)^(806/1000:ℝ) := by
    apply (proper_periods few).trans
    apply (mul_le_mul_of_nonneg_right (divisor_count hn large (orderOf_pos g) ord)
      (rpow_pos_of_pos hn.pos _).le).trans
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  refine ⟨small,?_⟩
  by_contra! big
  have all : (univ.filter fun x => period g x ≠ orderOf g) = univ :=
    filter_true_of_mem (fun x _ => (lt_of_le_of_lt (period_le g x) big).ne)
  rw [all,card_univ,Fintype.card_fin] at small
  exact small.not_gt ((rpow_lt_rpow_of_exponent_lt hn.one
    (by norm_num : (806/1000:ℝ) < 1)).trans_eq (rpow_one _))

end Diameter250.Faster.Independent.PeriodMass
end
