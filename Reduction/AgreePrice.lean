import Reduction.AgreeBase

/-! True hits dominate the agreement threshold even after ambiguous rows
are subtracted. The same collision estimate works at every agreement scale. -/
noncomputable section
open Real
namespace Babai.Alt.Agreement
open Tails
variable {n d : ℕ} {a ρ ξ : ℝ}

theorem score_price (hn : 1 ≤ n) (_ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ξ*d = a/4) (hr : 16 ≤ ρ*d) (u : 2 ≤ (n:ℝ)^ξ)
    (w : 8 ≤ (n:ℝ)^(ρ/8)) (v : 8 ≤ (n:ℝ)^(a/2)) :
    2*(n:ℝ)^(1-a) + 1 < (n:ℝ)*((listLoss n ξ/2)^d - (n:ℝ)*(8*(listAtom n ρ)⁻¹/n)^d) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have e : (n:ℝ)^(-2*ξ) ≤ listLoss n ξ/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    refine (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq ?_
    rw [← rpow_add p,show -2*ξ+ξ = -ξ by ring]
    rfl
  have large : 8*(n:ℝ)^(1-a) ≤ (n:ℝ)*(listLoss n ξ/2)^d := by
    refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) e d) p.le)
    rw [← rpow_add p,← rpow_mul_natCast p.le,mul_assoc (-2),hs]
    conv_rhs => lhs;rw [← rpow_one (n:ℝ)]
    rw [← rpow_add p,show a/2+(1-a) = 1 + -2*(a/4) by ring]
  have nn : 1 ≤ (n:ℝ)^(1-a) :=
    one_le_rpow (Nat.one_le_cast.mpr hn) (sub_nonneg.mpr ha1)
  rw [mul_sub]
  linarith only [large,nn,collision_price hn hr w]

end Babai.Alt.Agreement
end
