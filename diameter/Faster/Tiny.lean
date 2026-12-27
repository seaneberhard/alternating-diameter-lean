import Improved.Main

/-! The growth certificate at radius n^(1/1000) loses a constant factor.
The excess of the growth exponent over 29/10 absorbs this factor. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster

def TinySupply : Prop :=
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ) < diam S →
        Later.Rich S ((n:ℝ)^(1/1000:ℝ))

lemma tiny_eventually : TinySupply := by
  unfold TinySupply
  let C := powerCoefficient * (1/1000:ℝ)^powerExponent
  have c : 0 < C := mul_pos BGT.Gap.Power.certified_endpoint.{0}.positive
    (rpow_pos_of_pos (by norm_num) _)
  let δ : ℝ := powerExponent - 29/10
  have p : 0 < δ := by norm_num [δ,powerExponent]
  filter_upwards [eventually_room,eventually_log ((C⁻¹)^(δ⁻¹))] with n hn high
  intro S gen large
  have a := rpow_le_rpow (by positivity) high p.le
  rw [rpow_inv_rpow (by positivity) p.ne'] at a
  have b : 1 ≤ C * log (n:ℝ)^δ := by rwa [mul_comm,← inv_le_iff_one_le_mul₀ c]
  have low : 1 ≤ (n:ℝ)^(1/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have up : (n:ℝ)^(1/1000:ℝ) ≤ n := rpow_le_self_of_one_le hn.one.le (by norm_num)
  apply le_trans _ (endpoint_growth n (by have := hn.size; omega) S gen _ low (up.trans_lt large))
  rw [Real.log_rpow hn.pos,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/1000) hn.plus.le,
    ← mul_assoc]
  apply (le_mul_of_one_le_left (rpow_pos_of_pos hn.plus (29/10)).le b).trans
  rw [mul_assoc,← rpow_add hn.plus,show δ+29/10=powerExponent by unfold δ; ring]

end Diameter250.Faster
end
