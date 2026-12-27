import NextVariable
import TargetTable
import EdgeMain

/-! Pair transport gives a high-order word, with no volume hypothesis. -/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PairStart

theorem witness : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {u : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    100101/100000 ≤ u → u ≤ 2 →
    Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    OrderPromotion.Witness S ((n:ℝ)^(u+15250/100000)) := by
  filter_upwards [eventually_room,NextVariable.opening] with n hn go
  intro S u gen big lo hi pair
  exact OrderPromotion.from_reach hn (go gen big lo hi pair)

theorem ordinary : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(8583/1000:ℝ) < diam S →
    OrderPromotion.Witness S ((n:ℝ)^(17625/10000:ℝ)) := by
  filter_upwards [eventually_room,TargetTable.transport,witness] with n hn move make
  intro S gen big
  have hard : (n:ℝ)^5 < diam S := by
    rw [← rpow_natCast]
    exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) big
  have h := make gen hard (by norm_num) (by norm_num) (move gen big)
  rwa [show (161:ℝ)/100+15250/100000 = 17625/10000 by norm_num] at h

theorem general : RealBound (1080598/100000) := by
  apply uniform_real (by norm_num)
  filter_upwards [eventually_room,ordinary,EdgeMain.witness_bound] with n hn make bound
  intro S gen
  rcases le_or_gt (diam S) ((n:ℝ)^(8583/1000:ℝ)) with done|hard
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have h := bound gen (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (make gen hard)
  rwa [← rpow_add hn.pos,show (904348:ℝ)/100000+17625/10000 = 1080598/100000 by norm_num] at h

end Diameter250.Faster.Independent.PairStart
end
