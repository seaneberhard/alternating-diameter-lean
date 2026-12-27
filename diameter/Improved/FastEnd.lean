import Improved.Factor
import Improved.Window
import Improved.Close

/-!
# Completing the faster terminal argument

The number of independent copies of a single measure is enough.  This
avoids an additional rounding cost and works for arbitrary real weights.
-/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Fast
variable {n t : ℕ} {a p : ℝ}

/-- Bound the number of steps before using the weighted square estimate. -/
theorem end_cost_quick {b : ℝ} (ha : 1/10^11 ≤ a)
    (hb : 20073/10000 * log (1/a) + 1/10000 ≤ b)
    (lo : 10001/10000 ≤ b) (hp : (10001/10000+b)/2+1/10000 ≤ p) :
    ∀ᶠ n : ℕ in atTop, EndCost n a p := by
  obtain ⟨m,_,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb (65537*(m:ℝ)) (by norm_num : (0:ℝ)<1/10000),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro t S r gen hr past hl level
  have ready : Ready n t := by
    unfold Ready
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := climb hn past ready 1
  obtain ⟨-,μ,mixes⟩ := level
  have ht := past.two_le
  have hs := hn.size
  have m0 := liftLaw_mixes past.le (precision_lt (by omega) (by omega)).le mixes
  let η := symmetrize (liftLaw μ)^q
  have m1 : Mixes η (n/3) := all _ (positiveDefinite_symmetrize _) (by rw [pow_one];exact Walk.mix_symm m0)
  have u := whole n (by have := hn.size;omega) (List.replicate m η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  unfold η at u
  rw [←pow_mul] at u
  apply Walk.cover hn gen hr (fun _ hg => liftLaw_support μ hg) u
    ((div_lt_one hn.pos).mpr big) _ lo hp
  have num := factor_count past (lt_of_lt_of_le (by norm_num) ha) hl hq
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg m)).trans
  rw [mul_comm 65537, mul_assoc]
  apply (mul_le_mul_of_nonneg_left small (by positivity)).trans
  rw [←rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le hb

theorem end_cost {b : ℝ} (ha : 1/10^11 ≤ a)
    (hb : 2012/1000 * log (1/a) + 1/100 ≤ b)
    (lo : 101/100 ≤ b) (hp : (101/100+b)/2+1/100 ≤ p) :
    ∀ᶠ n : ℕ in atTop, EndCost n a p := by
  exact end_cost_quick (b:=b) ha (by linarith only [hb,lo])
    (by linarith only [lo]) (by linarith only [hp])

theorem quick_cost : ∀ᶠ n : ℕ in atTop, EndCost n aFix 8 :=
  end_cost (p:=8) (by norm_num [aFix] : 1/10^11 ≤ aFix)
    (by linarith only [log_aFix] : 2012/1000*log (1/aFix)+1/100 ≤ 145/10)
    (by norm_num) (by norm_num)

theorem exits_fast : ∀ᶠ n : ℕ in atTop, Exits n (12663/1000) := by
  have h := end_cost (p:=12653/1000) (by norm_num [aVol] : 1/10^11 ≤ aVol)
    (by linarith only [log_aVol] : 2012/1000*log (1/aVol)+1/100 ≤ 24274/1000)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_room,h,quick_cost] with n hn x y
  exact exits hn x y y (by norm_num) (by norm_num) (by norm_num)

end Diameter250.Fast
