import FixedFree

/-!
A starting law for every generating set of diameter greater than n^5.
The pair transport supplied by FixedFree is sufficient on both sides
of the volume test at radius n^1.844.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.UniversalStart

variable {n : ℕ} {S : Finset (A n)}

private lemma low (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (tiny : Later.Rich S ((n:ℝ)^(1/1000:ℝ)))
    (small : volume S ((n:ℝ)^(1844/1000:ℝ)) < (n:ℝ)^(1/1000:ℝ))
    (reach : Babai.Reaches (ball S ((n:ℝ)^(1640/1000:ℝ))) (Tuples n 2)) :
    Level S ((n:ℝ)^(1844/1000:ℝ)) (start n) := by
  have far := Quarter.quarter hn.toRoom gen hard.not_ge
  have early : volume S ((n:ℝ)^(1640/1000+8981/100000:ℝ)) < (n:ℝ)^(1/1000:ℝ) :=
    (volume_le (ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))).trans_lt small
  have width := RampStart.quick_width (u:=1640/1000) hn amp tiny far
    (by norm_num) (by norm_num) early reach
  have rad : (n:ℝ)^(161/100:ℝ) ≤ (n:ℝ)^(1640/1000+14/1000:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have cap : (n:ℝ)^(1640/1000+14/1000:ℝ) ≤ (n:ℝ)^(21/10:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have charge := (Initial.Tri.cost_quick hn (tiny.small hn.toRoom)).trans rad
  have normal : Later.Rich S (n:ℝ) := le_trans tiny
    (volume_le (ball_mono (rpow_le_self_of_one_le hn.one.le (by norm_num))))
  have jump := RampRun.from_width hn amp gen hard normal far rad cap charge width
  rw [←rpow_add hn.pos,show (6:ℝ)/1000+(1640/1000+14/1000) =
    1640/1000+20/1000 by norm_num] at jump
  have ramp := RampStart.ramp_law hn early jump
  have arrived := Shuffle.short_ramp hn (by positivity) ramp
  rw [←rpow_add hn.pos,show (179:ℝ)/1000+(1640/1000+23/1000) = 1842/1000 by norm_num] at arrived
  have delayed : volume S ((n:ℝ)^(1844/1000-8981/100000+8981/100000:ℝ)) <
      (n:ℝ)^(1/1000:ℝ) := by
    rw [sub_add_cancel]
    exact small
  exact RampStart.mix_at (u:=1844/1000-8981/100000) (d:=1842/1000) (e:=1844/1000)
    hn delayed (by have := hn.start_low; omega) le_rfl (by norm_num) (by norm_num) arrived

theorem main : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    Level S ((n:ℝ)^(185/100:ℝ)) (start n) := by
  have supply := Faster.tiny_eventually
  unfold TinySupply at supply
  filter_upwards [eventually_tall,Initial.eventually_ample,supply,FixedFree.ranges,
    SpeedLaw.pair,ThousandLaw.main] with n hn amp growth clear law liftLaw
  intro S gen hard
  have reach := (clear gen hard).2.2.2
  by_cases big : (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(1844/1000:ℝ))
  · have far : NeedsMixing S := by
      intro h hh ne
      exact lt_of_not_ge (fun few => hard.not_ge (small_fifth_five hn.toRoom gen hh ne few))
    have pair := law (u:=1640/1000) gen hard (by norm_num) reach
    have level := liftLaw (d:=1844/1000) (by norm_num) (by norm_num) far big
      (pair.radius (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
    exact level.radius (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt hard
  exact (low hn amp gen hard (growth gen large) (lt_of_not_ge big) reach).radius
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

end Diameter250.Faster.Independent.UniversalStart
end
