import Faster.Opening
import ThousandLaw
import TightStart
import FineRampRun

/-!
Use the old opening law once to obtain separation. At the new pair radius
a large ball gives the starting law directly. A small ball gives a law at
the intermediate tuple length, followed by transport to the starting level.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ReachOpen

theorem routes : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(108/10:ℝ) < diam S →
    Level S ((n:ℝ)^(170481/100000:ℝ)) (start n) ∨
    Level S ((n:ℝ)^(16177/10000:ℝ)) (Shuffle.ramp n) := by
  have supply := Faster.tiny_eventually
  unfold TinySupply at supply
  filter_upwards [eventually_tall, Initial.eventually_ample, supply,
    Faster.opening Faster.tiny_eventually, Faster.fixed_exit, SpeedLaw.pair, ThousandLaw.main]
    with n hn amp grow initial fixedExit law liftLaw
  intro S gen bad
  have hard : (n:ℝ)^5 < diam S := by
    rw [← rpow_natCast (n:ℝ) 5]
    exact (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans_lt bad
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt hard
  have tiny := grow gen large
  have sep : XIII.Separated804 S ((n:ℝ)^(231/100:ℝ)) := by
    by_contra fail
    have base := (initial gen).resolve_left bad.not_ge
    apply bad.not_ge
    have lev : Level S ((n:ℝ)^(231/100:ℝ)) (start n) :=
      base.radius (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    apply (fixedExit gen (one_le_rpow hn.one.le (by norm_num)) lev fail).trans
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have reach := Faster.pair_transport hn.toRoom gen tiny sep
  by_cases big : (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(161/100+8981/100000:ℝ))
  · left
    have far : NeedsMixing S := by
      intro h hh ne
      exact lt_of_not_ge (fun few => hard.not_ge (small_fifth_five hn.toRoom gen hh ne few))
    have pair := law gen hard (by norm_num) reach
    have out := liftLaw (d:=161/100+8981/100000) (by norm_num) (by norm_num) far big pair
    rwa [show (161:ℝ)/100+8981/100000+5/1000 = 170481/100000 by norm_num] at out
  right
  have small := lt_of_not_ge big
  have far := Quarter.quarter hn.toRoom gen hard.not_ge
  have width := TightStart.quick_width hn amp tiny far le_rfl (by norm_num) small reach
  have normal : Later.Rich S (n:ℝ) := le_trans tiny
    (volume_le (ball_mono (rpow_le_self_of_one_le hn.one.le (by norm_num))))
  have rad : (n:ℝ)^(161/100:ℝ) ≤ (n:ℝ)^(161/100+65/10000:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have top : (n:ℝ)^(161/100+65/10000:ℝ) ≤ (n:ℝ)^(21/10:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have charge := (Initial.Tri.cost_quick hn (tiny.small hn.toRoom)).trans rad
  have jump := FineRampRun.from_width_le (e:=1/10000) hn amp gen hard normal far
    rad top charge width (by norm_num)
  rw [← rpow_add hn.pos,
    show (1:ℝ)/10000+(161/100+65/10000) = 161/100+66/10000 by norm_num] at jump
  have out := TightStart.ramp_law hn small jump
  rwa [show (161:ℝ)/100+77/10000 = 16177/10000 by norm_num] at out

theorem opening_for {e v : ℝ} (big : 170481/100000 ≤ v) (low : e + 16177/10000 ≤ v)
    (bridge : ∀ {n : ℕ} {S : Finset (A n)} {r : ℝ}, Tall n → 0 ≤ r →
      Level S r (Shuffle.ramp n) →
      Babai.Reaches (ball S ((n:ℝ)^e*r)) (Tuples n (start n))) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(108/10:ℝ) < diam S →
      Babai.Reaches (ball S ((n:ℝ)^v)) (Tuples n (start n)) := by
  filter_upwards [eventually_tall, routes] with n hn split
  intro S gen bad
  rcases split gen bad with level|level
  · have law := level.radius (rpow_le_rpow_of_exponent_le hn.one.le big)
    intro x g
    exact law.transport (by have := hn.start_low; omega) x (g • x)
  apply (bridge hn (by positivity) level).mono
  apply ball_mono
  rw [← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le low

theorem opening_tight : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(108/10:ℝ) < diam S →
    Babai.Reaches (ball S ((n:ℝ)^(1797/1000:ℝ))) (Tuples n (start n)) :=
  opening_for (e:=179/1000) (by norm_num) (by norm_num) Shuffle.short_ramp

theorem opening : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(108/10:ℝ) < diam S →
    Babai.Reaches (ball S ((n:ℝ)^(1800/1000:ℝ))) (Tuples n (start n)) :=
  opening_for (e:=179/1000) (by norm_num) (by norm_num) Shuffle.short_ramp

end Diameter250.Faster.Independent.ReachOpen
end
