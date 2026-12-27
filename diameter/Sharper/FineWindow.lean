import FineScale
import FinePower

/-! Extend the smaller-ball result using a finer power comparison.
This file separates the one-third comparison from all other inputs. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.FineWindow
open PowerBase PowerBudget FlatScale

def settings : ShortTest.Settings := ⟨8980/100000, 1/5, by norm_num, by norm_num, by norm_num⟩

def End : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    FineStart.Start S → diam S ≤ (n:ℝ)^(5:ℝ)

theorem window (lastStep : End) (x : ℝ)
    (lo : 8980/100000 ≤ x) (hi : x ≤ 11/100) : FlatScale.Window x := by
  obtain ⟨c,hc,hu,start⟩ := ShortLists.fixed settings (10^8)
  have second := WeightedScale.lift (η:=9/10000000) (a:=x-1/1000000) (x:=x)
    (k:=10^8) (by linarith only [lo]) (by linarith only [hi]) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  unfold End at lastStep
  unfold FlatScale.Window
  filter_upwards [eventually_room, eventually_ge_atTop (10^8:ℕ), start, second,
    eventually_log (8 / cp (10^8) (ck c) (1/896)), combine_five, lastStep]
    with n hn large small grow price trivialCase finish
  intro S gen ok stop
  by_cases far : NeedsMixing S
  case neg => exact trivialCase gen (fun h => (far h).elim)
  obtain ⟨ζ,b,sζ,hζ,dom,atom⟩ := ok
  have hK : 20 ≤ K n x := by
    have many : 20 ≤ log (n:ℝ)^10 :=
      (show 20 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    have h := many.trans (hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [lo] : (1:ℝ)/10^12 ≤ x)).trans (Nat.le_ceil _)))
    exact_mod_cast h
  have mono : K n x ≤ K n (x+1/100000) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
  obtain ⟨τ,sτ,hτ,pair⟩ := (SmallerBalls.dichotomy (by omega) gen _ (hK.trans mono)).resolve_right stop
  have supp := FlatScale.cap sζ dom
  have moving := WeightedMove.moving far (by positivity)
    (WeightedSize.radius hn (by linarith only [hi] : x ≤ 1)) supp
  rw [← Real.rpow_natCast]
  apply finish gen
  refine FinePower.start hn lo hi (by norm_num) large (by omega) mono rfl hc hu
    (by norm_num : (0:ℝ) < 1/896) (by norm_num) price hζ hτ sζ sτ dom pair ?_ ?_
  · intro V mix
    apply small
    refine ⟨fun g => (atom g).trans ?_,?_,mix⟩
    · change _ ≤ exp (-((n:ℝ)^(8980/100000:ℝ))/10)
      have le : (n:ℝ)^(8980/100000:ℝ) ≤ (K n x:ℝ) :=
        (rpow_le_rpow_of_exponent_le hn.one.le lo).trans (Nat.le_ceil _)
      exact exp_le_exp.mpr (by linarith only [le])
    ·
      intro g hg h hh ne
      change (1/5:ℝ) * n ≤ _
      linarith only [moving g hg h hh ne]
  · intro V mix
    exact grow far supp atom mix


end Diameter250.Faster.Independent.FineWindow
end
