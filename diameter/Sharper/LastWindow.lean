import ShortTest
import FlatScale
import PowerJoint
import WeightedMove
import WeightedSize

/-! Both comparisons at the last viable exponent use the same short walk. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.LastWindow
open PowerBase PowerBudget FlatScale

def Alternative : Prop :=
  ∀ {n : ℕ} {S : Finset (A n)}, 4 ≤ n → Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ j : ℕ, 20 ≤ j →
    (∃ τ : Law (A n), τ.support ⊆ ball S ((n:ℝ)^2) ∧ PowerBase.Symm τ ∧
      Gap τ (Tuples n 2) (1/(128*(j:ℝ)))) ∨ Flat S j

def First : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
    ShortTest.Inputs ShortTest.specific b V → Gap (W₀ b V) (Tuples n (10^8)) c

def Second (x : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b V : Law (A n)},
    NeedsMixing S → b.support ⊆ ball S ((K n x : ℝ)*(n:ℝ)^2) →
    (∀ g, b.mass g ≤ exp (-(K n x : ℝ)/10)) →
    (RandomPrefix.asMean V).Mixes (Tuples n (10^8)) (precision n (10^8)) →
    Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^(x-3/1000000)⌉₊) (1/896)

theorem window (alt : Alternative) (first : First) {x : ℝ}
    (lo : 9070/100000 ≤ x) (hi : x ≤ 11/100) (second : Second x) : FlatScale.Window x := by
  obtain ⟨c,hc,hu,start⟩ := first
  unfold Second at second
  unfold FlatScale.Window
  filter_upwards [eventually_room, eventually_ge_atTop (10^8:ℕ), start, second,
    eventually_log (8 / cp (10^8) (ck c) (1/896)), combine_five, finish_five]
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
  obtain ⟨τ,sτ,hτ,pair⟩ := (alt (by omega) gen _ (hK.trans mono)).resolve_right stop
  have supp := FlatScale.cap sζ dom
  have moving := WeightedMove.moving far (by positivity)
    (WeightedSize.radius hn (by linarith only [hi] : x ≤ 1)) supp
  rw [← Real.rpow_natCast]
  apply finish gen
  refine PowerJoint.start hn lo hi (by norm_num) large (by omega) mono rfl hc hu
    (by norm_num : (0:ℝ) < 1/896) (by norm_num) price hζ hτ sζ sτ dom pair ?_ ?_
  · intro V mix
    apply small
    refine ⟨fun g => (atom g).trans ?_,?_,mix⟩
    · change _ ≤ exp (-((n:ℝ)^(9070/100000:ℝ))/10)
      have le : (n:ℝ)^(9070/100000:ℝ) ≤ (K n x:ℝ) :=
        (rpow_le_rpow_of_exponent_le hn.one.le lo).trans (Nat.le_ceil _)
      exact exp_le_exp.mpr (by linarith only [le])
    ·
      intro g hg h hh ne
      change (1/5:ℝ) * n ≤ _
      linarith only [moving g hg h hh ne]
  · intro V mix
    exact grow far supp atom mix

end Diameter250.Faster.Independent.LastWindow
end
