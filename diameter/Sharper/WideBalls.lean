import FinerBalls
import WideEnergy
import WideRadius

/-! Exponent five from volume in the larger ball. Either the original
flat-law theorem finishes, or the short pair walk is available. In the
latter case, compare a uniform sample in the larger ball to random
short pieces of that sample, retaining the original step radius n². -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.WideBalls
open PowerBase PowerBudget FlatScale WideRadius

theorem by_law : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b : Law (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    b.support ⊆ ball S (R n) →
    (∀ g, b.mass g ≤ exp (-(K n x:ℝ)/10)) → diam S ≤ (n:ℝ)^5 := by
  obtain ⟨c,hc,hu,start⟩ := ShortLists.fixed FineWindow.settings (10^8)
  have second := WeightedScale.lift (η:=9/10000000) (a:=x-1/1000000) (x:=x)
    (k:=10^8) (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
    (by norm_num) (by norm_num) (by norm_num)
  have flat := FinerBalls.by_law
  have close := FinerBalls.close
  unfold FlatScale.At at flat
  unfold FineWindow.End at close
  filter_upwards [eventually_room, eventually_ge_atTop (10^8:ℕ), start, second,
    eventually_log (8 / cp (10^8) (ck c) (1/896)), combine_five, close, flat]
    with n hn large small grow price trivialCase finish ready
  intro S b gen sb atom
  by_cases far : NeedsMixing S
  case neg => exact trivialCase gen (fun h => (far h).elim)
  have hK : 20 ≤ K n x := by
    have many : 20 ≤ log (n:ℝ)^10 :=
      (show 20 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    have h := many.trans (hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num [x] : 1/10^12 ≤ x)).trans (Nat.le_ceil _)))
    exact_mod_cast h
  have mono : K n x ≤ H n :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : x ≤ x+1/100000))
  have hH : 1 ≤ H n := by omega
  rcases SmallerBalls.dichotomy (by omega) gen _ hK with ⟨τ,sτ,hτ,gap⟩ | alt
  case inr => exact ready gen alt
  have pair : Gap τ (Tuples n 2) (1/(128*(H n:ℝ))) := by
    intro f hf
    have h : 0 < (K n x:ℝ) := by exact_mod_cast (show 0 < K n x by omega)
    exact le_trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mono) (by norm_num)))
      (by unfold Babai.energy; positivity)) (gap f hf)
  obtain ⟨ζ,sζ,hζ,control⟩ := WideRadius.law hn sb
  have supp := sb.trans (ball_mono (S:=S) (WideRadius.radius hn))
  have moving := WeightedMove.moving far (by positivity)
    (WeightedSize.radius hn (by norm_num [x] : x ≤ 1)) supp
  rw [← Real.rpow_natCast]
  apply finish gen
  refine WideEnergy.start (x:=x) hn le_rfl (by norm_num [x]) (by norm_num) large
    hH le_rfl rfl hc hu (by norm_num : (0:ℝ) < 1/896) (by norm_num)
    price hζ hτ sζ sτ control pair ?_ ?_
  · intro V mix
    apply small
    refine ⟨fun g => (atom g).trans ?_,?_,mix⟩
    · change _ ≤ exp (-((n:ℝ)^x)/10)
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (Nat.le_ceil _)) (by norm_num))
    intro g hg h hh ne
    change (1/5:ℝ) * n ≤ _
    linarith only [moving g hg h hh ne]
  intro V mix
  exact grow far supp atom mix

theorem volume_test : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (K n x:ℝ)/10 ≤ volume S (R n) → diam S ≤ (n:ℝ)^5 := by
  filter_upwards [by_law] with n finish
  intro S gen big
  apply finish (b:=Core.words S (R n)) gen
  · exact (support_unifOn (ball S (R n)) ⟨1,one_ball _ _⟩).subset
  intro g
  unfold Core.words
  erw [mass_unifOn]
  split
  · have pos : 0 < ((ball S (R n)).card:ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
    rw [one_div, ← Real.exp_log pos, ← Real.exp_neg, Real.exp_le_exp]
    unfold volume at big
    linarith only [big]
  exact (exp_pos _).le

theorem main : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(8980/100000:ℝ) ≤ volume S ((n:ℝ)^(20449/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room,volume_test] with n hn finish
  intro S gen h
  apply finish gen
  have a : 1 ≤ (n:ℝ)^x := one_le_rpow hn.one.le (by norm_num [x])
  have b : (K n x:ℝ) < (n:ℝ)^x+1 := Nat.ceil_lt_add_one (by positivity)
  have price (u v : ℝ) (hu : 1 ≤ u) (hv : v < u+1) : v/10 ≤ u := by linarith only [hu,hv]
  exact (price _ _ a b).trans h

end Diameter250.Faster.Independent.WideBalls
end
