import SpeedPair
import SpeedStart
import SpeedSplit

/-! Trade pair transport against the required logarithmic volume.
The radius of one step follows the available pair radius. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.SpeedBalls
open PowerBase PowerBudget FlatScale WideRadius

theorem by_law {u v : ℝ} (nneg : 0 ≤ u) (top : u ≤ 2)
    (lo : 1/100 ≤ v) (hi : v ≤ 1) (cover : u+y ≤ v+2)
    (pay : SpeedStart.Price u v) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b : Law (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    b.support ⊆ ball S ((n:ℝ)^(u+y)) →
    (∀ g, b.mass g ≤ exp (-(K n v:ℝ)/10)) → diam S ≤ (n:ℝ)^5 := by
  let cfg : ShortTest.Settings := ⟨v,1/5,by linarith only [lo],by norm_num,by norm_num⟩
  obtain ⟨c,hc,hu,start⟩ := ShortLists.fixed cfg (10^8)
  have second := WeightedScale.lift (η:=9/10000000) (a:=v-1/1000000) (x:=v)
    (k:=10^8) (by linarith only [lo]) hi (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  have flat := FinerBalls.by_law
  unfold FlatScale.At at flat
  filter_upwards [eventually_room, eventually_ge_atTop (10^8:ℕ), start, second,
    eventually_log (8 / cp (10^8) (ck c) (1/896)), combine_five, finish_five, flat]
    with n hn large small grow price trivialCase finish ready
  intro S b gen reach sb atom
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
  by_cases ok : Flat S (K n x)
  · exact ready gen ok
  have htop : (n:ℝ)^u ≤ (n:ℝ)^2 := by
    rw [← Real.rpow_ofNat (n:ℝ) 2]
    exact rpow_le_rpow_of_exponent_le hn.one.le top
  obtain ⟨τ,sτ,hτ,gap⟩ := SpeedPair.gap (by omega) hK htop reach ok
  have pair : Gap τ (Tuples n 2) (1/(128*(H n:ℝ))) := by
    intro f hf
    have h : 0 < (K n x:ℝ) := by exact_mod_cast (show 0 < K n x by omega)
    exact le_trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mono) (by norm_num)))
      (by unfold Babai.energy; positivity)) (gap f hf)
  obtain ⟨ζ,sζ,hζ,control⟩ := SpeedSplit.law hn nneg sb
  have len : (n:ℝ)^(u+y) ≤ (K n v:ℝ)*(n:ℝ)^2 := by
    apply (rpow_le_rpow_of_exponent_le hn.one.le cover).trans
    rw [rpow_add hn.pos, rpow_ofNat]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)
  have supp := sb.trans (ball_mono (S:=S) len)
  have moving := WeightedMove.moving far (by positivity)
    (WeightedSize.radius hn hi) supp
  rw [← Real.rpow_natCast]
  apply finish gen
  refine SpeedStart.start (x:=v) hn lo hi top pay (by norm_num) large
    hH le_rfl (by norm_num [H,K,WideRadius.x]) hc hu (by norm_num : (0:ℝ) < 1/896) (by norm_num)
    price hζ hτ sζ sτ control pair ?_ ?_
  · intro V mix
    apply small
    refine ⟨fun g => (atom g).trans ?_,?_,mix⟩
    · change _ ≤ exp (-((n:ℝ)^v)/10)
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (Nat.le_ceil _)) (by norm_num))
    intro g hg h hh ne
    change (1/5:ℝ) * n ≤ _
    linarith only [moving g hg h hh ne]
  intro V mix
  exact grow far supp atom mix

theorem volume_test {u v : ℝ} (nneg : 0 ≤ u) (top : u ≤ 2)
    (lo : 1/100 ≤ v) (hi : v ≤ 1) (cover : u+y ≤ v+2)
    (pay : SpeedStart.Price u v) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    (K n v:ℝ)/10 ≤ volume S ((n:ℝ)^(u+y)) → diam S ≤ (n:ℝ)^5 := by
  filter_upwards [by_law nneg top lo hi cover pay] with n finish
  intro S gen reach big
  apply finish (b:=Core.words S ((n:ℝ)^(u+y))) gen reach
  · exact (support_unifOn (ball S ((n:ℝ)^(u+y))) ⟨1,one_ball _ _⟩).subset
  intro g
  unfold Core.words
  erw [mass_unifOn]
  split
  · have pos : 0 < ((ball S ((n:ℝ)^(u+y))).card:ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
    rw [one_div, ← Real.exp_log pos, ← Real.exp_neg, Real.exp_le_exp]
    unfold volume at big
    linarith only [big]
  exact (exp_pos _).le


end Diameter250.Faster.Independent.SpeedBalls
end
