import TwoObstacles
import LowClimb

/-!
Use the collision argument of Five with LowClimb.climb at the smaller
initial degree. The single-step support and initial collision sum are
those of SpeedStart and SpeedBalls. This improves the two fixed-letter
thresholds in TwoObstacles without raising the volume requirement.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.AdjustCases

section
open Equiv GroupDiameter Diameter250.Fast
variable {n : ℕ}

private def Launch (S : Finset (A n)) : Prop :=
  ∃ (t m : ℕ) (a c d : ℝ) (μ : Law (Perm (Fin n))),
    PastThreshold n t ∧ 1/1000 ≤ a ∧ a*log (n:ℝ) ≤ log (t:ℝ) ∧
    c ≤ 399/100 ∧ 0 ≤ d ∧ (m:ℝ) ≤ (n:ℝ)^d ∧
    2*c + d + 2000002/1000000 * log (1/a) ≤ 89995/10000 ∧
    (∀ g ∈ μ.support, ∃ v ∈ ball S ((n:ℝ)^c), v.val = g) ∧
    collisions t (symmetrize μ ^ m) ≤ 2

private theorem finish_low : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → Launch S → diam S ≤ (n:ℝ)^(5:ℝ) := by
  obtain ⟨l,_,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb ((10^14+1)*(l:ℝ)) (by norm_num : (0:ℝ)<1/10000),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro S gen h
  obtain ⟨t,m,a,c,d,μ,past,ha,hl,hc,hd,hm,pay,supp,coll⟩ := h
  have ready : LowClimb.Ready n t := by
    unfold LowClimb.Ready
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := LowClimb.climb hn past ready m
  let η := symmetrize μ ^ q
  have m1 : Mixes η (n/3) := all _ (positiveDefinite_symmetrize _) ⟨past.le,coll⟩
  have u := whole n (by have := hn.size;omega) (List.replicate l η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  unfold η at u
  rw [←pow_mul] at u
  rw [show (5:ℝ) = (5-c)+c by ring,rpow_add hn.pos]
  apply Walk.cover (b:=89996/10000-2*c) hn gen (rpow_pos_of_pos hn.pos c).le supp u
    ((div_lt_one hn.pos).mpr big) _ (by linarith only [hc]) (by linarith)
  have num := FineFinish.starting_power past (lt_of_lt_of_le (by norm_num) ha) hl hq
  have first : (m:ℝ)+10^14 ≤ (10^14+1)*(n:ℝ)^d := by
    linarith only [hm,one_le_rpow hn.one.le hd]
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg l)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right first
    (rpow_pos_of_pos hn.pos _).le) (Nat.cast_nonneg l)).trans
  rw [show (10^14+1)*(n:ℝ)^d*(n:ℝ)^(2000002/1000000*log (1/a))*(l:ℝ) =
      (10^14+1)*(l:ℝ)*((n:ℝ)^d*(n:ℝ)^(2000002/1000000*log (1/a))) by ring]
  apply (mul_le_mul_of_nonneg_right small (by positivity)).trans
  rw [← rpow_add hn.pos,← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [pay])

end

section
open PowerBase PowerBudget WideSplit WideEnergy

private def Price (u x : ℝ) : Prop :=
  2*u + (x+89812/1000000) + 2000002/1000000 * log (1/(x-1/1000000)) ≤ 89995/10000

variable {n k K H : ℕ} {x c d : ℝ} {S : Finset (A n)} {ζ τ b : Law (A n)}

private theorem begin_walk (hn : Room n) {u : ℝ} (lo : 1/100 ≤ x) (hi : x ≤ 1)
    (top : u ≤ 2) (pay : Price u x)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hK : 1 ≤ K) (hKH : K ≤ H) (hH : H = ⌈(n:ℝ)^(8981/100000:ℝ)⌉₊)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (big : 8 / cp k (ck c) d ≤ log n)
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (sζ : ζ.support ⊆ ball S ((n:ℝ)^u)) (sτ : τ.support ⊆ ball S ((n:ℝ)^u))
    (hb : Controls b ζ (2*(K:ℝ)))
    (pair : Gap τ (Tuples n 2) (1/(128*(H:ℝ))))
    (first : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) c)
    (second : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^(x-1/1000000)⌉₊) d) :
    Launch S := by
  let t := ⌈(n:ℝ)^(x-1/1000000)⌉₊
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have fix := fixed hn hK hKH hc hζ hτ hb pair first
  have gap := growing hn hk hkn hK hKH hc hc' hd hζ hτ hb fix second
  have hp := cp_pos hk (ck_pos hc) hd
  have le := fixed_le_one (hK.trans hKH) (one_le_pow₀ L (n := 2))
    (cp_le_one hk (ck_pos hc) (ck_le_one hc') hd')
  have damps := PowerBridge.damps (PowerMix.M_symm hζ hτ)
    (PowerMix.M_pos ζ τ) le gap
  obtain ⟨past, lower⟩ := SpeedBudget.past (a := x-1/1000000) hn
    (by linarith only [lo]) (by linarith only [hi])
  have count := SpeedBudget.steps (t := t) hn lo hH rfl hp big
  obtain ⟨ν, support, collision⟩ := PowerFinish.collision (hk.trans hkn) past.le le
    (PowerPrice.M_support sζ sτ) damps (PowerBudget.price hn (hK.trans hKH) t hp)
  exact ⟨t, _, x-1/1000000, u, x+89812/1000000, ν, past, by linarith only [lo],
    lower, by linarith only [top], by linarith only [lo], count, pay, support, collision⟩

end

section
open Finset PowerBase PowerBudget FlatScale WideRadius

private theorem by_law {u v : ℝ} (nneg : 0 ≤ u) (top : u ≤ 2)
    (lo : 1/100 ≤ v) (hi : v ≤ 1) (cover : u+y ≤ v+2)
    (pay : Price u v) :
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
    eventually_log (8 / cp (10^8) (ck c) (1/896)), combine_five, finish_low, flat]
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
  refine begin_walk (x:=v) hn lo hi top pay (by norm_num) large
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

private theorem volume_test {u v : ℝ} (nneg : 0 ≤ u) (top : u ≤ 2)
    (lo : 1/100 ≤ v) (hi : v ≤ 1) (cover : u+y ≤ v+2)
    (pay : Price u v) :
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

end

open SpeedCases

private lemma cost820 : Price (16420/10000) (624/10000) := by
  unfold Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(624/10000-1/1000000))/2^4)
  rw [log_div (by norm_num) (by norm_num),log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test820 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    SpeedCases.Separated S (820/1000) →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16869/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost820
  rw [show (16420:ℝ)/10000 + WideRadius.y = 16869/10000 by norm_num [WideRadius.y]] at step
  filter_upwards [eventually_room,transport (by norm_num : (0:ℝ) ≤ 820/1000), step] with n hn get finish
  intro S gen sep big
  rcases le_or_gt (diam S) (n:ℝ) with done|large
  · exact done.trans (le_self_pow₀ hn.one.le (by decide))
  have pair := get gen large sep
  rw [show (2:ℝ)*(820/1000)+2/1000 = 16420/10000 by norm_num] at pair
  exact finish gen pair big

def Witness {n : ℕ} (S : Finset (A n)) (β : ℝ) : Prop :=
  ∃ g ∈ ball S (2*(n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧
    (n:ℝ)^β < ((fixed g).card:ℝ)

private lemma exists_word {n : ℕ} {S : Finset (A n)} {β : ℝ} (h : ¬ SpeedCases.Separated S β) :
    Witness S β := by
  unfold SpeedCases.Separated at h
  push Not at h
  exact h

theorem remaining_wide : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16869/10000:ℝ)) →
    (Witness S (835/1000) ∧
      Level S ((n:ℝ)^(208981/100000:ℝ)) 2 ∧
      volume S ((n:ℝ)^(26050/10000:ℝ)) < (⌈(n:ℝ)^(1680/10000:ℝ)⌉₊:ℝ)/10) ∨
    (Witness S (820/1000) ∧ SpeedCases.Separated S (835/1000) ∧
      Level S ((n:ℝ)^(176181/100000:ℝ)) 2 ∧
      volume S ((n:ℝ)^(20470/10000:ℝ)) < (⌈(n:ℝ)^(920/10000:ℝ)⌉₊:ℝ)/10) := by
  filter_upwards [eventually_room, SpeedLaw.pair, VolumeTable.test26050,
    VolumeTable.test20470, test820, transport (by norm_num : (0:ℝ) ≤ 835/1000)]
    with n hn law wide narrow done reach
  intro S gen bad big
  by_cases h : SpeedCases.Separated S (835/1000)
  · have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt bad
    have step := reach gen large h
    have lev := law gen bad (by norm_num) step
    rw [show (2:ℝ)*(835/1000)+2/1000+8981/100000 = 176181/100000 by norm_num] at lev
    exact Or.inr ⟨exists_word fun e => bad.not_ge (done gen e big),h,lev,
      lt_of_not_ge fun e => bad.not_ge (narrow gen e)⟩
  have step : Babai.Reaches (ball S ((n:ℝ)^(2:ℝ))) (Tuples n 2) := by
    rw [rpow_ofNat]
    exact fixed_transport gen 2
  have lev := law gen bad le_rfl step
  rw [show (2:ℝ)+8981/100000 = 208981/100000 by norm_num] at lev
  exact Or.inl ⟨exists_word h,lev,lt_of_not_ge fun e => bad.not_ge (wide gen e)⟩

theorem remaining : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16839/10000:ℝ)) →
    (Witness S (835/1000) ∧
      Level S ((n:ℝ)^(208981/100000:ℝ)) 2 ∧
      volume S ((n:ℝ)^(26050/10000:ℝ)) < (⌈(n:ℝ)^(1680/10000:ℝ)⌉₊:ℝ)/10) ∨
    (Witness S (820/1000) ∧ SpeedCases.Separated S (835/1000) ∧
      Level S ((n:ℝ)^(176181/100000:ℝ)) 2 ∧
      volume S ((n:ℝ)^(20470/10000:ℝ)) < (⌈(n:ℝ)^(920/10000:ℝ)⌉₊:ℝ)/10) := by
  filter_upwards [eventually_room, remaining_wide] with n hn ready
  intro S gen bad big
  exact ready gen bad (big.trans (volume_le (ball_mono
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))))


end Diameter250.Faster.Independent.AdjustCases
end
