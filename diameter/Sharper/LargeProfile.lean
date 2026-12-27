import SpeedLaw
/-! No extra pair transport hypothesis is needed for the whole
range of volume tests beginning at n^2.0449. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.LargeProfile
open PowerBase PowerBudget WideSplit WideEnergy FlatScale WideRadius

private theorem short {n : ℕ} (hn : Room n) {x : ℝ} (hx : x ≤ 399/100) :
    2 * (n : ℝ)^x ≤ (n : ℝ)^4 / (12800 * log (n : ℝ)^2) := by
  have hl := hn.plus
  have h : 25600 ≤ log (n : ℝ)^8 :=
    (show 25600 ≤ log (n : ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  have scale : 25600 * log (n : ℝ)^2 ≤ log (n : ℝ)^10 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (log (n : ℝ)))]
  have top := hn.power (by linarith only [hx] : x + 1/10^12 ≤ 4)
  rw [rpow_ofNat] at top
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [top, mul_le_mul_of_nonneg_right scale (rpow_pos_of_pos hn.pos x).le]

section
variable {n k K H : ℕ} {x c d : ℝ} {S : Finset (A n)} {ζ τ b : Law (A n)}

theorem start (hn : Room n) {u : ℝ} (lo : 1/100 ≤ x) (hi : x ≤ 1)
    (top : u ≤ 394/100) (pay : SpeedStart.Price u x)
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
    StartFive S := by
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

theorem lift {R : ℝ} (top : R ≤ 399/100) {x a η : ℝ} {k : ℕ} (ha : 0 < a) (hx : x ≤ 1)
    (sep : a + η < x) (pos : 0 < η) (hk : 2 ≤ k) (price : 20 ≤ ((k:ℝ)-1)*η) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b V : Law (A n)},
      NeedsMixing S →
      b.support ⊆ ball S ((n:ℝ)^R) →
      (∀ g, b.mass g ≤ exp (-(⌈(n:ℝ)^x⌉₊:ℝ)/10)) →
      (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^a⌉₊) (1/896) := by
  filter_upwards [eventually_room, WeightedSize.sizes_pos (k:=k) sep pos ha hx]
    with n hn size
  intro S b V move supp bound mix
  obtain ⟨kn,kt,tu,third,ratio,matching⟩ := size
  have moving := WeightedMove.moving move (by positivity) (short hn top) supp
  have big := hn.size
  exact WeightedGap.gap_law (by omega) hk kn kt tu third matching bound moving price ratio mix

theorem by_law {u v : ℝ} (base : 2 ≤ u) (top : u ≤ 394/100)
    (lo : 1/100 ≤ v) (hi : v ≤ 1)
    (pay : SpeedStart.Price u v) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b : Law (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    b.support ⊆ ball S ((n:ℝ)^(u+y)) →
    (∀ g, b.mass g ≤ exp (-(K n v:ℝ)/10)) → diam S ≤ (n:ℝ)^5 := by
  let cfg : ShortTest.Settings := ⟨v,1/5,by linarith only [lo],by norm_num,by norm_num⟩
  obtain ⟨c,hc,hu,start⟩ := ShortLists.fixed cfg (10^8)
  have upper : u+y ≤ 399/100 := by unfold WideRadius.y; linarith only [top]
  have second := lift upper (η:=9/10000000) (a:=v-1/1000000) (x:=v)
    (k:=10^8) (by linarith only [lo]) hi (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  have flat := FinerBalls.by_law
  unfold FlatScale.At at flat
  filter_upwards [eventually_room, eventually_ge_atTop (10^8:ℕ), start, second,
    eventually_log (8 / cp (10^8) (ck c) (1/896)), combine_five, finish_five, flat]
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
  by_cases ok : Flat S (K n x)
  · exact ready gen ok
  have htop : (n:ℝ)^2 ≤ (n:ℝ)^u := by
    rw [← Real.rpow_ofNat (n:ℝ) 2]
    exact rpow_le_rpow_of_exponent_le hn.one.le base
  obtain ⟨τ,hτ0,hτ,gap⟩ := SpeedPair.gap (by omega) hK le_rfl (fixed_transport gen 2) ok
  have sτ := hτ0.trans (ball_mono (S:=S) htop)
  have pair : Gap τ (Tuples n 2) (1/(128*(H n:ℝ))) := by
    intro f hf
    have h : 0 < (K n x:ℝ) := by exact_mod_cast (show 0 < K n x by omega)
    exact le_trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mono) (by norm_num)))
      (by unfold Babai.energy; positivity)) (gap f hf)
  obtain ⟨ζ,sζ,hζ,control⟩ := SpeedSplit.law hn (by linarith only [base] : 0 ≤ u) sb
  have moving := WeightedMove.moving far (by positivity) (short hn upper) sb
  rw [← Real.rpow_natCast]
  apply finish gen
  refine LargeProfile.start (x:=v) hn lo hi top pay (by norm_num) large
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
  exact grow far sb atom mix

theorem volume_test {u v : ℝ} (base : 2 ≤ u) (top : u ≤ 394/100)
    (lo : 1/100 ≤ v) (hi : v ≤ 1)
    (pay : SpeedStart.Price u v) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (K n v:ℝ)/10 ≤ volume S ((n:ℝ)^(u+y)) → diam S ≤ (n:ℝ)^5 := by
  filter_upwards [by_law base top lo hi pay] with n finish
  intro S gen big
  apply finish (b:=Core.words S ((n:ℝ)^(u+y))) gen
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


end Diameter250.Faster.Independent.LargeProfile
end
