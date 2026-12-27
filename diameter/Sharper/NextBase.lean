import ReachOpen

/-!
Budget for a variable pair radius. As in ThousandLaw, split at a fixed
positive power of n. Here that power is 1/100000. The small-volume branch
keeps the pair radius through the estimates of TightStart and FineRampRun.
The initial anchor resides at n^(1/1000) and costs at most 6 n^(1.001).
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.NextBase.High
open PowerBase

variable {n k : ℕ} {S B : Finset (A n)} {d δ : ℝ}

private lemma transfer (μ : Babai.Law B) (h : μ.Mixes (Tuples n k) (precision n k)) :
    (JointWords.words μ).support ⊆ B ∧
    (RandomPrefix.asMean (JointWords.words μ)).Mixes (Tuples n k) (precision n k) := by
  classical
  constructor
  · intro g hg
    by_contra miss
    rw [Law.mem_support, JointWords.words, Law.mass_ofFinset, ite_eq_right miss] at hg
    exact hg rfl
  intro f hf x
  change |(JointWords.words μ).ex (fun g => f (g • x)) - Babai.unif f| ≤ _
  rw [JointWords.words_ex]
  exact h f hf x

private lemma small_power (hn : Room n) :
    (⌈log (n:ℝ)^7⌉₊:ℝ) ≤ (n:ℝ)^(1/100000:ℝ) := by
  have l : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have s := Nat.ceil_lt_add_one (show 0 ≤ log (n:ℝ)^7 by positivity)
  apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (1:ℝ)/10^12 ≤ 1/100000)))
  have a : 2 ≤ log (n:ℝ)^3 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.L]).trans (le_self_pow₀ l (by decide))
  linarith only [s, one_le_pow₀ l (n:=7),
    mul_le_mul_of_nonneg_right a (show 0 ≤ log (n:ℝ)^7 by positivity)]

private lemma level (hn : Room n) (hk : k ≤ start n)
    (pos : 0 < δ) (one : δ ≤ 1) (price : 22/δ ≤ log (n:ℝ))
    {b : Law (A n)} (supp : b.support ⊆ ball S ((n:ℝ)^d))
    (gap : Gap (BuildWalk.step b) (Tuples n k) δ) :
    Level S ((n:ℝ)^(d+1/100000)) k := by
  let W := BuildWalk.step b
  have rev : PowerBase.Symm W := BuildWalk.reversible b
  have half : Gap (M W W) (Tuples n k) (δ/2) := by
    intro f hf
    rw [PowerMix.D_M]
    have w : δ * Babai.energy f ≤ D W f := gap f hf
    linarith only [w]
  have kn := hn.toLarge.room hk
  have l := hn.plus
  have fee : 11*(k:ℝ)*log (n:ℝ) ≤ (⌈log (n:ℝ)^7⌉₊:ℝ)*(δ/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (half_pos pos).le)
    have a : (k:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr hk).trans hn.toLarge.start_le
    have c := (div_le_iff₀ pos).mp price
    linarith only [mul_le_mul_of_nonneg_right a l.le,
      mul_le_mul_of_nonneg_right c (show 0 ≤ log (n:ℝ)^6 by positivity)]
  have law := PowerDamp.mixes (by omega : 1 ≤ n) (by omega : k ≤ n) rev rev
    (by linarith only [one] : δ/2 ≤ 1) half fee
  refine ⟨kn,_,law.enlarge ?_⟩
  have sw : W.support ⊆ ball S ((n:ℝ)^d) := BuildWalk.step_support supp
  apply (SpeedLaw.support (rpow_pos_of_pos hn.pos d).le (PowerPrice.M_support sw sw) _).trans
  apply ball_mono
  rw [Real.rpow_add hn.pos, mul_comm ((n:ℝ)^d)]
  exact mul_le_mul_of_nonneg_right (small_power hn) (by positivity)

private lemma product {b V : Law (A n)} (hn : Room n)
    (sb : b.support ⊆ ball S ((n:ℝ)^d))
    (sv : V.support ⊆ ball S ((n:ℝ)^(d+1/100000))) :
    (conv b V).support ⊆ ball S ((n:ℝ)^(d+4/100000)) := by
  have u : (n:ℝ)^d ≤ (n:ℝ)^(d+1/100000) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith)
  have a : 2 ≤ (n:ℝ)^(3/100000:ℝ) := by
    have l : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
    exact (show 2 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      ((le_self_pow₀ l (by decide : (10:ℕ) ≠ 0)).trans
        (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
  intro g hg
  obtain ⟨x,hx,h⟩ := Law.mem_support_bind.mp hg
  obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp h
  refine ball_mono ?_ (mem_ball_mul (by positivity) (by positivity) (sb hx) (sv hy))
  rw [show d+4/100000 = 3/100000 + (d+1/100000) by ring]
  conv_rhs => rw [Real.rpow_add hn.pos]
  linarith only [u,mul_le_mul_of_nonneg_right a (rpow_pos_of_pos hn.pos (d+1/100000)).le]

private theorem lift (k : ℕ) (hk : 5000000 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {d : ℝ},
    1 ≤ d → d ≤ 21/10 → NeedsMixing S →
    (n:ℝ)^(1/100000:ℝ) ≤ volume S ((n:ℝ)^d) →
    Level S ((n:ℝ)^d) 2 → Level S ((n:ℝ)^(d+5/100000)) (start n) := by
  let cfg : ShortTest.Settings := ⟨1/100000,1/5,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨c,hc,hu,startGap⟩ := ShortLists.fixed cfg k
  have sizes := WeightedSize.sizes_pos (k:=k) (a:=1/1000000) (b:=1/100000)
    (η:=5/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_room, eventually_log (22/c), startGap, sizes,
    eventually_log ((k:ℝ)+1)] with n hn price fixedGap scale kl
  intro S d _ hi far big pair
  let R := (n:ℝ)^d
  let b := Core.words S R
  have sb : b.support ⊆ ball S R := (support_unifOn (ball S R) ⟨1,one_ball _ _⟩).subset
  have atom (g : A n) : b.mass g ≤ exp (-(⌈(n:ℝ)^(1/100000:ℝ)⌉₊:ℝ)/10) := by
    unfold b Core.words
    erw [mass_unifOn]
    split
    · have p : 0 < ((ball S R).card:ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
      rw [one_div, ← Real.exp_log p, ← Real.exp_neg, Real.exp_le_exp]
      change _ ≤ Real.log ((ball S R).card:ℝ) at big
      have one : 1 ≤ (n:ℝ)^(1/100000:ℝ) := one_le_rpow hn.one.le (by norm_num)
      have round := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1/100000:ℝ) by positivity)
      linarith only [big, one, round]
    exact (exp_pos _).le
  have len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) := by
    apply le_trans _ (BallSizes.radii hn).2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold R BallSizes.radius
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])
  have moving := WeightedMove.moving far (rpow_pos_of_pos hn.pos d).le len sb
  obtain ⟨_,μ,mix⟩ := pair
  obtain ⟨sμ,hμ⟩ := transfer μ mix
  have gap : Gap (W₀ b (JointWords.words μ)) (Tuples n k) c := by
    apply fixedGap
    refine ⟨fun g => (atom g).trans ?_,?_,hμ⟩
    · change _ ≤ exp (-((n:ℝ)^(1/100000:ℝ))/10)
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (Nat.le_ceil _)) (by norm_num))
    intro g hg h hh ne
    change (1/5:ℝ) * n ≤ _
    linarith only [moving g hg h hh ne]
  have many : k < start n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    have l : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
    refine lt_of_lt_of_le ?_ (start_sq n)
    exact lt_of_lt_of_le (by linarith only [kl]) (le_self_pow₀ l (by decide : (2:ℕ) ≠ 0))
  obtain ⟨_,ν,law⟩ := level (d:=d) hn many.le hc hu price
    (BuildWalk.half_support sb sμ) gap
  obtain ⟨sν,hν⟩ := transfer ν law
  obtain ⟨kn,_,tu,third,ratio,matching⟩ := scale
  have cap : start n ≤ ⌈(n:ℝ)^(1/1000000:ℝ)⌉₊ := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply hn.toLarge.start_le.trans
    apply (pow_le_pow_right₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
      (by decide : 5 ≤ 10)).trans
    exact hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
      (Nat.le_ceil _))
  have kr : 5000000 ≤ (k:ℝ) := by exact_mod_cast hk
  have grown := WeightedGap.gap_law (by have := hn.size; omega : 672 ≤ n)
    (by omega : 2 ≤ k) kn many (cap.trans_lt tu)
    third matching atom moving (η:=5/1000000) (by linarith only [kr])
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg _)).trans ratio) hν
  have out := level hn le_rfl (by norm_num : (0:ℝ) < 1/896) (by norm_num)
    (by linarith only [hn.long]) (product (d:=d) hn sb sν) grown
  rwa [show d+4/100000+1/100000 = d+5/100000 by ring] at out

/-- A pair law and a lower bound for the log volume at the same radius
supply a law at the starting level. The pair law can be asymmetric. -/
theorem main : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {d : ℝ},
    1 ≤ d → d ≤ 21/10 → NeedsMixing S →
    (n:ℝ)^(1/100000:ℝ) ≤ volume S ((n:ℝ)^d) →
    Level S ((n:ℝ)^d) 2 → Level S ((n:ℝ)^(d+5/100000)) (start n) :=
  lift 5000000 le_rfl

end Diameter250.Faster.Independent.NextBase.High
end


noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Faster.Independent.NextBase.Low
variable {n t : ℕ} {r u : ℝ} {S : Finset (A n)}

private lemma start_price {a b : ℝ} (hn : Tall n) (ha : 0 ≤ a) (hb : a + 1/10^12 ≤ b)
    (ht : 1 ≤ t) (up : t ≤ start n) (hr : 0 < r) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^a+2)*r) ≤ (n:ℝ)^b*r := by
  have l := hn.plus
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  have poly : (t:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr up).trans hn.toLarge.start_le
  have c : 92 ≤ log (n:ℝ)^4 :=
    (show 92 ≤ log (n:ℝ) by linarith only [hn.L]).trans (le_self_pow₀ m (by decide))
  have rep4 : 4*(repetitions n t:ℝ) ≤ log (n:ℝ)^10 := by
    calc
      _ ≤ 4*(23*(t:ℝ)*log (n:ℝ)) := mul_le_mul_of_nonneg_left rep (by norm_num)
      _ = 92*(t:ℝ)*log (n:ℝ) := by ring
      _ ≤ log (n:ℝ)^4*log (n:ℝ)^5*log (n:ℝ) := by gcongr
      _ = log (n:ℝ)^10 := by ring
  let H := (n:ℝ)^a
  have hH : 1 ≤ H := one_le_rpow hn.one.le ha
  have ord : 2*H+2 ≤ 4*H := by linarith only [hH]
  have hp : 0 < H := zero_lt_one.trans_le hH
  calc
    _ ≤ (repetitions n t:ℝ) * ((4*H)*r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ord hr.le) (Nat.cast_nonneg _)
    _ = (4*(repetitions n t:ℝ))*H*r := by ring
    _ ≤ log (n:ℝ)^10*H*r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rep4 hp.le) hr.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hn.toRoom.power hb) hr.le

private lemma start_local {a b R : ℝ} (hn : Tall n) (ha : 0 ≤ a) (hb : a + 1/10^12 ≤ b)
    (small : volume S R < (n:ℝ)^a)
    (hr : 0 < r) (ht : 1 ≤ t) (up : t ≤ start n)
    (room : (n:ℝ)^b*r ≤ R)
    (arrive : Reaches (ball S r) (Tuples n t)) : Level S ((n:ℝ)^b*r) t := by
  let H := (n:ℝ)^a
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have l := hn.plus
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have price := start_price hn ha hb ht up hr
  have paid : (2*H+2)*r ≤ (n:ℝ)^b*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono (paid.trans room))).trans small.le
  have kn := hn.toLarge.room up
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S r _ H _ tr
    hp.le hr low arrive (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*r)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

/-- Each local conversion costs at most n^.000011 in the given range. -/
theorem mix_at {d e : ℝ} (hn : Tall n)
    (small : volume S ((n:ℝ)^(u+8981/100000)) < (n:ℝ)^(1/100000:ℝ))
    (ht : 1 ≤ t) (up : t ≤ start n)
    (gap : d + 11/1000000 ≤ e) (room : e ≤ u+8981/100000)
    (reach : Reaches (ball S ((n:ℝ)^d)) (Tuples n t)) :
    Level S ((n:ℝ)^e) t := by
  have cost : (n:ℝ)^(11/1000000:ℝ)*(n:ℝ)^d ≤ (n:ℝ)^e := by
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [gap])
  exact (start_local (a:=1/100000) (b:=11/1000000) hn (by norm_num) (by norm_num)
    small (rpow_pos_of_pos hn.pos d) ht up
    (cost.trans (rpow_le_rpow_of_exponent_le hn.one.le room)) reach).radius cost

section
open Diameter250.Initial Diameter250.Initial.Tri

lemma tiny_cost (hn : Tall n)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ))) :
    cost S ≤ (n:ℝ)^(100101/100000:ℝ) := by
  have c : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)*(n:ℝ) :=
    le_mul_of_one_le_right (by positivity) hn.one.le
  have e : 6*((n:ℝ)^(1/1000:ℝ)*(n:ℝ)) ≤ (n:ℝ)^(100101/100000:ℝ) := by
    have pos := hn.pos
    rw [←rpow_add_one pos.ne',←log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hn.pos,log_rpow hn.pos]
    linarith only [hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  rw [cost,anchor_eq v]
  linarith only [c,e]

private lemma tiny_pay (hn : Tall n) : 122*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/100000:ℝ) := by
  have l := hn.plus
  have t := hn.pos
  have n1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have price_pos : 0 < margin n := by have := (margin_size hn).1;omega
  let u := (margin n:ℝ)^5
  have pos : 1 ≤ u := one_le_pow₀ (Nat.one_le_cast.mpr price_pos)
  have u0 := zero_lt_one.trans_le pos
  have x : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ n1
  have c : (countSteps n (margin n^5):ℝ) ≤ 5*u*log (n:ℝ)^2 := by
    rw [countSteps,Nat.cast_pow]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    change (u+1)*(log (n:ℝ)^2+1)+1 ≤ _
    nlinarith only [pos,x,mul_le_mul pos x zero_le_one u0.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ log (n:ℝ)^2) pos,
      le_mul_of_one_le_right u0.le x]
  have m : (margin n:ℝ) ≤ 101*log (n:ℝ)^2 := by
    unfold margin
    linarith only [x,Nat.ceil_lt_add_one (show 0 ≤ 100*log (n:ℝ)^2 by positivity)]
  have k := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr price_pos) m
  rw [log_mul (by norm_num) (by positivity),log_pow] at k
  apply (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 122)).trans
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) u0.ne',log_pow,log_rpow t]
  rw [log_pow]
  push_cast at k ⊢
  have fee : 12*log (log (n:ℝ)) + 1000 ≤ 1/100000*log (n:ℝ) := by
    linarith only [hn.long,hn.toRoom.logs,hn.deep]
  linarith! only [k,fee,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 122),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101)]


private lemma third (hn : Tall n) (lo : 100101/100000 ≤ u)
    (mix : Level S ((n:ℝ)^(u+11/1000000)) 2)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 3 ≤ Later.stop n) :
    Reaches (ball S ((n:ℝ)^(u+21/1000000))) (Tuples n 3) := by
  let R := (n:ℝ)^(u+11/1000000)
  have hr : (n:ℝ) ≤ R := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have b : Grows S (R+(3*(10*R)+3*(10*R))) 3 (Tri.margin n^5*1) :=
    Duo.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (tiny_pay hn)
    (show 0 ≤ (n:ℝ)^(u+11/1000000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/100000+(u+11/1000000) = u+21/1000000 by ring]

private lemma fourth (hn : Tall n) (mix : Level S ((n:ℝ)^(u+32/1000000)) 3)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 4 ≤ Later.stop n)
    (hr : Tri.cost S ≤ (n:ℝ)^(u+32/1000000)) :
    Reaches (ball S ((n:ℝ)^(u+42/1000000))) (Tuples n 4) := by
  have c : 14*(countSteps n (Tri.margin n^5):ℝ) ≤ (n:ℝ)^(1/100000:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (tiny_pay hn)
  let R := (n:ℝ)^(u+32/1000000)
  have b : Grows S (R+(3*R+3*R)) 4 (Tri.margin n^5*1) :=
    Tri.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(u+32/1000000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/100000+(u+32/1000000) = u+42/1000000 by ring]

end

theorem quick_width (hn : Tall n) (amp : Initial.Ample n)
    (v : Later.Rich S ((n:ℝ)^(1/1000:ℝ))) (far : Later.Far S)
    (lo : 100101/100000 ≤ u) (_hi : u ≤ 2)
    (small : volume S ((n:ℝ)^(u+8981/100000)) < (n:ℝ)^(1/100000:ℝ))
    (pair : Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(u+65/1000000)) (Initial.width n) := by
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((Later.stop_first hn).trans (first_stage hn.toLarge).top)
  have radius : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ) :=
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq
      (rpow_one _)
  have rich : Later.Rich S (n:ℝ) := le_trans v (volume_le (ball_mono radius))
  have short := tiny_cost hn (v.small hn.toRoom)
  have two := mix_at (e:=u+11/1000000) hn small (by decide : 1 ≤ 2) (by omega)
    (by linarith) (by linarith) pair
  have three := mix_at (d:=u+21/1000000) (e:=u+32/1000000) hn small (by decide : 1 ≤ 3)
    (by omega) (by linarith) (by linarith) (third hn lo two rich far (by omega))
  have ok : Initial.Tri.cost S ≤ (n:ℝ)^(u+32/1000000) :=
    short.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have four := mix_at (d:=u+42/1000000) (e:=u+53/1000000) hn small (by decide : 1 ≤ 4)
    (by omega) (by linarith) (by linarith) (fourth hn three rich far (by omega) ok)
  have rad : Initial.Tri.cost S ≤ (n:ℝ)^(u+53/1000000) :=
    ok.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
  have reach := Initial.on_block_quick hn amp rad rich far (by decide) four
    (by omega : 4 ≤ Initial.width n) (by omega) w
  have price : Initial.step n^Initial.width n*(n:ℝ)^(u+53/1000000) ≤ (n:ℝ)^(u+54/1000000) := by
    have p := hn.pos
    have pos := zero_lt_one.trans_le (Initial.step_size hn).1
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),hn.plus]
  exact mix_at (d:=u+54/1000000) hn small (by omega) t (by linarith) (by linarith)
    (reach.mono (ball_mono price))

theorem ramp_law (hn : Tall n)
    (small : volume S ((n:ℝ)^(u+8981/100000)) < (n:ℝ)^(1/100000:ℝ))
    (reach : Babai.Reaches (ball S ((n:ℝ)^(u+66/1000000))) (Tuples n (Shuffle.ramp n))) :
    Level S ((n:ℝ)^(u+77/1000000)) (Shuffle.ramp n) :=
  mix_at hn small (by have := Shuffle.ramp_large hn.toRoom; omega)
    ((Later.ramp_le hn).trans (Later.permits_small hn)) (by linarith) (by linarith) reach


end Diameter250.Faster.Independent.NextBase.Low
end


noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Faster.Independent.NextBase.Ramp
open Later (Rich Far stop stop_first)
open Initial (Ample width width_big step_size step)
variable {n k : ℕ} {r R : ℝ} {S : Finset (A n)}

private def budget (n k : ℕ) :=
  exp (10*height n + 103000*((stop n:ℝ) - k + width n))

open Later Initial in
private lemma refresh (hn : Tall n) (base : width n ≤ k) :
    log (log (n:ℝ)^15 * Cheap.boost n k) ≤ 3000*(width n:ℝ) := by
  have l := hn.plus
  have m : height n ≤ (width n:ℝ) := by
    linarith only [width_bound hn,hs hn,lowerH hn]
  have b : (width n:ℝ) ≤ k := Nat.cast_le.mpr base
  have x : 0 < (width n:ℝ) := by linarith only [m,lowerH hn]
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (width_bound hn) 2
  rw [Real.sq_sqrt l.le] at a
  have z : 100*log (n:ℝ)/k ≤ 2500*(width n:ℝ) := by
    rw [div_le_iff₀ (x.trans_le b)]
    linarith only [a,mul_le_mul_of_nonneg_left b x.le]
  rw [Cheap.boost, log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,←ht hn]
  push_cast
  linarith only [z,m,x]

private lemma charge (hn : Tall n) (base : width n ≤ k) :
    budget n (k+width n) * (log (n:ℝ)^15 * Cheap.boost n k) * step n^width n ≤
      budget n k := by
  have p := hn.plus
  have a := zero_lt_one.trans_le (step_size hn).1
  have z : 0 < Cheap.boost n k := exp_pos _
  unfold budget
  rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,log_pow,step,log_exp,Nat.cast_add]
  linarith only [refresh hn base]

private lemma reserve (hn : Tall n) (cap : k ≤ stop n+width n) :
    log (n:ℝ)^10 ≤ budget n k := by
  have z : 0 ≤ (stop n:ℝ) - k + width n := by
    have y := Nat.cast_le (α:=ℝ) |>.mpr cap
    rw [Nat.cast_add] at y
    linarith only [y]
  unfold budget
  rw [←log_le_iff_le_exp (pow_pos hn.plus _),log_pow,←Later.ht hn]
  push_cast
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) z)

private lemma pay_jump (hn : Tall n) (cap : k ≤ stop n+width n)
    (hr : 1 ≤ R) (up : budget n k * R ≤ (n:ℝ)^3)
    (jump : R ≤ (n:ℝ)^3 →
      Reaches (ball S (12*(Shuffle.ramp n:ℝ)^2*(2*R+2*R))) (Tuples n (Shuffle.ramp n))) :
    Reaches (ball S (budget n k * R)) (Tuples n (Shuffle.ramp n)) := by
  have q := zero_lt_one.trans_le hr
  have b := reserve hn cap
  have a := (one_le_pow₀ (by linarith only [hn.L])).trans b
  apply (jump ((le_mul_of_one_le_left q.le a).trans up)).mono
  apply ball_mono
  have e : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^2 :=
    (Nat.cast_le.mpr (Later.ramp_le hn)).trans (Later.permits_low hn)
  have price : 48*(Shuffle.ramp n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 6 + 2*2 by decide,pow_add,pow_mul]
    exact mul_le_mul (le_trans (by linarith only [hn.L] : 48 ≤ log (n:ℝ))
      (le_self_pow₀ (by linarith only [hn.L]) (by decide)))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) e _) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (price.trans b) q.le]

private lemma run {k : ℕ} {r : ℝ} (hn : Tall n) (amp : Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (rad : (n:ℝ)^(100101/100000:ℝ) ≤ r) (up : budget n k * r ≤ (n:ℝ)^3)
    (chargeR : Initial.Tri.cost S ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (base : width n ≤ k) (cap : k ≤ stop n+width n)
    (mix : Level S r (min k (stop n))) :
    Reaches (ball S (budget n k * r)) (Tuples n (Shuffle.ramp n)) := by
  have u := width_big hn
  have hr : 1 ≤ r := (one_le_rpow hn.one.le (by norm_num)).trans rad
  have p := zero_lt_one.trans_le hr
  rcases le_or_gt (stop n) k with top|low
  · rw [min_eq_right top] at mix
    have e : (n:ℝ) ≤ r := ((rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))).trans rad
    have rich : Rich S r := le_trans v (volume_le (ball_mono e))
    exact pay_jump hn cap hr up (fun ht => RampJump.stop_jump hn gen hard hr ht mix rich)
  rw [min_eq_left low.le] at mix
  let t := min (k+width n) (stop n)
  have a : k < t := lt_min (by omega) low
  have b : t ≤ stop n := min_le_right _ _
  have c : t ≤ start n := b.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  let T := step n^width n * r
  let R := log (n:ℝ)^15 * Cheap.boost n k * T
  have stepR : r ≤ T := le_mul_of_one_le_left p.le (one_le_pow₀ (step_size hn).1)
  have tp := p.le.trans stepR
  have bound : Cheap.factor n k ≤ log (n:ℝ)^15 * Cheap.boost n k :=
    (Cheap.factor_le hn.toLarge).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide)) Cheap.boost_pos.le)
  have test : Cheap.factor n k * T ≤ R := mul_le_mul_of_nonneg_right bound tp
  have grow : r ≤ R := stepR.trans
    ((le_mul_of_one_le_left tp (Cheap.factor_one hn.toLarge)).trans test)
  have paid : budget n (k+width n) * R ≤ budget n k * r := by
    unfold R T
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (charge hn base) p.le
  have cap' : k+width n ≤ stop n+width n := by omega
  refine Reaches.mono ?_ (ball_mono paid)
  by_cases h : volume S (Cheap.factor n k*T) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · have reach := Initial.on_block_quick hn amp chargeR v far (by omega) mix a.le
      (min_le_left _ _) b
    have lev := Cheap.short hn.toLarge c (hr.trans stepR) reach h
    exact run (k:=k+width n) hn amp gen hard (rad.trans grow) (paid.trans up)
      (chargeR.trans grow) v far (by omega) cap' lev
  have high := (lt_of_not_ge h).trans_le (volume_le (S:=S) (ball_mono test))
  exact pay_jump hn cap' (hr.trans grow) (paid.trans up) (fun ht =>
    RampJump.high_jump hn gen hard (hr.trans grow) ht base low (mix.radius grow) high)
termination_by stop n - k

open Later Initial in
private lemma width_price (hn : Tall n) :
    10*height n + 103000*((stop n:ℝ)-width n+width n) ≤ 11/10^52*log (n:ℝ) := by
  have hp := zero_lt_one.trans_le (height_one n)
  have l := hn.plus
  have h : (stop n:ℝ)*height n ≤ (10000:ℝ)*log (n:ℝ)+2*height n := by
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
    rw [stop,Nat.cast_add,Nat.cast_one]
    have q := mul_le_mul_of_nonneg_right x.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at q
    linarith only [q]
  have z : 10^72 ≤ √(log (n:ℝ)) := by linarith only [hs hn,lowerH hn]
  have y := mul_le_mul (hs hn) z (by norm_num) (sqrt_nonneg _)
  rw [←sq,sq_sqrt l.le] at y
  linarith only [h,y,l,mul_le_mul_of_nonneg_left (lowerH hn)
    (Nat.cast_nonneg (α:=ℝ) (stop n))]

theorem from_width (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S)
    (rad : (n:ℝ)^(100101/100000:ℝ) ≤ r) (top : r ≤ (n:ℝ)^(21/10:ℝ))
    (chargeR : Initial.Tri.cost S ≤ r) (y : Level S r (Initial.width n)) :
    Babai.Reaches (ball S ((n:ℝ)^(11/10^52:ℝ)*r)) (Tuples n (Shuffle.ramp n)) := by
  have w := Initial.width_top hn
  rw [← min_eq_left w] at y
  have b : budget n (width n) ≤ (n:ℝ)^(11/10^52:ℝ) := by
    unfold budget
    rw [←Real.le_log_iff_exp_le (by have := hn.pos; positivity),log_rpow hn.pos]
    exact width_price hn
  have paid := mul_le_mul_of_nonneg_right b (le_trans (by positivity) rad)
  have up : budget n (width n)*r ≤ (n:ℝ)^3 := by
    apply paid.trans
    apply (mul_le_mul_of_nonneg_left top (by positivity : 0 ≤ (n:ℝ)^(11/10^52:ℝ))).trans
    rw [←rpow_add hn.pos,←rpow_natCast (n:ℝ) 3]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  exact (run hn amp gen hard rad up chargeR v far le_rfl (by omega) y).mono (ball_mono paid)

theorem from_width_le {e : ℝ} (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S)
    (rad : (n:ℝ)^(100101/100000:ℝ) ≤ r) (top : r ≤ (n:ℝ)^(21/10:ℝ))
    (chargeR : Initial.Tri.cost S ≤ r) (y : Level S r (Initial.width n))
    (he : (11/10^52:ℝ) ≤ e) :
    Babai.Reaches (ball S ((n:ℝ)^e*r)) (Tuples n (Shuffle.ramp n)) := by
  apply (from_width hn amp gen hard v far rad top chargeR y).mono
  exact ball_mono (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn.one.le he) (le_trans (by positivity) rad))

end Diameter250.Faster.Independent.NextBase.Ramp
