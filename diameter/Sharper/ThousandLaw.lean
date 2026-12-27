import TwoObstacles

/-! At log volume n^(1/1000), lift a supplied pair law first to fixed degree and then to the starting
degree. Both walks have positive mass on the identity. Each power and each
product of laws is charged in the original generators. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ThousandLaw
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
    (⌈log (n:ℝ)^7⌉₊:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
  have l : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have s := Nat.ceil_lt_add_one (show 0 ≤ log (n:ℝ)^7 by positivity)
  apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (1:ℝ)/10^12 ≤ 1/1000)))
  have a : 2 ≤ log (n:ℝ)^3 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.L]).trans (le_self_pow₀ l (by decide))
  linarith only [s, one_le_pow₀ l (n:=7),
    mul_le_mul_of_nonneg_right a (show 0 ≤ log (n:ℝ)^7 by positivity)]

private lemma level (hn : Room n) (hk : k ≤ start n)
    (pos : 0 < δ) (one : δ ≤ 1) (price : 22/δ ≤ log (n:ℝ))
    {b : Law (A n)} (supp : b.support ⊆ ball S ((n:ℝ)^d))
    (gap : Gap (BuildWalk.step b) (Tuples n k) δ) :
    Level S ((n:ℝ)^(d+1/1000)) k := by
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
    (sv : V.support ⊆ ball S ((n:ℝ)^(d+1/1000))) :
    (conv b V).support ⊆ ball S ((n:ℝ)^(d+4/1000)) := by
  have u : (n:ℝ)^d ≤ (n:ℝ)^(d+1/1000) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith)
  have a : 2 ≤ (n:ℝ)^(3/1000:ℝ) := by
    have l : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
    exact (show 2 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      ((le_self_pow₀ l (by decide : (10:ℕ) ≠ 0)).trans
        (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
  intro g hg
  obtain ⟨x,hx,h⟩ := Law.mem_support_bind.mp hg
  obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp h
  refine ball_mono ?_ (mem_ball_mul (by positivity) (by positivity) (sb hx) (sv hy))
  rw [show d+4/1000 = 3/1000 + (d+1/1000) by ring]
  conv_rhs => rw [Real.rpow_add hn.pos]
  linarith only [u,mul_le_mul_of_nonneg_right a (rpow_pos_of_pos hn.pos (d+1/1000)).le]

private theorem lift (k : ℕ) (hk : 50000 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {d : ℝ},
    161/100 ≤ d → d ≤ 21/10 → NeedsMixing S →
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^d) →
    Level S ((n:ℝ)^d) 2 → Level S ((n:ℝ)^(d+5/1000)) (start n) := by
  let cfg : ShortTest.Settings := ⟨1/1000,1/5,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨c,hc,hu,startGap⟩ := ShortLists.fixed cfg k
  have sizes := WeightedSize.sizes_pos (k:=k) (a:=1/10000) (b:=1/1000)
    (η:=5/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_room, eventually_log (22/c), startGap, sizes,
    eventually_log ((k:ℝ)+1)] with n hn price fixedGap scale kl
  intro S d _ hi far big pair
  let R := (n:ℝ)^d
  let b := Core.words S R
  have sb : b.support ⊆ ball S R := (support_unifOn (ball S R) ⟨1,one_ball _ _⟩).subset
  have atom (g : A n) : b.mass g ≤ exp (-(⌈(n:ℝ)^(1/1000:ℝ)⌉₊:ℝ)/10) := by
    unfold b Core.words
    erw [mass_unifOn]
    split
    · have p : 0 < ((ball S R).card:ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
      rw [one_div, ← Real.exp_log p, ← Real.exp_neg, Real.exp_le_exp]
      change _ ≤ Real.log ((ball S R).card:ℝ) at big
      have one : 1 ≤ (n:ℝ)^(1/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
      have round := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1/1000:ℝ) by positivity)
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
    · change _ ≤ exp (-((n:ℝ)^(1/1000:ℝ))/10)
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
  have cap : start n ≤ ⌈(n:ℝ)^(1/10000:ℝ)⌉₊ := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply hn.toLarge.start_le.trans
    apply (pow_le_pow_right₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
      (by decide : 5 ≤ 10)).trans
    exact hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
      (Nat.le_ceil _))
  have kr : 50000 ≤ (k:ℝ) := by exact_mod_cast hk
  have grown := WeightedGap.gap_law (by have := hn.size; omega : 672 ≤ n)
    (by omega : 2 ≤ k) kn many (cap.trans_lt tu)
    third matching atom moving (η:=5/10000) (by linarith only [kr])
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg _)).trans ratio) hν
  have out := level hn le_rfl (by norm_num : (0:ℝ) < 1/896) (by norm_num)
    (by linarith only [hn.long]) (product (d:=d) hn sb sν) grown
  rwa [show d+4/1000+1/1000 = d+5/1000 by ring] at out

/-- A pair law and a lower bound for the log volume at the same radius
supply a law at the starting level. The pair law can be asymmetric. -/
theorem main : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {d : ℝ},
    161/100 ≤ d → d ≤ 21/10 → NeedsMixing S →
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^d) →
    Level S ((n:ℝ)^d) 2 → Level S ((n:ℝ)^(d+5/1000)) (start n) :=
  lift 50000 le_rfl

end Diameter250.Faster.Independent.ThousandLaw
end
