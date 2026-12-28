import Six.Stopped
import Six.NestConvert

/-!
# Resetting the tuple law at an early fixed-letter stop

See paper.tex 3230–3241 and the earlier fixed-letter exit.  Form a lazy
symmetric walk from the uniform law on the combined ball and the opening
law.  The volume bound controls its largest atom before convolution, and
the movement test separates distinct words.  The same walk pays both
the ordinary length and the energy cost.
-/

noncomputable section
open Real GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN

namespace Six.BlockStopReset
open OnAlt TraceFinal WalkState RouteExitKernel

variable {n k p : ℕ} {S : Finset (A n)} {z : OnAlt.Vector n k}
  {V : Law (A n)} {g : A n} {R : ℝ}

private lemma budget (hn : Room n) (hp : 1 ≤ p) :
    ∃ j : ℕ, 11*(p:ℝ)*log n ≤ (j:ℝ)*(1/896) ∧
      (j:ℝ) * 10 ≤ (100000 * (p:ℝ) * log n)^2 := by
  let j := ⌈10000 * (p:ℝ) * log n⌉₊
  have lo : 10000 * (p:ℝ) * log n ≤ (j:ℝ) := Nat.le_ceil _
  have l := hn.plus
  have hi : (j:ℝ) ≤ 10000 * (p:ℝ) * log n + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000 * (p:ℝ) * log n)).le
  have one : 1 ≤ (p:ℝ) * log n :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hp) (by linarith only [hn.long])
  refine ⟨j,by linarith only [lo,Nat.cast_nonneg (α:=ℝ) j],?_⟩
  linarith only [hi,one,one_le_pow₀ one (n := 2),sq_nonneg ((p:ℝ) * log n - 1)]

theorem reset (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) (hr : 1 ≤ R) (hr' : R ≤ (n:ℝ)^(1.4:ℝ))
    (hp : start n < p) (hp' : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ))
    (many : ((n:ℝ)/2)^(4*p) ≤ ((WalkStabiliser.ball (metric z (ordinary hn gen)) R).card:ℝ)) :
    ∃ μ : Law (A n),
      (∀ b, μ.mass b ≠ 0 →
        (ordinary hn gen).L b ≤ (ordinary hn gen).R * (100000 * (p:ℝ) * log n * R)^2) ∧
      Energy z μ ≤ (100000 * (p:ℝ) * log n * R)^2 ∧
      (RouteExitTuple.asMean μ).Mixes (Tuples n p) (n:ℝ)⁻¹ := by
  let ord := ordinary hn gen
  have hp0 : 1 ≤ p := by omega
  have hn0 := hn.pos
  have big := hn.size
  have hstart := hn.start_low
  have third : 3 * (2 * p) ≤ n := by
    have six : 6 ≤ log (n:ℝ)^10 :=
      (show 6 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    have ub := (mul_le_mul six hp' (Nat.cast_nonneg _) (by positivity)).trans
      (hn.power (by norm_num : (0.0105:ℝ) + 1/10^12 ≤ 1))
    rw [Real.rpow_one] at ub
    have : 6*p ≤ n := by exact_mod_cast ub
    omega
  let B := WalkStabiliser.ball (metric z ord) R
  have non : B.Nonempty := ⟨1,WalkStabiliser.ball_one _ (zero_le_one.trans hr)⟩
  let b := unifOn B non
  have atom (w : A n) : b.mass w ≤ 1 / (((n:ℝ)/2) ^ (4*p)) := by
    unfold b
    rw [mass_unifOn]
    split
    · exact one_div_le_one_div_of_le (by positivity) many
    · positivity
  have both (w : A n) (hw : w ∈ b.support) :
      D z w ≤ R ∧ ord.L w ≤ ord.R * R^2 := by
    rw [show b.support = B from support_unifOn _ _] at hw
    have ht : max (D z w) (√(ord.L w / ord.R)) ≤ R :=
      (WalkStabiliser.mem_ball (metric z ord)).mp hw
    obtain ⟨hey,ho⟩ := max_le_iff.mp ht
    exact ⟨hey, by rw [mul_comm, ← div_le_iff₀ ord.pos]; exact (sqrt_le_iff.mp ho).2⟩
  have sep := separates hn seed (d := 1.4 - 0.00005) (by norm_num) (W := b.support)
    (by rw [sub_add_cancel]; exact fun w hw => (both w hw).1.trans hr')
  obtain ⟨price,rat⟩ := NestConvert.ratio hn.toLarge hp0
  have gap := WeightedGap.gap_law (n := n) (b := b) (V := V) (k := start n)
    (by omega) (by omega) (by omega) hp (by omega) third
    (NestConvert.matching hn.toLarge hp0) atom sep price rat seed.law.precise
  obtain ⟨j,time,pay⟩ := budget hn hp0
  have mix := RouteExit.power_mixes (by omega) (by omega) gap time
  have hV : ∀ w, V.mass w ≠ 0 → ord.L w ≤ ord.R := by
    intro w hw
    exact (OnAlt.length_iff gen (by positivity : 0 ≤ (n:ℝ)^(1.626:ℝ))).mpr
      (ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (seed.law.short w hw))
  refine ⟨(PowerBase.W₁ b V)^j,?_,?_,?_⟩
  · intro w hw
    refine (SeedLength.bound (j := j) ord b V hr (fun b hb => (both b hb).2) hV w hw).trans ?_
    change (j:ℝ) * (2 * ord.R * R^2) ≤ ord.R * _
    have le : (j:ℝ) * 2 ≤ (100000 * (p:ℝ) * log n)^2 :=
      (mul_le_mul_of_nonneg_left (by norm_num : (2:ℝ) ≤ 10) (Nat.cast_nonneg _)).trans pay
    linarith only [mul_le_mul_of_nonneg_right le (mul_nonneg ord.pos.le (sq_nonneg R))]
  · refine (SeedEnergy.bound (j := j) z b V hr (fun b hb => (both b hb).1) seed.energy).trans ?_
    rw [← mul_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right pay (sq_nonneg R)
  · exact mix.weaken (inv_anti₀ hn.pos (le_self_pow₀ hn.one.le (by omega)))

end Six.BlockStopReset
#print axioms Six.BlockStopReset.reset
