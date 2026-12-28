import Six.WalkFreeze

/-! Assemble the two reading inequalities, the six lifting inequalities and
the short power witness at every radius in the final walk.
Paper.tex lines 2193–2231 and 3244–3246. -/
noncomputable section
namespace Six.WalkBuild

open Real Babai.Alt Diameter250 RouteCoset WalkLift WalkState WalkFreeze WalkSupply
open BlockNext WalkSigned CostWalk

variable {n k : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)}
  {s t v ρ : ℝ} {u w : A n}

abbrev ball (z : OnAlt.Vector n k) (ord : Ordinary (A n)) :=
  WalkStabiliser.ball (metric z ord)

def Samples (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (u w : A n) (v : ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, v / 10^70 ≤ s → s ≤ t → t ≤ 100*v →
    ∀ a ∈ ball z ord s, maxSlice w (ball z ord s) = (slice w (ball z ord s) a).card →
      Nonempty (Experiment z ord w a u (ball z ord s) (ball z ord t) s t)

def Small (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (u : A n) (v : ℝ) : Prop :=
  ∀ l : ℕ, 0 < l → l ≤ 10000*n → WalkStabiliser.len (metric z ord) (u^l) ≤ v / 10^80

theorem cost_bound {g : A n} (hg : g ∈ ball z ord s) (hs : s ≤ 100*v) :
    TraceFinal.D z g ≤ 100*v :=
  (le_max_left _ _).trans (((WalkStabiliser.mem_ball _).mp hg).trans hs)

theorem mult_pos (hn : Room n) : 0 < WalkLift.multiplicity n := by
  have : 0 < n := by have := hn.size; omega
  unfold WalkLift.multiplicity
  positivity

theorem Small.cost (hu : Small z ord u v) (hv : 0 < v) :
    ∀ l : ℕ, 0 < l → l ≤ 10000*n → TraceFinal.D z (u^l) ≤ v := by
  intro l hl hl'
  exact (le_max_left _ _).trans ((hu l hl hl').trans (div_le_self hv.le (by norm_num)))

variable {b' : ℕ}

theorem at_radii (hn : Room n) (hv : 0 < v) (test : Test z v ρ) (hr : ρ ≤ 0.808)
    (hu : Small z ord u v) (masks : Samples z ord u (u^b') v)
    (hm : ∀ p : ℕ, p.Prime → CycleInterval.threshold n ≤ (CycleRoots.mark (u.val^b') p).card)
    (hs : v / 10^70 ≤ s) (hst : s ≤ t) (ht : t ≤ 100*v)
    {r : ℝ} (hrp : 0 < r) (hR : radiusSq s t 0.01 ≤ r^2) :
    WalkReading.Retained (u^b') (ball z ord s) (ball z ord t) (ball z ord r)
      (log (WalkLift.multiplicity n : ℝ) - log (1/20000)) := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨a,ha,hmax⟩ := maxSlice_attained (u^b')
    (show (ball z ord s).Nonempty from ⟨1,WalkStabiliser.ball_one _ sp.le⟩)
  obtain ⟨e⟩ := masks hs hst ht a ha hmax
  exact retained e hn test hv hr ha hmax
    (fun _ h => cost_bound h (hst.trans ht)) sp.le hst (sp.trans_le hst) (mult_pos hn)
    (fun _ hl hl' => test.lifts hn hv hr (fun _ h => cost_bound h ht) (hu.cost hv) hl hl' hm)
    (fun _ h => (WalkStabiliser.mem_ball _).mpr
      (h.trans (Real.sqrt_le_iff.mpr ⟨hrp.le,hR⟩)))
theorem scale_pos' (i j : Fin 4) (hv : 0 < v) : 0 < scale i j * v :=
  mul_pos (by linarith only [(BlockGrid.scale_bounds i j).1]) hv

theorem mono (j : Fin 4) (hs : 0 < s) : Monotone (radius j s) := by
  have hp := D_pos j
  have hd := d_pos j
  exact fun _ _ h => mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)

theorem low (i j : Fin 4) (hv : 0 < v) {x : ℝ} (hx : -100 ≤ x) :
    v / 10^70 ≤ radius j (scale i j * v) x := by
  refine le_trans ?_ (mono j (scale_pos' i j hv) hx)
  have h : 112 * D j * √(BlockNext.d j : ℝ) ≤ 20160 := by
    have hD : D j ≤ 15 := by fin_cases j <;> norm_num [D]
    have hd : √(BlockNext.d j : ℝ) ≤ 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      have : (BlockNext.d j : ℝ) ≤ 128 := by exact_mod_cast d_le j
      linarith⟩
    have := D_pos j
    nlinarith [Real.sqrt_nonneg (BlockNext.d j)]
  have he : exp 100 ≤ 3^100 := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  rw [radius,exp_neg,← div_eq_mul_inv,div_div]
  have hp := D_pos j
  have hd := d_pos j
  have hh := mul_le_mul h he (exp_pos _).le (by norm_num)
  have hc := mul_le_mul_of_nonneg_right (BlockGrid.scale_bounds i j).1 hv.le
  rw [le_div_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_left hh hv.le,hv]

theorem high (i j : Fin 4) (hv : 0 < v) {x : ℝ} (hx : x ≤ log 112) :
    radius j (scale i j * v) x ≤ 100*v := by
  refine le_trans (mono j (scale_pos' i j hv) hx) ?_
  rw [radius_end]
  have hD : 1 ≤ D j := by fin_cases j <;> norm_num [D]
  have hd : 1 ≤ √(BlockNext.d j : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast d_pos j
  exact (div_le_self (scale_pos' i j hv).le (one_le_mul_of_one_le_of_one_le hD hd)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [(BlockGrid.scale_bounds i j).2]) hv.le)
theorem intervals (l : ℕ) (hl : l < 6) :
    0 ≤ log (WalkIntegral.A l) ∧ log (WalkIntegral.A l) ≤ log (b l) ∧ log (b l) ≤ log 112 := by
  obtain ⟨hp,hc,-⟩ := radii l hl
  have h := le_mul_of_one_le_left hp.le hc
  have hu : b l ≤ 112 := by interval_cases l <;> norm_num [b,c,WalkIntegral.A]
  exact ⟨log_nonneg (WalkStabiliser.A_ge _), log_le_log hp h,log_le_log (hp.trans_le h) hu⟩

theorem shift (j : Fin 4) (s x : ℝ) {a : ℝ} (ha : 0 < a) :
    radius j s (x + log a) = a * radius j s x := by
  rw [radius,radius,exp_add,exp_log ha]
  ring

theorem cost_long (j : Fin 4) (hs : 0 < s) (x : ℝ) (l : ℕ) (hl : l < 6) :
    radiusSq (radius j s (x + log (WalkIntegral.A l))) (radius j s (x + log (b l))) 0.01 ≤
      radius j s (x + log (long l)) ^ 2 := by
  obtain ⟨hp,hc,-⟩ := radii l hl
  have hc' : 0 < c l := zero_lt_one.trans_le hc
  have hb : 0 < b l := mul_pos hc' hp
  have hlong : 0 < long l := by unfold long; positivity
  rw [shift j s x hp, shift j s x hb, shift j s x hlong, long, b, radiusSq,
    mul_pow (1.42 * _ * _), mul_pow (1.42 * _),mul_pow (1.42 : ℝ), Real.sq_sqrt (by positivity)]
  have := radius_pos j hs x
  let y := WalkIntegral.A l * radius j s x
  linarith only [sq_nonneg y, sq_nonneg (c l * y), mul_nonneg hc'.le (sq_nonneg y)]
def loss (n : ℕ) := log (WalkLift.multiplicity n : ℝ) - log (1/20000)

theorem loss_nonneg (hn : Room n) : 0 ≤ loss n :=
  sub_nonneg.mpr (log_le_log (by norm_num)
    ((by norm_num : (1:ℝ)/20000 ≤ 1).trans (Nat.one_le_cast.mpr (mult_pos hn))))

theorem error (hn : Room n) {N : ℕ} (hN : 2000 * log n ^ 2 ≤ (N : ℝ)) :
    100 * (log 1000 + 6 * log (10000 * (WalkLift.multiplicity n : ℝ)) +
    6 * (loss n + 131072 * log (n:ℝ))) + 12 * loss n ≤ 0.004 * (N * log (n:ℝ)) := by
  have hM := mult_pos hn
  rw [log_mul (by norm_num) (by positivity),loss,log_div (by norm_num) (by norm_num),log_one]
  have h1 := log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num)
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 20000 by norm_num)
  have L : 10^12 ≤ log n := by linarith only [hn.long]
  have L2 := mul_le_mul_of_nonneg_right L hn.plus.le
  have L3 := mul_le_mul_of_nonneg_right L (sq_nonneg (log n))
  linarith only [L,L2,L3,log_bound hn,h1,h2,h3,mul_le_mul_of_nonneg_right hN hn.plus.le]

theorem places (hn : Room n) {N : ℕ} {x : ℝ} {ν : A n → ℝ}
    (h : State z ord x v N ν) (hl : 0.524 ≤ ρ) :
    2000 * log n ^ 2 ≤ (nextSize (index x) ρ x N : ℝ) := by
  have hp : 0 < ρ := by linarith only [hl]
  have hx : 0 < x := by linarith only [h.ready.lower]
  have hb : 0 ≤ Block.beta (index x) ρ x := le_min (by positivity) (B_pos _).le
  have hm := BlockRound.block_mono_ceil (d_lt_M (index x)).le hb (sizes_step (index x) ρ x N)
  rw [sizes_base] at hm
  refine le_trans ?_ (Nat.cast_le.mpr hm)
  apply WalkMean.manyPlaces (by linarith only [hn.long]) h.ready.lower h.ready.pos
  rw [h.ready.level,Block.level,div_mul_cancel₀ _ hn.plus.ne']


set_option maxHeartbeats 360000 in
theorem reading (hn : Room n) {N : ℕ} {x R : ℝ} {ν : A n → ℝ}
    (h : State z ord x v N ν) (test : Test z v ρ) (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808)
    (hv : 0 < v) {S : Finset (A n)} {a m : ℕ} (prep : CycleStart.Prepared S u R ρ a b' m)
    (hu : Small z ord u v) (masks : Samples z ord u (u^b') v) :
    Nonempty (WalkRun.Reading n (metric z ord) (index (BlockReady.target n x ρ N))
      (BlockReady.next_radius n x ρ N v) (nextSize (index x) ρ x N)) := by
  let i := index x
  let j := index (BlockReady.target n x ρ N)
  have hp := scale_pos' i j hv
  have hm : ∀ p : ℕ, p.Prime → CycleInterval.threshold n ≤ (CycleRoots.mark (u.val^b') p).card := by
    simpa only [Subgroup.coe_pow] using prep.setup.marks
  have mul_le (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 10000) :
      0 < l*a ∧ l*a ≤ 10000*n :=
    ⟨Nat.mul_pos hl prep.index_pos,Nat.mul_le_mul hl' prep.index_le⟩
  refine ⟨u^b',u,a,WalkLift.multiplicity n,loss n,loss n,fixed (u^a),
    peak_size hn (by rw [prep.witness]; exact prep.lower),mult_pos hn,fixed_tuples,
    ?_,?_,loss_nonneg hn,error hn (places hn h hl),?_,?_⟩
  · intro y hy l hl hl'
    obtain ⟨h1,h2⟩ := mul_le l hl hl'
    exact (hu _ h1 h2).trans (by linarith only [low i j hv hy.1,hv])
  · intro y hy l hl r hr' hr''
    obtain ⟨h1,h2⟩ := mul_le r hr' hr''
    obtain ⟨_,hA,hb⟩ := intervals l hl
    apply test.lifts hn hv hr _ (hu.cost hv) h1 h2 hm
    exact fun _ hg => cost_bound hg (high i j hv (by linarith only [hy.2,hA,hb]))
  · intro l hl y hy
    obtain ⟨ha,hb,hc⟩ := intervals l hl
    exact at_radii hn hv test hr hu masks hm
      (low i j hv (by linarith only [hy.1,ha]))
      (mono j hp (add_le_add_right hb _))
      (high i j hv (by linarith only [hy.2,hc]))
      (radius_pos j hp _) (cost_long j hp y l hl)
  · intro l hl y hy
    obtain ⟨ha,_,hc⟩ := intervals l hl
    exact at_radii hn hv test hr hu masks hm
      (low i j hv (by linarith only [hy.1,ha])) le_rfl
      (high i j hv (hy.2.trans hc)) (radius_pos j hp _)
      (by rw [shift j _ y (by norm_num)]; exact short_radius)

end Six.WalkBuild
