import Formation.Step36

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/SeedBudget.lean -/
/-! Finite-time cost of starting the two walks, lines 2138, 2703, 3236–3241. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostWalk WalkState

variable {n k : ℕ} {z : Vector n k} {ord : Ordinary (A n)} {a u σ : ℝ}

def Vol (z : Vector n k) (ord : Ordinary (A n)) (u a : ℝ) : Prop :=
  (n:ℝ)^a ≤ log ((WalkStabiliser.ball (metric z ord) ((n:ℝ)^u)).card : ℝ)

def VolumeStop (z : Vector n k) (ord : Ordinary (A n)) : Prop :=
  Vol z ord 0.71072 0.0158 ∨ Vol z ord 1.302 0.04795

theorem budget (hn : Room n) (ha : 0.0158 ≤ a)
    (slack : a + 2*u + 0.000001 ≤ 2*σ) (i : Fin 4) {t : ℕ} (ht : (t:ℝ) ≤ (n:ℝ)^a) :
    ∃ j : ℕ, 11*(t:ℝ)*log (n:ℝ) ≤ (j:ℝ)*(1/896) ∧
      (j:ℝ) * (10 * ((n:ℝ)^u)^2) ≤ 0.04 * (((n:ℝ)^σ)^2 / BlockNext.d i) ∧
      ∀ R : ℝ, 0 < R → (j:ℝ) * (2*R*((n:ℝ)^u)^2) ≤ R * (((n:ℝ)^σ)^2 / BlockNext.d i) / 4 := by
  let j := ⌈9856 * (t:ℝ) * log (n:ℝ)⌉₊
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have ha1 : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [ha])
  have ht' := mul_le_mul_of_nonneg_right ht hn.plus.le
  have h1 := one_le_mul_of_one_le_of_one_le ha1 hl
  have hc : (j:ℝ) < 9856 * (t:ℝ) * log (n:ℝ) + 1 :=
    Nat.ceil_lt_add_one (by have := hn.plus; positivity)
  have hj : (j:ℝ) ≤ 10000 * (n:ℝ)^a * log (n:ℝ) := by linarith only [hc,h1,ht']
  have h9 : 10^9 ≤ log (n:ℝ) ^ 9 :=
    (show 10^9 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hl (by decide))
  have h10 : 10^9 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 9+1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right h9 hn.plus.le
  have hbound : 32000 * (j:ℝ) * ((n:ℝ)^u)^2 ≤ ((n:ℝ)^σ)^2 := by
    calc
      _ ≤ 32000 * (10000 * (n:ℝ)^a * log (n:ℝ)) * ((n:ℝ)^u)^2 := by gcongr
      _ = (320000000 * log (n:ℝ)) * (n:ℝ)^(a+2*u) := by
        rw [rpow_add hn.pos, mul_comm 2 u, Real.rpow_mul hn.pos.le, Real.rpow_two]
        ring
      _ ≤ _ := by
        have hh : 320000000 * log (n:ℝ) ≤ log (n:ℝ)^10 := by linarith only [h10,hn.plus]
        rw [← Real.rpow_two ((n:ℝ)^σ), ← Real.rpow_mul hn.pos.le]
        exact (mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hn.pos _).le).trans
          (hn.power (by linarith only [slack]))
  have di : 0 < (BlockNext.d i:ℝ) := Nat.cast_pos.mpr (BlockNext.d_pos i)
  have du : (BlockNext.d i:ℝ) ≤ 128 := by exact_mod_cast BlockNext.d_le i
  have hpaid : 250 * (j:ℝ) * ((n:ℝ)^u)^2 ≤ ((n:ℝ)^σ)^2 / BlockNext.d i := by
    rw [le_div_iff₀ di]
    apply le_trans (mul_le_mul_of_nonneg_left du (by positivity))
    linarith only [hbound]
  refine ⟨j, ?_, ?_, ?_⟩
  · linarith only [show 9856 * (t:ℝ) * log (n:ℝ) ≤ (j:ℝ) from Nat.le_ceil _]
  · linarith only [hpaid]
  · intro R hr
    have hpos : 0 ≤ R * (j:ℝ) * ((n:ℝ)^u)^2 := by positivity
    linarith only [hpos,mul_le_mul_of_nonneg_left hpaid hr.le]

end Six.OnAlt
end
end

section
/- Six/SeedLength.lean -/
/-!
The ordinary length of the starting walk in paper.tex, lines 2703, 2789–2795
and 3236–3240. The lazy reversal has the same length bound as the convolution.
-/

namespace Six.SeedLength

open GroupDiameter Babai.Alt RouteExitKernel BlockNext

theorem bound {n j : ℕ} (ord : WalkState.Ordinary (A n)) (p V : Law (A n))
    {r : ℝ} (hr : 1 ≤ r)
    (hshort : ∀ g ∈ p.support, ord.L g ≤ ord.R * r^2)
    (hV : ∀ g, V.mass g ≠ 0 → ord.L g ≤ ord.R) :
    LengthBound ord.L ((PowerBase.W₁ p V)^j).mass ((j:ℝ) * (2*ord.R*r^2)) := by
  classical
  let B := Finset.univ.filter fun g => ord.L g ≤ 2 * ord.R * r^2
  have hR : ord.R ≤ ord.R * r^2 :=
    le_mul_of_one_le_right ord.pos.le (one_le_pow₀ hr)
  have hconv : (PowerBase.conv p V).support ⊆ B := by
    intro g hg
    obtain ⟨x, hx, h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mul_assoc, two_mul]
    exact (ord.sub x y).trans
      (add_le_add (hshort x hx) ((hV y (Law.mem_support.mp hy)).trans hR))
  have hstep : (PowerBase.W₁ p V).support ⊆ B := by
    refine BuildWalk.half_support ?_ (BuildWalk.half_support hconv ?_)
    · have h0 : 0 ≤ 2 * ord.R * r^2 :=
        mul_nonneg (mul_nonneg (by norm_num) ord.pos.le) (sq_nonneg _)
      simp [B, ord.unit, h0]
    · intro g hg
      obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ord.inv x).trans_le (Finset.mem_filter.mp (hconv hx)).2⟩
  rw [BlockSpectrum.mass_power]
  have hlen : LengthBound ord.L (PowerBase.W₁ p V).mass (2*ord.R*r^2) := fun _ hg =>
    (Finset.mem_filter.mp (hstep (Law.mem_support.mpr hg))).2
  exact hlen.power ord.unit ord.sub j

end Six.SeedLength
end

section
/- Six/SeedTrace.lean -/
/-! The tuple trace for the initial law in paper.tex, lines 3236–3246.
The trace of its Gram law equals the collision sum of the original walk. -/

namespace Six.SeedTrace

open Babai.Alt Diameter250 GroupDiameter RouteExitKernel WalkCondition

/-- Relative accuracy of the tuple law gives the required initial bound
before the first independent uniform factor is added. -/
theorem bound {n t : ℕ} (hn : Room n) (ht : t ≤ n) (htpos : 0 < t)
    (a : Law (A n))
    (hmix : (RandomPrefix.asMean a).Mixes (Tuples n t) (precision n t)) :
    fixedTrace (Tuple n t) (gram a.mass) ≤ 5/4 := by
  have hc := RouteExitTuple.collisions_le (V := a) (ε := precision n t) ht hmix
  rw [collisions_eq_fixedTuples, ← BlockMix.extend_symmetrize, BlockMix.tuple_trace,
    BlockMix.mass_symmetrize] at hc
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by have := hn.size; omega)
  have hp : (4 : ℝ) ≤ (n : ℝ) ^ (10 * t) :=
    hn4.trans (le_self_pow₀ hn.one.le (by omega))
  have hε : precision n t ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp
  linarith only [hc, hε]

end Six.SeedTrace
end

section
/- Six/SeedEnergy.lean -/
/-! Energy of the initial walk in paper.tex lines 1726, 2138 and 3236–3244.
We prove the linear bound for every symmetric law, even for odd powers.
The proof uses only the contraction and symmetry of the mean operator. -/

noncomputable section

namespace Six.SeedEnergy
open GroupDiameter Babai.Alt OnAlt RouteExitKernel WalkCondition WalkPotential WithLp
open scoped InnerProductSpace

section Defect
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : X →ₗ[ℝ] X} (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hc : ∀ x, ‖T x‖ ≤ ‖x‖)

include hs hc in
private theorem defect_decreases (x : X) : defect T (T x) ≤ defect T x := by
  have hn : ∀ y, ‖(-T) y‖ ≤ ‖y‖ := fun y => by simpa using hc y
  have h := defect_nonneg hn (x - T x)
  simp only [defect, LinearMap.neg_apply, map_sub, inner_sub_left, inner_neg_left,
    inner_sub_right] at h ⊢
  linarith only [h, hs (T x) x, hs x x]

include hs hc in
/-- The increment at power j is the mixed defect of x and T^j x.
It is bounded by the average of their two diagonal defects. -/
theorem defect_power (x : X) (j : ℕ) :
    defect (T ^ j) x ≤ j * defect T x := by
  have dec : ∀ i : ℕ, defect T ((T ^ i) x) ≤ defect T x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      exact (defect_decreases hs hc _).trans ih
  induction j with
  | zero => simp [defect]
  | succ j ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
    let y := (T ^ j) x
    have hy : defect T y ≤ defect T x := dec j
    have h := defect_nonneg hc (x - y)
    have hmix : ⟪y - T y, x⟫_ℝ ≤ defect T x := by
      simp only [defect, map_sub, inner_sub_left, inner_sub_right] at h hy ⊢
      linarith only [h, hy, hs x y, real_inner_comm x (T y), real_inner_comm x y]
    change ⟪x - T y, x⟫_ℝ ≤ _
    rw [show x - T y = (x - y) + (y - T y) by abel, inner_add_left]
    exact add_le_add ih hmix

end Defect

variable {n k j : ℕ}

/-- Symmetry suffices, without a positivity condition on the spectrum. -/
theorem symmetric_power (z : OnAlt.Vector n k) (μ : Law (A n))
    (hs : PowerBase.Symm μ) (j : ℕ) :
    Energy z (μ ^ j) ≤ (j:ℝ) * Energy z μ := by
  have hi : ∀ g, μ.mass g⁻¹ = μ.mass g := by
    intro g
    have h := hs (fun a => if a = g then 1 else 0)
    simp only [inv_eq_iff_eq_inv] at h
    simpa only [Law.mass_def, Law.pr_eq] using h
  let ρ := TraceFinal.copies (A n) k
  have hr : ∀ g h x, ρ (g*h) x = ρ g (ρ h x) := by
    intro g h x
    rw [map_mul]
    rfl
  have hμ : IsLaw μ.mass := ⟨μ.mass_nonneg, μ.sum_mass⟩
  have hl : IsLaw (μ ^ j).mass := ⟨(μ ^ j).mass_nonneg, (μ ^ j).sum_mass⟩
  rw [Energy, Energy, TraceFinal.energy_eq, TraceFinal.energy_eq]
  unfold TraceFinal.D
  rw [mean_displacement ρ hl, mean_displacement ρ hμ,
    BlockSpectrum.mass_power, mean_power ρ hr]
  have hh := defect_power (mean_symmetric ρ hr hi) (mean_contraction ρ hμ) (toLp 2 z) j
  linarith only [hh]

/-- A single step of the seed uses one short route and the opening law.
The half wait offsets the factor two of the squared triangle inequality. -/
theorem bound (z : OnAlt.Vector n k) (p V : Law (A n)) {r : ℝ}
    (hr : 1 ≤ r) (hshort : ∀ g ∈ p.support, TraceFinal.D z g ≤ r) (hV : Energy z V ≤ 4) :
    Energy z ((PowerBase.W₁ p V) ^ j) ≤ (j:ℝ) * (10 * r^2) := by
  refine (symmetric_power z (PowerBase.W₁ p V) (BuildWalk.reversible _) j).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp : Energy z p ≤ r ^ 2 := by
    rw [RouteExitEnergy.energy_expectation]
    exact p.ex_le_const_support (fun g hg => pow_le_pow_left₀ (norm_nonneg _) (hshort g hg) 2)
  rw [RouteExitEnergy.lazy_energy z (b := p) (V := V) (a := PowerBase.W₁ p V) (by
    intro f
    rw [PowerBase.W₁, BuildWalk.step_ex, BuildWalk.moving_ex]
    rfl)]
  linarith only [RouteExitEnergy.energy_mul z p V, hp, hV, one_le_pow₀ hr (n := 2)]

end Six.SeedEnergy
end
end

section
/- Six/SeedScale.lean -/
/-!
The tuple sizes at the starts of the two walks in paper.tex 2512–2516
and 3238–3246. We bound the rounding thresholds of 2750–2777 and 2810–2832
using the same rational estimates for the four rows as in Six.BlockCap.
-/

namespace Six.SeedScale
open Real Diameter250 Babai.Alt CostWalk
open BlockNext BlockRatio BlockCap BlockRound

private lemma gap_bound {v w r : ℝ} (hv : 0 < v) (hw : 0 < w) (hr : r ≤ 131072)
    (h : log v + 0.000001 ≤ log w) :
    v * r / (w - v) ≤ 200000000000 := by
  have hlog := log_le_sub_one_of_pos (div_pos hw hv)
  rw [log_div hw.ne' hv.ne'] at hlog
  have h1 : 1.000001 * v ≤ w := by
    apply (le_div_iff₀ hv).mp
    linarith only [h, hlog]
  apply (div_le_iff₀ (by linarith only [hv, h1] : 0 < w-v)).mpr
  linarith only [h1, hv, mul_le_mul_of_nonneg_left hr hv.le]

private lemma remaining (i : Fin 4) : (((M i - d i : ℕ)) : ℝ) ≤ 131072 := by
  exact_mod_cast (Nat.sub_le (M i) (d i)).trans (M_le i)

private lemma row_bound (i : Fin 4) : BlockAux.rowCutoff i ≤ 10^12 := by
  have hn : 1 ≤ nu i := by fin_cases i <;> norm_num [nu]
  have hgap : log (BlockAux.factor i) + 0.000001 ≤ log (nu i) := by
    have hn' := le_log_one_add_of_nonneg (sub_nonneg.mpr hn)
    rw [show 1 + (nu i - 1) = nu i by ring] at hn'
    rw [BlockAux.factor, log_exp]
    apply le_trans _ hn'
    apply (add_le_add_left (mul_le_mul_of_nonneg_left (harmonic_le i)
      (add_nonneg (B_pos i).le (show 0 ≤ (0.000003:ℝ) by norm_num))) 0.000001).trans
    fin_cases i <;> norm_num [nu, B, harmUpper]
  have hcut := gap_bound (exp_pos _) (zero_lt_one.trans_le hn) (remaining i) hgap
  have h1 : (M i : ℝ) / 0.000003 ≤ 200000000000 := by
    have hM : (M i : ℝ) ≤ 131072 := by exact_mod_cast M_le i
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 0.000003)).mpr; linarith only [hM]
  have hmax := max_le h1 hcut
  have hfloor := Nat.floor_le_of_le (n := 200000000000) (hmax.trans (by norm_num))
  exact (Nat.add_le_add_right hfloor 1).trans (by decide)

private lemma threshold_bound (i : Fin 4) : threshold i ≤ 10^12 := by
  have hp : 0 < G (d i) (M i) (B i) :=
    zero_lt_one.trans_le (G_one_le _ _ (B_pos i).le)
  have hs := Real.rpow_pos_of_pos (S_pos i) (a i)
  have hgap : log (G (d i) (M i) (B i)) + 0.000001 ≤ log (S i ^ a i) := by
    have hg := log_le_log hp (G_le_exp _ _ (B_pos i).le)
    rw [log_exp] at hg
    rw [log_rpow (S_pos i)]
    refine le_trans (add_le_add_left
      (hg.trans (mul_le_mul_of_nonneg_left (harmonic_le i) (B_pos i).le)) _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_S_lower i) (a_nonneg i))
    fin_cases i <;> norm_num [B, harmUpper, a, scaleLower]
  exact Nat.ceil_le.mpr ((gap_bound hp hs (remaining i) hgap).trans (by norm_num))

/-- Both kinds of rounding fit below a single explicit integer. -/
theorem minimum_bound : minimumSize ≤ 10^12 := by
  unfold minimumSize BlockAux.cutoff
  exact max_le (Finset.sup_le fun i _ => row_bound i)
    (Finset.sup_le fun i _ => threshold_bound i)

variable {n : ℕ} {x : ℝ}

/-- The small tuple length is the actual initial level of the walk.
At twice that level the atom is still small enough for the gap estimate. -/
theorem bounds (hn : Room n) (hl : 0.0158 ≤ x) (hh : x ≤ 0.04795)
    (m : ℝ) (hm : m * exp ((n:ℝ)^x) ≤ 1) (hm0 : 0 ≤ m) :
    ∃ (b : ℕ) (η : ℝ), start n < initial n x ∧ initial n x < b ∧ 3*b ≤ n ∧
      (n:ℝ)^b * m ≤ 1/6 ∧ 20 ≤ ((start n:ℝ)-1)*η ∧
      (initial n x:ℝ)/b ≤ (n:ℝ)^(-η) ∧
      minimumSize ≤ initial n x ∧ (initial n x:ℝ) ≤ (n:ℝ)^x := by
  let t := initial n x
  let η := log 2 / log (n:ℝ)
  have hp := hn.plus
  have hL : 1 < log (n:ℝ) := by linarith only [hn.long]
  have hs : 40 * log (n:ℝ) + 1 ≤ (start n:ℝ) := by
    apply le_trans _ (start_sq n)
    linarith only [hn.long, mul_le_mul_of_nonneg_right
      (show 41 ≤ log (n:ℝ) by linarith only [hn.long]) hp.le]
  have hbig : (10:ℕ)^12 ≤ start n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hs, hn.long]
  have hmore : start n < t := by
    have h10 := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (show 1/10^12 ≤ x by linarith only [hl]))
    have h8 : (log (n:ℝ))^8 ≤ (n:ℝ)^x / (log (n:ℝ))^2 := by
      rw [le_div_iff₀ (by positivity)]
      exact (le_of_eq (by ring : (log (n:ℝ))^8 * log (n:ℝ)^2 = log (n:ℝ)^10)).trans h10
    apply Nat.le_floor
    rw [Nat.cast_succ]
    have h3 : 2 ≤ log (n:ℝ)^3 :=
      (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hL.le (by decide))
    have h5 : 1 ≤ log (n:ℝ)^5 := one_le_pow₀ hL.le
    linarith only [hn.start_le, h8, h5,
      mul_le_mul_of_nonneg_left h3 (pow_nonneg hp.le 5)]
  have ht : 0 < t := Nat.zero_lt_of_lt hmore
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hfloor : (t:ℝ) ≤ (n:ℝ)^x / (log (n:ℝ))^2 := Nat.floor_le (by positivity)
  have htop := hfloor.trans (div_le_self (by positivity) (one_le_pow₀ hL.le))
  refine ⟨2*t, η, hmore, show t < 2*t by omega, ?_, ?_, ?_, ?_,
    minimum_bound.trans (hbig.trans hmore.le), htop⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    have h10 : 6 ≤ log (n:ℝ)^10 :=
      (show 6 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hL.le (by decide))
    have h := hn.power (x := x) (y := 1) (by linarith only [hh])
    rw [rpow_one] at h
    linarith only [h, htop, mul_le_mul_of_nonneg_right h10 (rpow_pos_of_pos hn.pos x).le]
  · have hL4 := mul_le_mul_of_nonneg_right
      (show 4 ≤ log (n:ℝ) by linarith only [hn.long]) hp.le
    have htl : 4 * ((t:ℝ) * log (n:ℝ)) ≤ (n:ℝ)^x := by
      linarith only [(le_div_iff₀ (by positivity : 0 < log (n:ℝ)^2)).mp hfloor,
        mul_le_mul_of_nonneg_left hL4 ht0.le]
    have h1t := le_mul_of_one_le_left hp.le (Nat.one_le_cast.mpr ht)
    have absorb : 6 * (n:ℝ)^(2*t) ≤ exp ((n:ℝ)^x) := by
      have np := hn.pos
      rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by norm_num)
        (by positivity), log_pow, log_exp]
      push_cast
      linarith only [htl, h1t, hn.long, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith only [mul_le_mul_of_nonneg_left absorb hm0, hm]
  · unfold η
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [hs, mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ log 2 by linarith only [Real.log_two_gt_d9])
      (show 0 ≤ (start n:ℝ) - 1 by linarith only [hs, hp])]
  · change (t:ℝ) / ↑(2*t) ≤ (n:ℝ)^(-η)
    rw [show (t:ℝ) / ↑(2*t) = (2:ℝ)⁻¹ by push_cast; field_simp]
    rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hn.pos _),
      log_inv, log_rpow hn.pos, neg_mul, show η * log (n:ℝ) = log 2 from
        div_mul_cancel₀ _ hp.ne']

end Six.SeedScale
end

section
/- Six/Stopped.lean -/
/-! From either stop volume to the first state. This proof uses the precise
tuple length, including the divisor (log n)², at both starts. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostWalk WalkState RouteExitKernel

variable {n k : ℕ} {S : Finset (A n)} {z : Vector n k} {V : Law (A n)} {g : A n}
  {ord : Ordinary (A n)} {a u σ : ℝ}

theorem seed_of_vol (hn : Room n) (h : SeedData S V g z)
    (hV : ∀ b, V.mass b ≠ 0 → ord.L b ≤ ord.R)
    (ha : 0.0158 ≤ a) (hb : a ≤ 0.04795) (hu : 0 ≤ u) (htop : u ≤ 1.302)
    (slack : a + 2*u + 0.000001 ≤ 2*σ) (vol : Vol z ord u a) : Seed z ord a σ u := by
  let r := (n:ℝ)^u
  have hr : 1 ≤ r := one_le_rpow hn.one.le hu
  let B := WalkStabiliser.ball (metric z ord) r
  have non : B.Nonempty := ⟨1,WalkStabiliser.ball_one _ (zero_le_one.trans hr)⟩
  have pos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr non)
  let p := unifOn B non
  have hp : p.support = B := support_unifOn _ _
  let m := 1 / (B.card:ℝ)
  have hm : m * exp ((n:ℝ)^a) ≤ 1 := by
    rw [show m = 1 / (B.card:ℝ) from rfl,div_mul_eq_mul_div,one_mul]
    exact (div_le_one pos).2 ((exp_le_exp.mpr vol).trans_eq (exp_log pos))
  have hm0 : 0 ≤ m := by unfold m; positivity
  have bound : ∀ b, p.mass b ≤ m := by
    intro b
    unfold p
    rw [mass_unifOn]
    split
    · exact le_rfl
    · exact hm0
  have both (b : A n) (hmem : b ∈ p.support) :
      D z b ≤ r ∧ ord.L b ≤ ord.R * r^2 := by
    rw [hp] at hmem
    have both : max (D z b) (√(ord.L b / ord.R)) ≤ r :=
      (WalkStabiliser.mem_ball (metric z ord)).mp hmem
    obtain ⟨hey, ho⟩ := max_le_iff.mp both
    exact ⟨hey, by rw [mul_comm, ← div_le_iff₀ ord.pos]; exact (sqrt_le_iff.mp ho).2⟩
  have disp := fun b hb => (both b hb).1
  have sep := separates hn h (d := u - 0.00005) (by linarith only [htop]) (W := p.support)
    (by rw [sub_add_cancel]; exact disp)
  obtain ⟨b,η,more,lt,third,matching,price,ratio,minimum,top⟩ :=
    SeedScale.bounds hn ha hb m hm hm0
  have hstart := hn.start_low
  have hsize := hn.size
  have gap := WeightedGap.gap_law (n := n) (b := p) (V := V) (k := start n)
    (by omega) (by omega) (by omega) more lt third matching bound sep price ratio h.law.precise
  let i := index (Block.level (log n) (initial n a))
  obtain ⟨j,time,cost,linear⟩ := budget hn ha slack i top
  have mix := RouteExit.power_mixes (by omega) (by omega) gap time
  let μ := (PowerBase.W₁ p V)^j
  have e : Energy z μ ≤ _ := (SeedEnergy.bound (j := j) z p V hr disp h.energy).trans cost
  rw [Energy,TraceFinal.energy_eq] at e
  refine ⟨minimum,vol,μ.mass,⟨μ.mass_nonneg,μ.sum_mass⟩,e,
    SeedTrace.bound hn (by omega) (by omega) μ mix,?_⟩
  intro y hy
  exact (SeedLength.bound (j := j) ord p V hr (fun b hb => (both b hb).2) hV y hy).trans
    (linear ord.R ord.pos)

theorem prepared_of_stop (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (h : SeedData S V g z) (stop : VolumeStop z (ordinary hn gen)) :
    Prepared z (ordinary hn gen) := by
  have hV : ∀ b, V.mass b ≠ 0 → (ordinary hn gen).L b ≤ (ordinary hn gen).R := by
    intro b hh
    exact (length_iff gen (by positivity : 0 ≤ (n:ℝ)^(1.626:ℝ))).mpr
      (ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (h.law.short b hh))
  rcases stop with one|two
  · exact Or.inl (seed_of_vol hn h hV (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one)
  · exact Or.inr (seed_of_vol hn h hV (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) two)

end Six.OnAlt
#print axioms Six.OnAlt.prepared_of_stop
end
end

section
/- Six/CostTrainPower.lean -/
/-!
Power terms used for the estimates of θ and ξ in the training fee
(short-conjugates.tex, lines 3061–3071 and 3104–3152).
The integer certificate bounds the logarithm on both sides before
applying the reciprocal exponent. The two logarithms involving
`max b 100000` keep their arguments at least one even in the first row.
-/
namespace Six.CostTrainPower

open Six.CostLog

noncomputable def term (num : ℝ) (j : ℕ) (b H G : ℝ) :=
  (num * (1.434:ℝ)^j / b^H)^(1/G) - 1

/-- Fixed denominators are 100, 100000, 10, 100 and 10^10 for
`num`, `b`, `H`, `G` and `E` respectively. -/
def check (num j b H G E : ℕ) : Bool :=
  let m := max b 100000
  decide (100 ≤ num ∧ 0 < b ∧ 0 < G ∧
    10 * H * upper m 100000 <
      100 * (lower num 100 + j * lower 1434 1000) + 10 * H * lower m b ∧
    100 * (upper num 100 + j * upper 1434 1000) + 10 * H * upper m b ≤
      G * lower (10000000000 + E) 10000000000 + 10 * H * lower m 100000)


private theorem criterion {num b H G T : ℝ} {j : ℕ} (hn : 0 < num)
    (hb : 0 < b) (hg : 0 < G) (ht : 0 ≤ T)
    (hlo : 0 < Real.log num + j * Real.log 1.434 - H * Real.log b)
    (hhi : Real.log num + j * Real.log 1.434 - H * Real.log b ≤ G * Real.log (1 + T)) :
    0 < term num j b H G ∧ term num j b H G ≤ T := by
  let v := num * (1.434 : ℝ)^j / b^H
  have hv : 0 < v := by unfold v; positivity
  have hlog : Real.log (v ^ (1/G)) =
      (Real.log num + j * Real.log 1.434 - H * Real.log b) / G := by
    rw [Real.log_rpow hv]
    unfold v
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul hn.ne' (by positivity), Real.log_pow, Real.log_rpow hb]
    ring
  have hpos : 1 < v ^ (1/G) := by
    rw [← Real.log_lt_log_iff (by norm_num) (by positivity), Real.log_one, hlog]
    exact div_pos hlo hg
  have hle : v ^ (1/G) ≤ 1 + T := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), hlog, div_le_iff₀ hg,
        mul_comm (Real.log _)]
    exact hhi
  exact ⟨sub_pos.2 hpos, sub_le_iff_le_add'.2 hle⟩


theorem sound {num j b H G E : ℕ} (ok : check num j b H G E = true) :
    0 < term (num/100) j (b/100000) (H/10) (G/100) ∧
    term (num/100) j (b/100000) (H/10) (G/100) ≤ (E:ℝ)/10000000000 := by
  unfold check at ok
  dsimp only at ok
  obtain ⟨hn, hb, hg, hL, hU⟩ := of_decide_eq_true ok
  let m := max b 100000
  have hm : 0 < m := hb.trans_le (le_max_left _ _)
  have hN := bounds (a := num) (b := 100) (by decide) hn
  have hF := bounds (a := 1434) (b := 1000) (by decide) (by decide)
  have hP := bounds (a := m) (b := 100000) (by decide) (le_max_right _ _)
  have hQ := bounds (a := m) (b := b) hb (le_max_left _ _)
  have hE := bounds (a := 10000000000 + E) (b := 10000000000) (by decide)
    (Nat.le_add_right _ _)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hN hP hE hF
  rw [show (1434 : ℝ) / 1000 = 1.434 by norm_num] at hF
  rw [show ((10000000000 : ℝ) + E) / 10000000000 = 1 + E / 10000000000 by ring] at hE
  have hbLog : Real.log ((b : ℝ) / 100000) =
      Real.log ((m : ℝ) / 100000) - Real.log ((m : ℝ) / b) := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
    ring
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hH : 0 ≤ (H : ℝ) := by positivity
  have hG : 0 ≤ (G : ℝ) := by positivity
  have hnum : 0 < num := by omega
  have hL' : 10 * (H : ℝ) * upper m 100000 <
      100 * ((lower num 100 : ℝ) + j * (lower 1434 1000 : ℝ)) + 10 * H * (lower m b : ℝ) := by
    exact_mod_cast hL
  have hU' : 100 * ((upper num 100 : ℝ) + j * (upper 1434 1000 : ℝ)) + 10 * H * (upper m b : ℝ) ≤
      (G : ℝ) * lower (10000000000 + E) 10000000000 + 10 * H * (lower m 100000 : ℝ) := by
    exact_mod_cast hU
  apply criterion (by positivity) (by positivity) (by positivity) (by positivity)
  · rw [hbLog]
    linarith only [hL', hN.1, mul_le_mul_of_nonneg_left hF.1 hj,
      mul_le_mul_of_nonneg_left hP.2 hH, mul_le_mul_of_nonneg_left hQ.1 hH]
  · rw [hbLog]
    linarith only [hU', hN.2, mul_le_mul_of_nonneg_left hF.2 hj,
      mul_le_mul_of_nonneg_left hP.1 hH, mul_le_mul_of_nonneg_left hQ.2 hH,
      mul_le_mul_of_nonneg_left hE.1 hG]

end Six.CostTrainPower
end

section
/- Six/CostTrainXi.lean -/
/-!
The list-size coefficient in short-conjugates.tex, lines 1492–1498,
3101–3149. The certificate contains 21 entries with strides of 10,
followed by the terminal entry at offset 205. The coefficient 11 on
that last entry accounts for both terminal sums and the end term.
-/

namespace Six.CostTrainXi

/-- Here b is the reduced base, after subtracting 0.00001. -/
noncomputable def xi (N : ℕ) (b H G : ℝ) : ℝ :=
  0.000002 + ((∑ j ∈ Finset.range 21, CostTrainPower.term 4.86 (N+10*j) b H G / 2^j) +
    11 * CostTrainPower.term 4.86 (N+205) b H G / 2^20) / ((N:ℝ)+10)

/-- Clear the dyadic denominators in the first m terms. -/
private def weighted (es : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => weighted es j + es.getD j 0 * 2^(20-j)

private theorem cast_weighted (es : List ℕ) (m : ℕ) (hm : m ≤ 21) :
    (weighted es m : ℝ) / 2^20 =
      ∑ j ∈ Finset.range m, (es.getD j 0 : ℝ) / 2^j := by
  induction m with
  | zero => simp [weighted]
  | succ j ih =>
    rw [weighted, Nat.cast_add, add_div, ih (by omega), Finset.sum_range_succ]
    congr 1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- The last comparison is in units of 10⁻¹⁰ divided by 2²⁰(N+10). -/
def check (N b H G X : ℕ) (es : List ℕ) : Bool :=
  decide (es.length = 22) &&
  (List.range 21).all (fun j => CostTrainPower.check 486 (N+10*j) b H G (es.getD j 0)) &&
  CostTrainPower.check 486 (N+205) b H G (es.getD 21 0) &&
  decide (20000 * 2^20 * (N+10) + weighted es 21 + 11 * es.getD 21 0 ≤ X * 2^20 * (N+10))

private theorem finish {T U W E Z n : ℝ} (hn : 0 ≤ n)
    (ht : T ≤ W / 2^20 / 10000000000)
    (hu : U ≤ E / 10000000000)
    (hz : 20000 * 2^20 * (n+10) + W + 11 * E ≤ Z * 2^20 * (n+10)) :
    0.000002 + (T + 11 * U / 2^20) / (n+10) ≤ Z / 10000000000 := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [ht, hu, hz]

theorem sound {N b H G X : ℕ} {es : List ℕ} (h : check N b H G X es = true) :
    0 < xi N (b/100000) (H/10) (G/100) ∧
      xi N (b/100000) (H/10) (G/100) ≤ (X:ℝ)/10000000000 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨_, first⟩, last⟩, total⟩ := h
  let t (j : ℕ) := CostTrainPower.term 4.86 j (b/100000) (H/10) (G/100)
  have step {j E : ℕ} (hj : CostTrainPower.check 486 j b H G E = true) :
      0 < t j ∧ t j ≤ (E:ℝ)/10000000000 := by
    have hh := CostTrainPower.sound hj
    rw [show ((486:ℕ):ℝ) / 100 = 4.86 by norm_num] at hh
    exact hh
  have hlast := step last
  have hfirst (j : ℕ) (hj : j ∈ Finset.range 21) :=
    step (first j (Finset.mem_range.mp hj))
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range 21, t (N+10*j) / 2^j :=
    Finset.sum_nonneg fun j hj => div_nonneg (hfirst j hj).1.le (by positivity)
  have hsum : (∑ j ∈ Finset.range 21, t (N+10*j) / 2^j) ≤
      (weighted es 21 : ℝ) / 2^20 / 10000000000 := by
    rw [cast_weighted es 21 le_rfl, div_eq_mul_inv _ (10000000000:ℝ), Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← div_eq_mul_inv, div_right_comm (es.getD j 0 : ℝ)]
    exact div_le_div_of_nonneg_right (hfirst j hj).2 (by positivity)
  unfold xi
  constructor
  · exact add_pos_of_pos_of_nonneg (by norm_num)
      (div_nonneg (add_nonneg hnonneg
        (div_nonneg (mul_nonneg (by norm_num) hlast.1.le) (by positivity))) (by positivity))
  · refine finish (by positivity) hsum hlast.2 ?_
    exact_mod_cast total

end Six.CostTrainXi
end

section
/- Six/CostTrainPrice.lean -/
/-!
The mask coefficient and the final fee comparison, short-conjugates.tex,
lines 1492–1498, 3061–3071 and 3149. Clear denominators only at the last
step, after upper bounds for both coefficients and the training cost.
-/

namespace Six.CostTrainPrice

noncomputable def theta (b s p H G : ℝ) : ℝ :=
  if p = 0.5 then 4.01 ^ (1/G) - 1 else
    ((2*s-1 + 3.01) / (b - 0.00001)^H) ^ (1/G) - 1

def thetaCheck (b s p H G T : ℕ) : Bool :=
  if p = 5000 then CostTrainPower.check 401 0 (100*b - 1) 0 G T
  else CostTrainPower.check (2*s+201) 0 (100*b - 1) H G T

theorem base {b : ℕ} (hb : 1 ≤ b) :
    ((100*b-1:ℕ):ℝ)/100000 = (b:ℝ)/1000 - 0.00001 := by
  rw [Nat.cast_sub (by omega : 1 ≤ 100*b)]
  push_cast
  norm_num
  ring

theorem theta_sound {b s p H G T : ℕ} (hb : 1 ≤ b)
    (h : thetaCheck b s p H G T = true) :
    0 < theta (b/1000) (s/100) (p/10000) (H/10) (G/100) ∧
    theta (b/1000) (s/100) (p/10000) (H/10) (G/100) ≤ (T:ℝ)/10000000000 := by
  have heq : (p:ℝ)/10000 = 0.5 ↔ p = 5000 := by
    rw [div_eq_iff (by norm_num), show (0.5:ℝ) * 10000 = 5000 by norm_num]
    exact_mod_cast Iff.rfl
  unfold thetaCheck at h
  unfold theta
  simp only [heq]
  split at h
  next hp =>
    have ht := CostTrainPower.sound h
    rw [ite_eq_left hp]
    simpa only [CostTrainPower.term, pow_zero, mul_one, Nat.cast_zero, zero_div,
      Real.rpow_zero, div_one, show ((401:ℕ):ℝ) / 100 = 4.01 by norm_num] using ht
  next hp =>
    have ht := CostTrainPower.sound h
    have hs : ((2*s+201:ℕ):ℝ)/100 = 2*((s:ℝ)/100)-1 + 3.01 := by push_cast; norm_num; ring
    rw [ite_eq_right hp]
    simpa only [CostTrainPower.term, pow_zero, mul_one, base hb, hs] using ht


def check (c p t T X Z : ℕ) : Bool := decide (
  p ≤ 10*c ∧ X < 650000000 ∧
  (2+t)*T*1000000000 + X * (1000000000 + 201500*(10*c-p) + Z) < 9970000000000000000)

theorem sound {c p t T X Z : ℕ} {θ ξ z : ℝ}
    (h : check c p t T X Z = true)
    (hθ : θ ≤ (T:ℝ)/10000000000) (hξ : 0 < ξ) (hξ' : ξ ≤ (X:ℝ)/10000000000)
    (hz : z ≤ (Z:ℝ)/1000000000) :
    ξ < 0.065 ∧ (2+(t:ℝ))*θ + ξ*(1 + 2.015 * ((c:ℝ)/1000 - p/10000) + z) < 0.997 := by
  unfold check at h
  obtain ⟨hp, hx, hcost⟩ := of_decide_eq_true h
  have hc := (Nat.cast_lt (α := ℝ)).mpr hcost
  push_cast [Nat.cast_sub hp] at hc
  rify at hp hx
  refine ⟨by linarith only [hx, hξ'], ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 2+(t:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hz hξ.le
  have h₃ := mul_le_mul_of_nonneg_right hξ'
    (show 0 ≤ 1 + 2.015 * ((c:ℝ)/1000 - p/10000) + (Z:ℝ)/1000000000 from
      by linarith only [hp, Nat.cast_nonneg (α := ℝ) Z])
  linarith only [hc, h₁, h₂, h₃]

end Six.CostTrainPrice
end
