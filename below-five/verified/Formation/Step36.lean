import Formation.Step35

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/RouteExitPower.lean -/
/-!
# The exact power of the lazy weighted walk

The weighted comparison walk of paper.tex 2117 is PowerBase.W₁.
PowerDamp expects M applied to two symmetric laws. In both slots take
the moving part of this walk. This preserves the single-step law exactly.
-/
noncomputable section
namespace Six.RouteExit
open GroupDiameter Babai.Alt RouteExitKernel

variable {G : Type*} [Group G]

theorem steps_eq_pow (a : Law G) (j : ℕ) : PowerBase.walk a j = a^j := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    rw [PowerBase.walk, ih, pow_succ']
    rfl

theorem moving_symm (a : Law G) : PowerBase.Symm (BuildWalk.moving a) := by
  intro f
  simp only [BuildWalk.moving_ex, inv_inv]
  rw [add_comm (a.ex f)]

theorem step_eq_M (a : Law G) :
    BuildWalk.step a = PowerBase.M (BuildWalk.moving a) (BuildWalk.moving a) := by
  apply Law.ext'
  intro f
  rw [BuildWalk.step_ex, PowerBase.M, BuildWalk.half_ex, BuildWalk.half_ex, Law.ex_pure]
  ring

theorem power_mixes {n t j : ℕ} {b V : Law (A n)} (hn : 1 ≤ n) (ht : t ≤ n)
    (h : PowerBase.Gap (PowerBase.W₁ b V) (Tuples n t) (1/896))
    (budget : 11*(t:ℝ)*Real.log n ≤ (j:ℝ)*(1/896)) :
    (RandomPrefix.asMean ((PowerBase.W₁ b V)^j)).Mixes (Tuples n t) (precision n t) := by
  rw [← steps_eq_pow, PowerBase.W₁, step_eq_M]
  rw [PowerBase.W₁, step_eq_M] at h
  exact PowerDamp.mixes hn ht (moving_symm _) (moving_symm _) (by norm_num) h budget

end Six.RouteExit
end
end

section
/- Six/RouteExitEnergy.lean -/
/-! The error budget for passing from a family of short routes to the
symmetrized lazy walk and its square. See paper.tex lines 2117 and 2460–2463,
the displacement part of the test at 3228, and the exit price at 3275–3278. -/

noncomputable section
open Real GroupDiameter Babai.Alt Vtlean.NonVN Diameter250
namespace Six.RouteExitEnergy
open TraceFinal OnAlt
variable {n k : ℕ} {b V a : Law (A n)} {z : OnAlt.Vector n k} {d : ℝ}

theorem energy_expectation (z : OnAlt.Vector n k) (p : Law (A n)) :
    Energy z p = p.ex (fun g => D z g ^ 2) := by
  rw [Energy, TraceFinal.energy_eq, Law.ex_eq_sum_mass]

/-- A convolution need not be symmetric. -/
theorem energy_mul (z : OnAlt.Vector n k) (p q : Law (A n)) :
    Energy z (p * q) ≤ 2 * Energy z p + 2 * Energy z q := by
  simp only [energy_expectation, GroupDiameter.ex_mul]
  calc
    _ ≤ p.ex (fun g => q.ex (fun h => 2 * D z g ^ 2 + 2 * D z h ^ 2)) := by
      apply p.ex_mono
      intro g
      apply q.ex_mono
      intro h
      refine (pow_le_pow_left₀ (norm_nonneg _) (D_mul z g h) 2).trans ?_
      nlinarith only [sq_nonneg (D z g - D z h)]
    _ = _ := by simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul]

theorem lazy_energy (z : OnAlt.Vector n k)
    (ha : ∀ f : A n → ℝ, a.ex f = (f 1 + ((b * V).ex f + (b * V).ex (fun h => f h⁻¹))/2)/2) :
    Energy z a = Energy z (b * V) / 2 := by
  rw [energy_expectation, energy_expectation, ha]
  have hone : D z 1 = 0 := by simp [D]
  simp only [hone, D_inv]
  ring

/-- The walk keeps the allowed displacement after the final two steps.
The exponent gap swallows all constant factors uniformly for d ≥ 0. -/
theorem exit_energy
    (ha : ∀ f : A n → ℝ, a.ex f = (f 1 + ((b * V).ex f + (b * V).ex (fun h => f h⁻¹))/2)/2)
    (hn : Diameter250.Room n) (hd : 0 ≤ d)
    (hb : ∀ g ∈ b.support, D z g ≤ (n:ℝ)^(d+0.00005))
    (hV : Energy z V ≤ 4) :
    Energy z (a ^ 2) ≤ ((n:ℝ)^(d+0.0001))^2 := by
  have hE : Energy z b ≤ ((n:ℝ)^(d+0.00005))^2 := by
    rw [energy_expectation]
    exact b.ex_le_const_support (fun g hg => pow_le_pow_left₀ (norm_nonneg _) (hb g hg) 2)
  have h1 : 1 ≤ (n:ℝ)^(d+0.00005) := one_le_rpow hn.one.le (by linarith only [hd])
  have hL : 5 ≤ Real.log (n:ℝ)^10 := by
    have h : 2 ≤ Real.log (n:ℝ) := by linarith only [hn.long]
    exact (by norm_num : (5:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) h _)
  have h5 : 5 * (n:ℝ)^(d+0.00005) ≤ (n:ℝ)^(d+0.0001) :=
    (mul_le_mul_of_nonneg_right hL (zero_le_one.trans h1)).trans (hn.power (by linarith))
  rw [pow_two a]
  refine le_trans (energy_mul z a a) ?_
  rw [lazy_energy z ha]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h5 2)
  nlinarith only [energy_mul z b V, hE, hV, one_le_pow₀ h1 (n := 2)]

end Six.RouteExitEnergy
end
end

section
/- Six/RouteExitScale.lean -/
/-!
The two tuple lengths in the volume exit of paper.tex 2106–2119, 2460,
3228 and 3270–3277. The smaller length is the one used in the trace test.
At the larger length the mass bound still absorbs the tuple count.
-/
namespace Six.RouteExitScale

open Real Diameter250 Babai.Alt GroupDiameter

variable {n : ℕ} {u : ℝ}

/-- The gap between the two lengths gives a power saving even after
rounding. Both choices are uniform over the final walk's certified rows. -/
theorem exists_scale_opening (hn : Room n) (hl : 0.0107 ≤ u) (hh : u ≤ 0.231)
    (m : ℝ) (hm : m * exp ((n:ℝ)^u) ≤ 1) (hm0 : 0 ≤ m) :
    ∃ (t b : ℕ) (η : ℝ), start n < t ∧ t < b ∧ 3*b ≤ n ∧
      (n:ℝ)^b * m ≤ 1/6 ∧ 20 ≤ ((start n:ℝ)-1)*η ∧ (t:ℝ)/b ≤ (n:ℝ)^(-η) ∧
      PastThreshold n t ∧ (u - 0.0000000002)*log (n:ℝ) ≤ log (t:ℝ) ∧
      (t:ℝ) ≤ (n:ℝ)^u := by
  let a := u - 0.0000000002
  let c := u - 0.00000000005
  let η : ℝ := 0.00000000002
  let t : ℕ := ⌈(n:ℝ)^a⌉₊
  let b : ℕ := ⌈(n:ℝ)^c⌉₊
  have ha : 1/10^12 ≤ a := by unfold a; linarith only [hl]
  have hc : 0 ≤ c := by unfold c; linarith only [hl]
  have hL : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have h10 : 4 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have h9 : 4 ≤ log (n:ℝ)^9 :=
      (show 4 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hL (by decide))
    rw [show (10:ℕ) = 9+1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right h9 hn.plus.le
  have h6 : 6 ≤ log (n:ℝ)^10 := by linarith only [h10, hn.long]
  have hta : (n:ℝ)^a ≤ (t:ℝ) := Nat.le_ceil _
  have hbc : (n:ℝ)^c ≤ (b:ℝ) := Nat.le_ceil _
  have h1a : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [ha])
  have h1c := one_le_rpow hn.one.le hc
  have ht : (t:ℝ) ≤ 2 * (n:ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans h1a)).le.trans (by linarith only [h1a])
  have hb : (b:ℝ) ≤ 2 * (n:ℝ)^c :=
    (Nat.ceil_lt_add_one (zero_le_one.trans h1c)).le.trans (by linarith only [h1c])
  have hb0 : 0 < (b:ℝ) := (rpow_pos_of_pos hn.pos _).trans_le hbc
  have hmuch : log (n:ℝ)^10 ≤ (t:ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le ha).trans hta)
  have hs : start n < t := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact hn.start_le.trans_lt ((pow_lt_pow_right₀ (by linarith only [hn.long])
      (by decide : (5:ℕ) < 10)).trans_le hmuch)
  have hra : (t:ℝ) ≤ (n:ℝ)^(-η+c) := by
    apply ht.trans
    exact (mul_le_mul_of_nonneg_right (by linarith only [h6] : 2 ≤ log (n:ℝ)^10)
      (zero_le_one.trans h1a)).trans (hn.power (by unfold a η c; linarith))
  have hr : (t:ℝ)/b ≤ (n:ℝ)^(-η) := by
    apply (div_le_iff₀ hb0).2
    rw [rpow_add hn.pos] at hra
    exact hra.trans (mul_le_mul_of_nonneg_left hbc (rpow_pos_of_pos hn.pos _).le)
  have htb : t < b := Nat.cast_lt (α := ℝ) |>.mp
    ((div_lt_one hb0).mp (hr.trans_lt (rpow_lt_one_of_one_lt_of_neg hn.one
      (by unfold η; norm_num))))
  have hb3 : 3*b ≤ n := by
    have bound := hn.power (x := c) (y := 1) (by unfold c; linarith only [hh])
    rw [rpow_one] at bound
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hb, bound, mul_le_mul_of_nonneg_right h6 (zero_le_one.trans h1c)]
  have hlog : a * log (n:ℝ) ≤ log (t:ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log (rpow_pos_of_pos hn.pos _) hta
  refine ⟨t, b, η, hs, htb, hb3, ?_, ?_, hr, ?_, hlog, ?_⟩
  · have twice : 2 * ((b:ℝ) * log (n:ℝ)) ≤ (n:ℝ)^u := by
      have h := hn.power (x := c) (y := u) (by unfold c; linarith)
      linarith only [h, mul_le_mul_of_nonneg_right hb hn.plus.le,
        mul_le_mul_of_nonneg_right h10 (zero_le_one.trans h1c)]
    have big : log (n:ℝ) ≤ (b:ℝ) * log (n:ℝ) :=
      le_mul_of_one_le_left hn.plus.le (h1c.trans hbc)
    have absorb : 6 * (n:ℝ)^b ≤ exp ((n:ℝ)^u) := by
      have np := hn.pos
      rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by norm_num)
        (by positivity), log_pow, log_exp]
      linarith only [twice, big, hn.long, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith only [mul_le_mul_of_nonneg_left absorb hm0, hm]
  · have hs2 := (le_self_pow₀ hL (by decide : (2:ℕ) ≠ 0)).trans (start_sq n)
    unfold η
    linarith only [hs2, hn.long]
  · have htlog : 1 ≤ log (t:ℝ) := by
      linarith only [hlog, hn.long, mul_le_mul_of_nonneg_right ha hn.plus.le]
    refine ⟨by have := hn.start_low; omega, by omega, ?_⟩
    apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg t) htlog)
    have hstart : (1000 * log (n:ℝ))^2 ≤ (start n:ℝ) := Nat.le_ceil _
    linarith only [hstart, Nat.cast_le (α := ℝ) |>.mpr hs.le]
  · exact hra.trans (rpow_le_rpow_of_exponent_le hn.one.le (by unfold η c; linarith))

/-- Specialization used in the later walk. -/
theorem exists_scale (hn : Room n) (hl : 0.06 ≤ u) (hh : u ≤ 0.231)
    (m : ℝ) (hm : m * exp ((n:ℝ)^u) ≤ 1) (hm0 : 0 ≤ m) :
    ∃ (t b : ℕ) (η : ℝ), start n < t ∧ t < b ∧ 3*b ≤ n ∧
      (n:ℝ)^b * m ≤ 1/6 ∧ 20 ≤ ((start n:ℝ)-1)*η ∧ (t:ℝ)/b ≤ (n:ℝ)^(-η) ∧
      PastThreshold n t ∧ (u - 0.0000000002)*log (n:ℝ) ≤ log (t:ℝ) ∧
      (t:ℝ) ≤ (n:ℝ)^u :=
  exists_scale_opening hn (by linarith only [hl]) hh m hm hm0

end Six.RouteExitScale
end

section
/- Six/RouteExitMix.lean -/
/-!
Passing from a symmetric law to a positive walk in the fixed-letter exit.
See paper.tex, lines 2460–2463 and 3198–3209. Squaring preserves mixing at
the same tuple size, and the same square works in both representations.
-/

namespace Six.RouteExitMix

open GroupDiameter Babai.Alt Six.OnAlt Six.TraceRegular

variable {n : ℕ}

theorem square_positive (a : Law (A n))
    (ha : ∀ f : A n → ℝ, a.ex (fun g => f g⁻¹) = a.ex f) :
    PositiveDefinite (extend (a ^ 2)) ∧ (K (a ^ 2).mass).PosSemidef := by
  have hinv : a.map (·⁻¹) = a := Law.ext' ha
  have hsq : a ^ 2 = symmetrize a := by rw [symmetrize, hinv, pow_two]
  rw [hsq, BlockMix.extend_symmetrize]
  exact ⟨positiveDefinite_symmetrize _, BlockMix.K_posSemidef (BlockMix.mass_symmetrize a)⟩

theorem square_mixes (a : Law (A n)) (j t : ℕ) (h : Mixes (extend (a ^ j)) t) :
    Mixes ((extend (a ^ 2)) ^ j) t := by
  rw [← extend_pow, ← pow_mul, two_mul, pow_add, extend_pow]
  exact h.mul_right _

end Six.RouteExitMix
end

section
/- Six/RouteExit.lean -/
/-!
# Fixed-letter volume exit for the final block alternative

See paper.tex 2106–2124, 2460–2463 and 3270–3278. The walk samples a
uniform word from the separated family, then the opening law, with a half
wait and reversal. Its square has a positive kernel and mixes by the same
stated deadline. Only the cost of the square is charged to the vector.
-/

noncomputable section
namespace Six.RouteExit
open Real Finset GroupDiameter Babai.Alt Diameter250 RouteExitKernel OnAlt

variable {n k : ℕ} {u d : ℝ}

theorem rounds (hn : Room n) {t : ℕ} (ht : (t:ℝ) ≤ (n:ℝ)^u) (hu : 0 ≤ u) :
    ∃ j : ℕ, 11*(t:ℝ)*log (n:ℝ) ≤ (j:ℝ)*(1/896) ∧
      (j:ℝ) ≤ (n:ℝ)^(u + 0.0001) := by
  have hp := hn.plus
  let j := ⌈9856 * (t:ℝ) * log (n:ℝ)⌉₊
  refine ⟨j, ?_, ?_⟩
  · linarith only [show 9856 * (t:ℝ) * log (n:ℝ) ≤ (j:ℝ) from Nat.le_ceil _]
  have hL : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have h9 : 10000 ≤ log (n:ℝ) ^ 9 :=
    (show 10000 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hL (by decide))
  have h10 : 10000 * log (n:ℝ) ≤ log (n:ℝ) ^ 10 := by
    rw [show (10:ℕ) = 9+1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right h9 hp.le
  have h1 := one_le_rpow hn.one.le hu
  have hceil : (j:ℝ) < 9856 * (t:ℝ) * log (n:ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  apply le_trans _ (hn.power (x := u) (by linarith))
  linarith only [hceil, mul_le_mul_of_nonneg_right ht hp.le,
    mul_le_mul_of_nonneg_right h10 (zero_le_one.trans h1),
    one_le_mul_of_one_le_of_one_le h1 hL]

/-- Obtain the tuple test at the prescribed time from a bound on atom mass
and a separation estimate on the support. No upper bound on the support
size is used. -/
theorem lazy_test (hn : Room n) (hl : 0.06 ≤ u) (hh : u ≤ 0.231)
    (p V : Law (A n)) (hV : RouteExitTuple.Precise V (start n))
    {m : ℝ} (hm : m * exp ((n:ℝ)^u) ≤ 1) (hm0 : 0 ≤ m) (bound : ∀ g, p.mass g ≤ m)
    (moving : ∀ g ∈ p.support, ∀ h ∈ p.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ)) :
    PowerPrice.Test (extend ((PowerBase.W₁ p V)^2)) u u ∧
      (TraceRegular.K ((PowerBase.W₁ p V)^2).mass).PosSemidef := by
  obtain ⟨t,b,η,more,lt,third,matching,price,ratio,past,low,top⟩ :=
    RouteExitScale.exists_scale hn hl hh m hm hm0
  have hs := hn.start_low
  have hsize := hn.size
  have hu : 0 ≤ u := by linarith only [hl]
  obtain ⟨j,budget,time⟩ := rounds hn top hu
  have gap := WeightedGap.gap_law (n := n) (b := p) (V := V) (k := start n)
    (by omega) (by omega) (by omega) more lt third matching bound moving price ratio hV
  have mixed := power_mixes (by omega) (by omega) gap budget
  have hmix := RouteExitTuple.mixes (V := (PowerBase.W₁ p V)^j) (t := t)
    (by omega) (by omega) (by omega) mixed
  obtain ⟨pdef,kpos⟩ := RouteExitMix.square_positive (PowerBase.W₁ p V)
    (BuildWalk.reversible _)
  exact ⟨⟨pdef, by linarith only [hl], by linarith only [hh], hu, t, j, past, low, time,
    RouteExitMix.square_mixes _ _ _ hmix⟩, kpos⟩

theorem early {z : OnAlt.Vector n k} (hn : Room n) (hl : 0.06 ≤ u) (hh : u ≤ 0.231)
    (hd : 0 ≤ d) (W : Finset (A n)) (hW : exp ((n:ℝ)^u) ≤ (W.card : ℝ))
    (hshort : ∀ g ∈ W, TraceFinal.D z g ≤ (n:ℝ)^(d + 0.00005))
    (hmove : ∀ g ∈ W, ∀ h ∈ W, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (V : Law (A n)) (hV : RouteExitTuple.Precise V (start n)) (henergy : Energy z V ≤ 4) :
    Early z u d := by
  have hpos := (exp_pos _).trans_le hW
  have hw : W.Nonempty := card_pos.mp (Nat.cast_pos.mp hpos)
  let p := unifOn W hw
  have hs : p.support = W := support_unifOn _ _
  let m : ℝ := 1 / W.card
  have hm : m * exp ((n:ℝ)^u) ≤ 1 := by
    rw [show m = 1 / (W.card:ℝ) from rfl, div_mul_eq_mul_div, one_mul]
    exact (div_le_one hpos).mpr hW
  have h0 : 0 ≤ m := by unfold m; positivity
  have hb : ∀ g, p.mass g ≤ m := by
    intro g
    unfold p
    rw [mass_unifOn]
    split
    · exact le_rfl
    · exact h0
  obtain ⟨test,pos⟩ := lazy_test hn hl hh p V hV hm h0 hb (by rw [hs]; exact hmove)
  refine ⟨(PowerBase.W₁ p V)^2, test, pos, ?_⟩
  apply RouteExitEnergy.exit_energy (b := p) (V := V) _ hn hd _ henergy
  · intro f
    rw [PowerBase.W₁, BuildWalk.step_ex, BuildWalk.moving_ex]
    rfl
  · rw [hs]
    exact hshort

end Six.RouteExit
end
end

section
/- Six/Assembly.lean -/
/-! The last walk. The fixed test is on the entire displacement ball, so a
negative answer covers both the actual powers and the reading argument.
See the two starts and the four intervals at lines 3211–3308. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostBounds CostWalk WalkState WalkCondition WalkOrbit

variable {n k : ℕ} {S : Finset (A n)} {z : Vector n k} {V : Law (A n)} {g : A n}

def ordinary (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Ordinary (A n) :=
  ⟨length S,(n:ℝ)^(1.626:ℝ),rpow_pos_of_pos hn.pos _,length_unit _,length_sub gen,length_inv gen⟩

def Hit (z : Vector n k) (s r : ℝ) : Prop :=
  ∃ a : A n, a ≠ 1 ∧ D z a ≤ s * (n:ℝ)^(0.002:ℝ) ∧
    (n:ℝ)^r ≤ (Finset.univ.filter (fun i : Fin n => a.val i = i)).card

structure Choice (n : ℕ) (x s u r e d l W σ : ℝ) : Prop where
  large : (n:ℝ)^(0.71865:ℝ) ≤ s
  limits : Limits x 0.125 u r e
  tree : CostRoute.Valid e d l u W
  lower : 0.71865 ≤ σ
  upper : σ < 2.011
  radius : log s / log n ≤ σ + 0.00002
  cheap : displacement σ (fee r) u W < 2.52

variable {ord : Ordinary (A n)} {x s u r e d l W σ : ℝ} {t : ℕ} {ν : A n → ℝ}

def Few (ν : A n → ℝ) (x r : ℝ) : Prop :=
  ∀ m ≤ BlockNext.M (index x), ∀ a : A n, a ≠ 1 → power (gram ν) m a ≠ 0 →
    ((Finset.univ.filter (fun i : Fin n => a.val i = i)).card : ℝ) < (n:ℝ)^r

def ReadingAt (z : Vector n k) (ord : Ordinary (A n)) (x s r : ℝ) (t : ℕ) : Prop :=
  Nonempty (WalkRun.Reading n (metric z ord) (index (BlockReady.target n x r t))
    (BlockReady.next_radius n x r t s) (nextSize (index x) r x t))

/-- A reading can use all the already established traces of the current block. -/
structure LocalInputs (z : Vector n k) (ord : Ordinary (A n)) : Prop where
  prepared : Prepared z ord
  fixed : ∀ {x s u r e d l W σ t ν}, State z ord x s t ν →
    Choice n x s u r e d l W σ → Hit z s r → Many z u (displacement σ (fee r) u W)
  reading : ∀ {x s u r e d l W σ t ν}, State z ord x s t ν →
    Choice n x s u r e d l W σ → ¬ Hit z s r → BlockReady.Data ν x r t →
    ReadingAt z ord x s r t

theorem exit_fixed (hn : Room n) (seed : SeedData S V g z)
    (ch : Choice n x s u r e d l W σ) (words : Many z u (displacement σ (fee r) u W)) :
    Early z u (displacement σ (fee r) u W) := by
  obtain ⟨w,vol,short⟩ := words
  exact RouteExit.early hn ch.limits.target ch.limits.cap
    (displacement_pos ch.tree ch.limits ch.lower) w vol short
    (separates hn seed ch.cheap short) V seed.law.precise seed.energy

def Current (z : Vector n k) (ord : Ordinary (A n)) (x s : ℝ) : Prop :=
  (n:ℝ)^(0.71865:ℝ) ≤ s ∧ ∃ t ν, State z ord x s t ν

theorem iterate (hn : Room n) (seed : SeedData S V g z)
    (localData : LocalInputs z ord) : Dynamics z (Current z ord) := by
  constructor
  · rcases WalkState.opening hn localData.prepared with ⟨ν,h⟩|⟨ν,h⟩
    · exact Or.inl ⟨le_rfl,_,ν,h⟩
    · exact Or.inr ⟨rpow_le_rpow_of_exponent_le hn.one.le (by norm_num),_,ν,h⟩
  · rintro x s ⟨_,t,ν,h⟩ hx
    exact BlockReady.active hn h.ready hx
  · rintro x s u r e d l w σ ⟨big,t,ν,h⟩ hs _ lim tree lower upper price cheap
    have ch : Choice n x s u r e d l w σ := ⟨big,lim,tree,lower,upper,price,cheap⟩
    by_cases hit : Hit z s r
    · exact Or.inl (exit_fixed hn seed ch (localData.fixed h ch hit))
    have few : Few ν x r :=
      (BlockSupport.dichotomy z ν (index x) r h.support).resolve_left hit
    have data := BlockActual.data hn h.ready lim.rho_low few
    obtain ⟨μ,hμ⟩ := WalkState.advance hn h hs lim.order lim.rho_low lim.rho_high data
      (localData.reading h ch hit data)
    have inc (i j : Fin 4) : 1 ≤ BlockNext.scale i j := by
      have one : 1 ≤ BlockNext.S i := by fin_cases i <;> norm_num [BlockNext.S]
      unfold BlockNext.scale
      split <;> linarith only [one]
    exact Or.inr ⟨BlockReady.target n x r t, advance_size (index x) h.ready.pos h.ready.level,
      big.trans (le_mul_of_one_le_left hs.le (inc _ _)),_,μ,hμ⟩

/-- Conditional on the initial ordinary walk and local estimates. -/
theorem uniform_of_local
    (build : ∀ᶠ n : ℕ in atTop, ∀ (hn : Room n) {S : Finset (A n)}
      (gen : Subgroup.closure (S : Set (A n)) = ⊤), (n:ℝ)^(6.21999:ℝ) < diam S →
        StartResult S ∧ ∀ {k}, 0 < k → k ≤ Fintype.card (A n) →
          ∀ V g (z : Vector n k), SeedData S V g z → LocalInputs z (ordinary hn gen)) :
    Faster.RealBound (6.22:ℝ) := by
  apply uniform_of_construction
  filter_upwards [eventually_room,build] with n hn make
  intro S gen
  rcases le_or_gt (diam S : ℝ) ((n:ℝ)^(6.21999:ℝ)) with easy|hard
  · exact Or.inl easy
  obtain ⟨op,steps⟩ := make hn gen hard
  refine Or.inr (from_seed hn gen op ?_)
  intro k hk hk' V g z h
  exact ⟨_,iterate hn h (steps hk hk' V g z h)⟩

end Six.OnAlt
#print axioms Six.OnAlt.uniform_of_local
end
end
