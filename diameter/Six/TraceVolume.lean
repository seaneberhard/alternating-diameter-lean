import Six.TraceClimb
import Six.TraceMove
import Six.TraceOrdinary
import Six.RouteExit

/-!
# Ordinary volume to diameter, paper.tex lines 565–589 and 3211–3226

A uniform draw from the ball and the tuple law give a lazy walk with the
weighted comparison gap. Its square is positive in all representations.
Applying the collision climb to this very walk and using its return
probability in the Chebyshev estimate gives the price P(u).
-/

noncomputable section
namespace Six.TraceCover

open Real Filter Vtlean.NonVN Babai.Alt Diameter250 GroupDiameter
open Six.RouteExitKernel Six.OnAlt Six.TraceRegular

variable {n : ℕ} {S : Finset (A n)} {R u : ℝ}

theorem rounds (hn : Room n) {t : ℕ} (ht : (t:ℝ) ≤ (n:ℝ)^u) (hu : 0 ≤ u) :
    ∃ j : ℕ, 11*(t:ℝ)*log (n:ℝ) ≤ (j:ℝ)*(1/896) ∧
      (j:ℝ) ≤ (n:ℝ)^(u + 0.00000001) := by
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

theorem support {p V : Law (A n)} (hr : 0 ≤ R)
    (hp : p.support ⊆ ball S R) (hv : V.support ⊆ ball S R) :
    ((PowerBase.W₁ p V)^2).support ⊆ ball S (4*R) := by
  have h : (PowerBase.conv p V).support ⊆ ball S (2*R) := by
    intro g hg
    obtain ⟨x,hx,h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp h
    rw [two_mul]
    exact mem_ball_mul hr hr (hp hx) (hv hy)
  have hw : (PowerBase.W₁ p V).support ⊆ ball S (2*R) := by
    refine BuildWalk.half_support ?_ (BuildWalk.half_support h ?_)
    · simp
    · intro g hg
      obtain ⟨x,hx,rfl⟩ := Law.mem_support_map.mp hg
      exact mem_ball_inv (h hx)
  rw [pow_two]
  intro g hg
  obtain ⟨x,hx,h⟩ := Law.mem_support_bind.mp hg
  obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp h
  rw [show 4*R = 2*R + 2*R by ring]
  exact mem_ball_mul (by positivity) (by positivity) (hw hx) (hw hy)

/-- The separated set version permits any family of sufficiently small
atom mass supported in the indicated ball. -/
theorem from_family (hn : Room n) (cl : Climb n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ R)
    (hl : 0.0107 ≤ u) (hh : u ≤ 0.231)
    (p V : Law (A n)) (hp : p.support ⊆ ball S R) (hv : V.support ⊆ ball S R)
    (hV : RouteExitTuple.Precise V (start n))
    {m : ℝ} (hm : m * exp ((n:ℝ)^u) ≤ 1) (hm0 : 0 ≤ m) (bound : ∀ g, p.mass g ≤ m)
    (moving : ∀ g ∈ p.support, ∀ h ∈ p.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ)) :
    diam S ≤ R * (n : ℝ) ^ CostOpening.P u := by
  obtain ⟨t,b,η,more,lt,third,matching,price,ratio,past,low,top⟩ :=
    RouteExitScale.exists_scale_opening hn hl hh m hm hm0
  have hs := hn.start_low
  have hsize := hn.size
  obtain ⟨j,budget,time⟩ := rounds hn top (by linarith only [hl])
  have gap := WeightedGap.gap_law (n := n) (b := p) (V := V) (k := start n)
    (by omega) (by omega) (by omega) more lt third matching bound moving price ratio hV
  have mixed := RouteExit.power_mixes (by omega) (by omega) gap budget
  have hmix := RouteExitTuple.mixes (V := (PowerBase.W₁ p V)^j) (t := t)
    (by omega) (by omega) (by omega) mixed
  obtain ⟨pdef,kpos⟩ := RouteExitMix.square_positive (PowerBase.W₁ p V)
    (BuildWalk.reversible _)
  obtain ⟨M,hM,hcount,hret⟩ := cl hl _ pdef t j past low time
    (RouteExitMix.square_mixes _ _ _ hmix)
  apply (diameter hn gen (by positivity) _ kpos (support hr hp hv) hM hret).trans
  rw [← mul_assoc, mul_comm R]
  exact mul_le_mul_of_nonneg_right (cutoff_bound hn hl hh hcount) hr


/-- Full ordinary volume exit. The same ball supplies the uniform law and
the support of the opening law. -/
theorem from_level (hn : Room n) (cl : Climb n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ R)
    (hl : 0.0107 ≤ u) (hh : u ≤ 0.231)
    (lev : Level S R (start n)) (big : (n:ℝ)^u ≤ volume S R)
    (moving : ∀ g ∈ ball S R, ∀ h ∈ ball S R, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ)) :
    diam S ≤ R * (n : ℝ) ^ CostOpening.P u := by
  obtain ⟨_,μ,hμ⟩ := lev
  have hv : (TraceMove.onGroup μ).support ⊆ ball S R := by
    intro g hg
    by_contra h
    exact (Law.mem_support.mp hg) (show μ.weight g = 0 from μ.weight_off h)
  let p := unifOn (ball S R) ⟨1, one_ball _ _⟩
  have hp : p.support = ball S R := support_unifOn _ _
  have hc : 0 < ((ball S R).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
  let m : ℝ := 1 / (ball S R).card
  have hm : m * exp ((n : ℝ)^u) ≤ 1 := by
    unfold m
    rw [div_mul_eq_mul_div, one_mul, div_le_one hc]
    exact (Real.le_log_iff_exp_le hc).mp big
  have bound (g : A n) : p.mass g ≤ m := by
    unfold p m
    erw [mass_unifOn]
    split
    · exact le_rfl
    · positivity
  exact from_family hn cl gen hr hl hh p _ hp.subset hv hμ hm
    (by unfold m; positivity) bound (by rw [hp]; exact moving)

end Six.TraceCover

namespace Six.TraceOrdinary
open Real Filter Vtlean.NonVN Babai.Alt Diameter250

variable {n : ℕ} {S : Finset (A n)} {R u d : ℝ}

theorem Opening.volume_exit (o : Opening S) (hn : Room n) (cl : TraceCover.Climb n)
    (hr : 0 ≤ R) (hr' : 2 * R ≤ (n:ℝ)^(5.20:ℝ)) (hl : 0.0107 ≤ u) (hh : u ≤ 0.231)
    (lev : Level S R (start n)) (big : (n:ℝ)^u ≤ volume S R) :
    diam S ≤ R * (n : ℝ) ^ CostOpening.P u :=
  TraceCover.from_level hn cl o.gen hr hl hh lev big (o.separated hn hr hr')

theorem twice_radius (hn : Room n) (hd : d ≤ 5.19) :
    2 * (n:ℝ)^d ≤ (n:ℝ)^(5.20:ℝ) := by
  have two : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  exact (mul_le_mul_of_nonneg_right two (by positivity)).trans
    (hn.power (by linarith only [hd]))

theorem Opening.small_at (o : Opening S) (hn : Room n) (cl : TraceCover.Climb n)
    (hd : d ≤ 5.19) (hl : 0.0107 ≤ u) (hh : u ≤ 0.231)
    (lev : Level S ((n : ℝ)^d) (start n))
    (cheap : d + CostOpening.P u ≤ 6.21999) :
    volume S ((n : ℝ)^d) < (n : ℝ)^u := by
  by_contra! big
  have h := o.volume_exit hn cl (by positivity) (twice_radius hn hd) hl hh lev big
  rw [← Real.rpow_add hn.pos] at h
  exact o.large.not_ge (h.trans (Real.rpow_le_rpow_of_exponent_le hn.one.le cheap))

theorem Opening.small (o : Opening S) (hn : Room n) (cl : TraceCover.Climb n) :
    volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ) := by
  rw [show (22/1000:ℝ) = 0.022 by norm_num]
  exact o.small_at hn cl (by norm_num) (by norm_num) (by norm_num)
    o.level (by linarith only [CostOpening.first_volume])

end Six.TraceOrdinary
#print axioms Six.TraceOrdinary.Opening.small
