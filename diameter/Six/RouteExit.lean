import Six.RouteExitPower
import Six.RouteExitTuple
import Six.RouteExitEnergy
import Six.RouteExitScale
import Six.RouteExitMix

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
