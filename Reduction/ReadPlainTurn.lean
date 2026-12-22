import Reduction.ReadPlainAdvance
import Reduction.ReadPlainSeed
import Reduction.ReadPlainSupport
import Reduction.ReadPlainOrder
import Reduction.ReadPlainGain

/-!
Section 5 for arbitrary permutation generators, up to the first failed
additive advance. A single involution persists through the additive
phase. The radius increases by n² once for its construction. A word of
order greater than n², found immediately or at T, ends the climb.
-/
noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
variable {n : ℕ} {S : Finset (Perms n)} {r : ℝ}

private lemma turn_price (hn : Large n) (hr : 1 ≤ r) {j : ℕ} (hj : j ≤ 86) :
    (n:ℝ)^j*((n:ℝ)^2*r) ≤ (n:ℝ)^(10^25:ℝ)*r := by
  rw [← mul_assoc,← pow_add,← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr)
  apply Real.rpow_le_rpow_of_exponent_le hn.one.le
  have h : ((j+2:ℕ):ℝ) ≤ 88 := by exact_mod_cast (show j+2 ≤ 88 by omega)
  exact h.trans (by norm_num)

/-- Retain the original logarithmic law when T is reached. This avoids a
comparison between the rounded levels T and first n. -/
private theorem finish_turn (hn : Large n) (hr : 1 ≤ r)
    (law : Level S r (Boot.first n))
    (scale : 1000*log (n:ℝ) ≤ (1/10^18:ℝ)*Boot.first n)
    {w : Perms n} (hw : w ∈ ball S ((n:ℝ)^46*r)) (ho : n^2 < orderOf w) :
    Level S ((n:ℝ)^(10^25:ℝ)*r) (start n) := by
  have up : r ≤ (n:ℝ)^46*r :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ hn.one.le)
  have done := Plain.finish_high_order hn (hr.trans up) (law.radius up)
    (by norm_num : (0:ℝ) < 1/10^18) (by norm_num) scale hw ho
  apply done.radius
  rw [← mul_assoc,← Real.rpow_natCast (n:ℝ) 46,← Real.rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (zero_le_one.trans hr)

/-- A failed additive advance leaves both the current law and the involution
at the reported radius R. All other branches reach the opening law. -/
theorem first_phase (hn : Large n) (hr : 1 ≤ r) (law : Level S r (Boot.first n)) :
    Level S ((n:ℝ)^(10^25:ℝ)*r) (start n) ∨
      ∃ (k : ℕ) (R : ℝ) (a : Perms n),
        r ≤ R ∧ R ≤ (n:ℝ)^46*r ∧ Boot.first n ≤ k ∧ k < advanceTarget n ∧
        Level S R k ∧ a ∈ ball S R ∧ orderOf a = 2 ∧
        Boot.first n ≤ (fixed a).card+2 ∧ n < 4*(moved a).card ∧
        volume S (8*R) < k*log (n:ℝ) + (1/10^18:ℝ)*Boot.first n*log n := by
  have scale : 1000*log (n:ℝ) ≤ (1/10^18:ℝ)*Boot.first n :=
    advance_scale (C:=10^26) hn (by norm_num) (by norm_num) le_rfl
  have r0 := zero_le_one.trans hr
  have qmin := (Boot.first_stage hn).kmin
  have room := hn.room (le_refl _)
  have cost : (n:ℝ)^44*((n:ℝ)^2*r) = (n:ℝ)^46*r := by
    rw [← mul_assoc,← pow_add]
  rcases Plain.Seed.single r0 law (by omega : Boot.first n-2+2 ≤ Boot.first n) with
    ⟨w,hw,ho⟩ | ⟨a,ha,wit⟩
  · have up : r ≤ (n:ℝ)^46*r := le_mul_of_one_le_left r0 (one_le_pow₀ hn.one.le)
    exact .inl (finish_turn hn hr law scale (ball_mono up hw) ho)
  have up : r ≤ (n:ℝ)^2*r := le_mul_of_one_le_left r0 (one_le_pow₀ hn.one.le)
  have stage := law.radius up
  rcases le_or_gt (4*(moved a).card) n with small | large
  · have low := stage.restrict (by omega : 3 ≤ Boot.first n)
    have done := Plain.small_level (by have := hn.size; omega)
      (r0.trans up) low ha wit.ne small room
    exact .inl (done.radius (turn_price hn hr (by decide)))
  rcases Plain.advance_additive hn (hr.trans up) stage (by norm_num : (1/10^18:ℝ) ≤ 1) scale with
    done | target | ⟨k,R,lo,hi,rR,Rcap,lev,failed⟩
  · exact .inl (done.radius (turn_price hn hr (by decide)))
  · rw [cost] at target
    obtain ⟨w,hw,ho⟩ := Plain.order_from_level (n:=n)
      (by have := hn.size; omega) (by linarith only [hn.L]) le_rfl target
    exact .inl (finish_turn hn hr law scale hw ho)
  rw [cost] at Rcap
  exact .inr ⟨k,R,a,up.trans rR,Rcap,lo,hi,lev,ball_mono rR ha,
    orderOf_eq_prime wit.sq wit.ne,by have := wit.count;omega,large,failed⟩

#print axioms Babai.Alt.Reading.Plain.first_phase

end Babai.Alt.Reading.Plain
end
