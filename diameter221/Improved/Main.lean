import Improved.Boot
import Improved.Account
import Improved.Powers
import Improved.FastEnd
import Bridge

/-!
# Alternating groups with arbitrary generators

We give the section four replacement on its own, then assemble the
complete diameter bound. The prefactor is independent of the marking.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250
variable {n t k j : ℕ} {r R : ℝ} {S : Finset (A n)}
open Babai

/-- The section four replacement, with the original volume threshold. -/
theorem section_four_fast :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
      Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ r →
      Level S r (start n) → (n:ℝ)^(1/10^7:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(48:ℝ) * r := by
  have b : log (1 / (9999/10^11:ℝ)) ≤ 16122/1000 := by
    rw [show (1:ℝ)/(9999/10^11) = (10000/9999) * 10^7 by norm_num]
    exact (log_decimal 7 (by norm_num : (0:ℝ) < 10000/9999)).trans (by norm_num)
  have h := Fast.end_cost (by norm_num : 1/10^11 ≤ (9999/10^11:ℝ))
    (by linarith only [b] : 287/100 * log (1 / (9999/10^11:ℝ)) + 1/100 ≤ 467/10)
  filter_upwards [eventually_room,h] with n hn cost
  intro S r gen hr lev high
  exact volume_exit hn (by norm_num) (by norm_num) (by norm_num) cost
    (by norm_num) (by norm_num) gen hr lev high

namespace Later
lemma rich_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ) < diam S → Rich S (n:ℝ) := by
  have c : 0 < powerCoefficient := BGT.Gap.Power.certified_endpoint.{0}.positive
  let δ : ℝ := powerExponent - 257/100
  have p : 0 < δ := by norm_num [δ,powerExponent]
  filter_upwards [eventually_room,eventually_log ((powerCoefficient⁻¹)^(δ⁻¹))] with n hn high
  intro S gen large
  have a := rpow_le_rpow (by positivity) high p.le
  rw [rpow_inv_rpow (by positivity) p.ne'] at a
  have b : 1 ≤ powerCoefficient * log (n:ℝ)^δ := by rwa [mul_comm,← inv_le_iff_one_le_mul₀ c]
  have e := endpoint_growth n (by have := hn.size;omega) S gen _ hn.one.le large
  apply le_trans _ e
  have lp := hn.plus
  apply (le_mul_of_one_le_left (rpow_pos_of_pos lp (257/100)).le b).trans
  rw [mul_assoc,← rpow_add lp,show δ+257/100=powerExponent by unfold δ;ring]

lemma begin_at_six (hn : Tall n) (amp : Initial.Ample n) (v : Rich S (n:ℝ)) (mix : Level S ((n:ℝ)^8) 6) :
    Level S ((n:ℝ)^(9135/100:ℝ)) (start n) := by
  have p := hn.pos
  by_cases far : Far S
  · have y := Initial.first_block hn amp v far mix
    have w := Initial.width_top hn
    rw [← min_eq_left w] at y
    have h : (n:ℝ)^8 ≤ (n:ℝ)^(91/10:ℝ) := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
    apply (Initial.run hn amp h v far le_rfl (by omega) y).radius
    rw [show (9135/100:ℝ)=8225/100+91/10 by norm_num, rpow_add p]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.le_log_iff_exp_le (by positivity), log_rpow p]
    exact Initial.start_bill hn
  unfold Far at far
  push Not at far
  obtain ⟨g,hg,ne,h⟩ := far
  have a : 2*(n:ℝ) ≤ (n:ℝ)^8 := by
    have u := pow_le_pow_right₀ hn.one.le (by decide : (2:ℕ) ≤ 8)
    nlinarith only [u,mul_le_mul_of_nonneg_right hn.huge p.le,p]
  have done := Boot.small hn.toLarge (one_le_pow₀ hn.one.le) (mix.restrict (by decide))
    (ball_mono a hg) ne h
  apply done.radius
  rw [← pow_add, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem seed_fast : ∀ᶠ n : ℕ in atTop, Seed n (9135/100) := by
  filter_upwards [eventually_tall,Initial.eventually_ample,rich_eventually] with n hn amp growth
  intro S gen
  rcases le_or_gt (diam S) (n:ℝ) with d|d
  · exact .inl (d.trans ((rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
  exact .inr (begin_at_six hn amp (growth gen d) (six_law hn gen))

end Later

theorem diameter_221 : Bound 221 :=
  assemble (K:=50) (q:=675/10) (p:=9135/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    Later.seed_fast powers_50 Fast.exits_fast

theorem diameter_250 : Bound 250 :=
  assemble (K:=50) (q:=675/10) (p:=9135/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    Later.seed_fast powers_50 Fast.exits_fast

theorem alternating_diameter :
    ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).diam ≤ C₀ * n^250 ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ C₀ * n^250 ∧ w.prod = g :=
  diameter_250

theorem alternating_diameter_sharp :
    ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).diam ≤ C₀ * n^221 ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ C₀ * n^221 ∧ w.prod = g :=
  diameter_221

end Diameter250
