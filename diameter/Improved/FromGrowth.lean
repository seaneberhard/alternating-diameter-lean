import Improved.Boot
import Improved.Account
import Improved.Powers
import Improved.FastEnd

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
      diam S ≤ (n:ℝ)^(18:ℝ) * r := by
  have b : log (1 / (9999/10^11:ℝ)) ≤ 16122/1000 := by
    rw [show (1:ℝ)/(9999/10^11) = (10000/9999) * 10^7 by norm_num]
    exact (log_decimal 7 (by norm_num : (0:ℝ) < 10000/9999)).trans (by norm_num)
  have h := Fast.end_cost (p:=168/10) (by norm_num : 1/10^11 ≤ (9999/10^11:ℝ))
    (by linarith only [b] : 2012/1000 * log (1 / (9999/10^11:ℝ)) + 1/100 ≤ 325/10)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_room,h] with n hn cost
  intro S r gen hr lev high
  exact Local.afford_exit hn (by norm_num) (by norm_num) (by norm_num) cost
    (by norm_num) (by norm_num) gen hr lev high

namespace Later
/-- The only place where the separate growth project enters this argument. -/
def Supply : Prop :=
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ) < diam S → Rich S (n:ℝ)

/-- If the ball at radius n^6.29 is still small, the first laws
can be made by local averaging. -/
lemma start_local (hn : Tall n) {t : ℕ} (small : volume S ((n:ℝ)^(629/100:ℝ)) < (n:ℝ)^(1/1000:ℝ))
    (hr : 0 < r) (ht : 1 ≤ t) (up : t ≤ start n)
    (room : (n:ℝ)^(1/100:ℝ)*r ≤ (n:ℝ)^(629/100:ℝ))
    (arrive : Reaches (ball S r) (Tuples n t)) : Level S ((n:ℝ)^(1/100:ℝ)*r) t := by
  have reach : Reaches (ball S (12*(t:ℝ)^2*(2*r+2*r))) (Tuples n t) := by
    apply arrive.mono
    apply ball_mono
    nlinarith only [hr,mul_le_mul_of_nonneg_right (one_le_pow₀
      (Nat.one_le_cast.mpr ht) (n:=2)) hr.le]
  exact (Local.buffered hn.toRoom ht (hn.toLarge.room up) hr (cap_of_start hn.toRoom up)
    reach).resolve_right (fun bad => small.not_ge (bad.trans (volume_le (ball_mono room))))

lemma start_width (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hn : Tall n)
    (amp : Initial.Ample n) (v : Rich S (n:ℝ)) (far : Far S)
    (small : volume S ((n:ℝ)^(629/100:ℝ)) < (n:ℝ)^(1/1000:ℝ)) :
    Level S ((n:ℝ)^(207/100:ℝ)) (Initial.width n) := by
  have p := hn.pos
  have l := hn.plus
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have upper : (n:ℝ)^(207/100:ℝ) ≤ (n:ℝ)^(629/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have first : (n:ℝ)^(1/100:ℝ)*(n:ℝ)^2 = (n:ℝ)^(201/100:ℝ) := by
    rw [←rpow_natCast (n:ℝ) 2,←rpow_add p]
    norm_num
  have pair := start_local hn small (by positivity : 0 < (n:ℝ)^2)
    (by decide : 1 ≤ 2) (by omega) (by
      rw [first]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (fixed_transport gen 2)
  rw [first] at pair
  have second : (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(202/100:ℝ) = (n:ℝ)^(203/100:ℝ) := by
    rw [←rpow_add p]
    norm_num
  have third := start_local hn small (by positivity : 0 < (n:ℝ)^(202/100:ℝ))
    (by decide : 1 ≤ 3) (by omega) (by
      rw [second]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    (Initial.Tri.third hn pair (v.small hn.toRoom) far (by omega))
  rw [second] at third
  have extra : (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(204/100:ℝ) = (n:ℝ)^(205/100:ℝ) := by
    rw [←rpow_add p]
    norm_num
  have law := start_local hn small (by positivity : 0 < (n:ℝ)^(204/100:ℝ))
    (by decide : 1 ≤ 4) (by omega) (by
      rw [extra]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    (Initial.Tri.fourth hn third (v.small hn.toRoom) far (by omega))
  rw [extra] at law
  have rad : (n:ℝ)^(203/100:ℝ) ≤ (n:ℝ)^(205/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have reach := Initial.on_block hn amp rad v far (by decide) law
    (by omega : 4 ≤ Initial.width n) (by omega) w
  let R := Initial.step n^Initial.width n*(n:ℝ)^(205/100:ℝ)
  have u := zero_lt_one.trans_le (Initial.step_size hn).1
  have rp : 0 < R := by unfold R;positivity
  have price : (n:ℝ)^(1/100:ℝ)*R ≤ (n:ℝ)^(207/100:ℝ) := by
    unfold R
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_mul (by positivity) (by positivity),log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),l]
  exact (start_local hn small rp (by omega) t (price.trans upper) reach).radius price

lemma from_width (quick : EndCost n (9/10000) 8)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hn : Tall n)
    (amp : Initial.Ample n) (v : Rich S (n:ℝ)) (far : Far S)
    (rad : (n:ℝ)^(203/100:ℝ) ≤ r) (y : Level S r (Initial.width n)) :
    Outcome S ((n:ℝ)^(26/100:ℝ)*r) := by
  have w := Initial.width_top hn
  rw [← min_eq_left w] at y
  apply (Initial.run quick gen hn amp rad v far le_rfl (by omega) y).radius
  apply mul_le_mul_of_nonneg_right _ (le_trans (by positivity) rad)
  rw [←Real.le_log_iff_exp_le (by have := hn.pos; positivity),log_rpow hn.pos]
  exact Initial.start_bill hn

lemma begin_at_two (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hn : Tall n) (amp : Initial.Ample n) (v : Rich S (n:ℝ)) :
    diam S ≤ (n:ℝ)^18 ∨ Level S ((n:ℝ)^(233/100:ℝ)) (start n) := by
  have p := hn.pos
  have cheap : (n:ℝ)^11*(n:ℝ)^(629/100:ℝ) ≤ (n:ℝ)^18 := by
    rw [←rpow_natCast (n:ℝ) 11,←rpow_natCast (n:ℝ) 18,←rpow_add p]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  by_cases far : Far S
  · by_cases small : volume S ((n:ℝ)^(629/100:ℝ)) < (n:ℝ)^(1/1000:ℝ)
    · have law := start_width gen hn amp v far small
      have h : (n:ℝ)^(203/100:ℝ) ≤ (n:ℝ)^(207/100:ℝ) := by
        exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
      have y := from_width quick gen hn amp v far h law
      rw [←rpow_add p,show (26:ℝ)/100+207/100=233/100 by norm_num] at y
      exact y.imp (fun d => d.trans ((mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (233:ℝ)/100 ≤ 629/100))
        (by positivity : 0 ≤ (n:ℝ)^11)).trans cheap)) id
    left
    have h : (n:ℝ)^(203/100:ℝ) ≤ (n:ℝ)^(603/100:ℝ) := by
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
    have y := from_width quick gen hn amp v far h
      (Initial.first_block hn amp v far (first_four hn gen))
    have price : (n:ℝ)^(26/100:ℝ)*(n:ℝ)^(603/100:ℝ) ≤ (n:ℝ)^(629/100:ℝ) := by
      rw [←rpow_add p]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
    apply le_trans _ cheap
    rcases y.radius price with done|done
    · exact done
    exact (Local.broad hn.toRoom quick gen (one_le_rpow hn.one.le (by norm_num)) done (le_of_not_gt small)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn.one.le (by decide)) (by positivity))
  unfold Far at far
  push Not at far
  obtain ⟨g,hg,ne,h⟩ := far
  left
  have high : (n:ℝ)^(501/100:ℝ) ≤ (n:ℝ)^(629/100:ℝ) := by
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have a : 2*(n:ℝ) ≤ (n:ℝ)^(629/100:ℝ) := by
    have u : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size;omega)
    exact (mul_le_mul_of_nonneg_right u p.le).trans
      (by rw [←sq,←rpow_natCast];exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  apply (Local.small hn.toLarge gen (one_le_rpow hn.one.le (by norm_num))
    (((first_four hn gen).radius high).restrict (by decide)) (ball_mono a hg) ne h).trans
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn.one.le (by decide))
    (by positivity)) cheap

theorem seed_fast (rich_eventually : Supply) : ∀ᶠ n : ℕ in atTop, Seed n (233/100) := by
  filter_upwards [eventually_tall,Initial.eventually_ample,rich_eventually,Fast.quick_cost] with n hn amp growth quick
  intro S gen
  rcases le_or_gt (diam S) (n:ℝ) with d|d
  · left
    exact d.trans (le_self_pow₀ hn.one.le (by decide))
  exact begin_at_two quick gen hn amp (growth gen d)

end Later

theorem diameter_of_growth (supply : Later.Supply) : Bound 18 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast supply) powers_2 Fast.exits_fast

end Diameter250
