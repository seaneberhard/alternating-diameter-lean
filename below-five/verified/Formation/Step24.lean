import Formation.Step23
import Improved.Fare

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Improved/Account.lean -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Sharp
namespace Diameter250
variable {n K : ℕ} {S : Finset (A n)} {q R : ℝ}

lemma price_eq {x : ℝ} (z : 0 < x) (q R : ℝ) :
    x^q*x^(1/1000:ℝ)*x^(1002/1000:ℝ)*(x^(2001/1000:ℝ)*R) =
      x^((2001:ℝ)/1000+1002/1000+1/1000+q)*R := by
    rw [← mul_assoc _ _ R, ← Real.rpow_add z,← Real.rpow_add z,
        ← Real.rpow_add z]
    rw [show (q+1/1000+1002/1000+(2001/1000)) = 2001/1000+1002/1000+1/1000+q by ring]

lemma price_bound {x y z : ℝ} (hx : 0 < x) {q R : ℝ} (hR : 0 ≤ R)
    (c : y ≤ x^(1/1000:ℝ)) (h : z ≤ x^q*y*x^(1002/1000:ℝ)*(x^(2001/1000:ℝ)*R)) :
    z ≤ x^((2001:ℝ)/1000+1002/1000+1/1000+q)*R :=
  h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c (rpow_pos_of_pos hx q).le)
    (rpow_pos_of_pos hx (1002/1000)).le)
    (by positivity : 0 ≤ (x^(2001/1000:ℝ)*R))).trans_eq (price_eq hx q R))

lemma step_cost (hn : Room n) : (18:ℝ)^6 ≤ (n:ℝ)^(1/1000:ℝ) := by
  have lower : (10:ℝ)^60 ≤ (n:ℝ)^(1/1000:ℝ) :=
    hn.long.trans ((le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0)).trans
      (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
  exact le_trans (by norm_num) lower

/-- The power family costs 2.001. The moving sum charges 1.002 for
volume and level growth together. The last factor of 18^6 costs 0.001. -/
theorem after_level (hn : Room n) (hh : cutoff ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R)
    (level : Level S R (start n)) (hK : 2 ≤ K) (_hScale : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (powers : Powers n K) (exit : Exits n q) :
    diam S ≤ (n:ℝ)^((2001:ℝ)/1000+1002/1000+1/1000+q)*R := by
  exact price_bound (q:=q) hn.pos (zero_le_one.trans hr) (step_cost hn)
    (Moving.cost hn hh hK gen hr level powers exit)

/-- A common numerical interface for the three independent improvements. -/
theorem assemble {p : ℝ} {c : ℕ}
    (hK : 2 ≤ K) (hp : 0 ≤ p) (hu : 18 ≤ c)
    (price : (2001:ℝ)/1000+1002/1000+1/1000+q+p ≤ c)
    (startLaw : ∀ᶠ n : ℕ in atTop, Seed n p)
    (powers : ∀ᶠ n : ℕ in atTop, Powers n K)
    (exit : ∀ᶠ n : ℕ in atTop, Exits n q) : Bound c := by
  apply uniform_bound
  filter_upwards [eventually_room,eventually_log cutoff,eventually_log (8*((K:ℝ)+10)),
    startLaw,powers,exit] with n hn hh sc init pow close
  intro S gen
  rcases init gen with done | level
  · rw [Real.rpow_natCast]
    exact done.trans (pow_le_pow_right₀ hn.one.le hu)
  have d := after_level hn hh gen (one_le_rpow hn.one.le hp) level hK sc pow close
  rw [← Real.rpow_add hn.pos] at d
  exact d.trans (rpow_le_rpow_of_exponent_le hn.one.le price)

end Diameter250
end
end

section
/- Improved/Close.lean -/
/-!
# From the whole-group estimate to the accelerated diameter bound

At any even endpoint the lower bound we need is only 1/n!. The support
assumption is used twice, to check parity and to bound a single step.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Vtlean.NonVN Vtlean.FiniteSimple Babai.Alt
namespace Diameter250.Walk
variable {n m : ℕ} {S : Finset (A n)} {r ε b c : ℝ} {μ : Law (Perm (Fin n))}

lemma parity (h : μ.ex sgn = 1) (m : ℕ) :
    (symmetrize μ ^ m).ex sgn = 1 := by
  have a : (symmetrize μ).ex sgn = 1 := by
    rw [symmetrize,ex_mul,Law.ex_map]
    simp only [sgn_mul,sgn_inv,Law.ex_const_mul,h,mul_one]
  induction m with
  | zero =>
    rw [pow_zero]
    exact sgn_of_even (alternatingGroup (Fin n)).one_mem
  | succ m ih =>
    rw [pow_succ,ex_mul]
    simp only [sgn_mul,Law.ex_const_mul,a,mul_one,ih]

lemma even_hit (u : UniformUpToSign ε μ) (small : ε < 1) (one : μ.ex sgn = 1)
    (a : A n) :
    exp (-log (n.factorial:ℝ)) ≤ μ.pr (fun g => g • (1 : Perm (Fin n)) = a.val) := by
  have pos : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := (abs_le.mp (u a.val)).1
  rw [one,sgn_of_even a.property] at h
  simp only [smul_eq_mul,mul_one,exp_neg,exp_log pos]
  change (n.factorial:ℝ)⁻¹ ≤ μ.mass a.val
  rw [inv_le_iff_one_le_mul₀ pos]
  linarith only [small,h]

lemma entropy (hn : Room n) : log (n.factorial:ℝ) ≤ (n:ℝ)^(10001/10000:ℝ) := by
  have pos : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have t := log_le_log pos (Nat.cast_le.mpr (Nat.factorial_le_pow n))
  rw [Nat.cast_pow,log_pow] at t
  have p : log (n:ℝ) ≤ (n:ℝ)^(1/10000:ℝ) :=
    ((le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
      (by decide : (10:ℕ) ≠ 0)).trans hn.spare).trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  apply (t.trans (mul_le_mul_of_nonneg_left p hn.pos.le)).trans
  rw [mul_comm,←rpow_add_one hn.pos.ne',show (1:ℝ)/10000+1=10001/10000 by norm_num]

theorem cover (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ r)
    (support : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (u : UniformUpToSign ε (symmetrize μ ^ m)) (small : ε < 1)
    (hm : (m:ℝ) ≤ (n:ℝ)^b) (hb : 10001/10000 ≤ b)
    (p : (10001/10000+b)/2+1/10000 ≤ c) :
    diam S ≤ (n:ℝ)^c*r := by
  have : IsSimpleGroup (A n) := simple (by have := hn.size;omega)
  have one : μ.ex sgn = 1 := by
    rw [←μ.ex_const 1]
    apply μ.ex_congr_support
    intro g hg
    obtain ⟨v,_,rfl⟩ := support g hg
    exact sgn_of_even v.property
  apply (diam_le_iff gen (by positivity)).mpr
  intro a
  have hit := even_hit u small (parity one m) a
  obtain ⟨v,hv,e⟩ := reach_quick hn hr support hit hm (entropy hn) hb p
  rw [smul_eq_mul,mul_one] at e
  exact (Subtype.ext e : v = a) ▸ hv

end Diameter250.Walk
end
end

section
/- Improved/FastEnd.lean -/
/-!
# Completing the faster terminal argument

The number of independent copies of a single measure is enough.  This
avoids an additional rounding cost and works for arbitrary real weights.
-/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Fast
variable {n t : ℕ} {a p : ℝ}

/-- Bound the number of steps before using the weighted square estimate. -/
theorem end_cost_quick {b : ℝ} (ha : 1/10^11 ≤ a)
    (hb : 20073/10000 * log (1/a) + 1/10000 ≤ b)
    (lo : 10001/10000 ≤ b) (hp : (10001/10000+b)/2+1/10000 ≤ p) :
    ∀ᶠ n : ℕ in atTop, EndCost n a p := by
  obtain ⟨m,_,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb (65537*(m:ℝ)) (by norm_num : (0:ℝ)<1/10000),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro t S r gen hr past hl level
  have ready : Ready n t := by
    unfold Ready
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := climb hn past ready 1
  obtain ⟨-,μ,mixes⟩ := level
  have ht := past.two_le
  have hs := hn.size
  have m0 := liftLaw_mixes past.le (precision_lt (by omega) (by omega)).le mixes
  let η := symmetrize (liftLaw μ)^q
  have m1 : Mixes η (n/3) := all _ (positiveDefinite_symmetrize _) (by rw [pow_one];exact Walk.mix_symm m0)
  have u := whole n (by have := hn.size;omega) (List.replicate m η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  unfold η at u
  rw [←pow_mul] at u
  apply Walk.cover hn gen hr (fun _ hg => liftLaw_support μ hg) u
    ((div_lt_one hn.pos).mpr big) _ lo hp
  have num := factor_count past (lt_of_lt_of_le (by norm_num) ha) hl hq
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg m)).trans
  rw [mul_comm 65537, mul_assoc]
  apply (mul_le_mul_of_nonneg_left small (by positivity)).trans
  rw [←rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le hb

theorem end_cost {b : ℝ} (ha : 1/10^11 ≤ a)
    (hb : 2012/1000 * log (1/a) + 1/100 ≤ b)
    (lo : 101/100 ≤ b) (hp : (101/100+b)/2+1/100 ≤ p) :
    ∀ᶠ n : ℕ in atTop, EndCost n a p := by
  exact end_cost_quick (b:=b) ha (by linarith only [hb,lo])
    (by linarith only [lo]) (by linarith only [hp])

theorem quick_cost : ∀ᶠ n : ℕ in atTop, EndCost n aFix 8 :=
  end_cost (p:=8) (by norm_num [aFix] : 1/10^11 ≤ aFix)
    (by linarith only [log_aFix] : 2012/1000*log (1/aFix)+1/100 ≤ 145/10)
    (by norm_num) (by norm_num)

theorem exits_fast : ∀ᶠ n : ℕ in atTop, Exits n (12663/1000) := by
  have h := end_cost (p:=12653/1000) (by norm_num [aVol] : 1/10^11 ≤ aVol)
    (by linarith only [log_aVol] : 2012/1000*log (1/aVol)+1/100 ≤ 24274/1000)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_room,h,quick_cost] with n hn x y
  exact exits hn x y y (by norm_num) (by norm_num) (by norm_num)

end Diameter250.Fast
end
end

section
/- Improved/FromGrowth.lean -/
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
end
end

section
/- Thirteen/Quadratic.lean -/
/-! The quadratic small-support estimate from Section 2. -/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.XIII
variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w : A n} {x y z : Fin n}

private lemma quadratic_margin {N m P : ℝ} (hn : 10000 ≤ N) (hm : 0 < m) (hp : 0 < P) :
    m * (m * ((1+1/100) * ((N-2)*P)⁻¹)) <
      (103/100*m^2/N) * ((1-1/100) * P⁻¹) := by
  have hN : 0 < N := by linarith
  have h' : 0 < N-2 := by linarith
  have hc : (1+1/100) * ((N-2)*P)⁻¹ < (103/100/N) * ((1-1/100) * P⁻¹) := by
    field_simp
    linarith only [hn]
  calc
    _ < m * (m * ((103/100/N) * ((1-1/100) * P⁻¹))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hc hm) hm
    _ = _ := by ring

private lemma quadratic_match {F : Finset (Fin n)} (hn : 10000 ≤ n) (hl : Level S r 3)
    (hx : x ∈ F) (hz : z ∉ F) (hxy : x ≠ y) :
    ∃ u ∈ ball S r, u.val x = x ∧ u.val y = z ∧
      extra ((F.erase x).erase y) (F.erase x) x y z u < (103/100:ℝ)*(F.card:ℝ)^2/n := by
  let U := F.erase x
  let T := U.erase y
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hT : ∀ t ∈ T, x ≠ t ∧ y ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨(Finset.mem_erase.mp h.2).1.symm,h.1.symm⟩
  have hU : ∀ t ∈ U, x ≠ t ∧ z ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨h.1.symm,fun e => hz (e.symm ▸ h.2)⟩
  obtain ⟨hk,μ,hμ⟩ := hl
  have h3 := hμ.weaken (precision_small (by omega) (by decide))
  have h2 := marginal h3 hk (by decide : 2 ≤ 3)
  have hp := pair_lower h2 hxy hxz
  have hu := extra_bound h3 hxy hxz hT hU
  have htu : (U.card:ℝ) ≤ F.card := Nat.cast_le.mpr
    (Finset.card_le_card (Finset.erase_subset _ _))
  have htt : (T.card:ℝ) ≤ F.card :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) htu
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)
  have hc : (0:ℝ) < n.descFactorial 2 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have he : (n.descFactorial 3:ℝ) = ((n:ℝ)-2)*n.descFactorial 2 := by
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  have hlt : μ.mean (extra T U x y z) < ((103/100:ℝ)*(F.card:ℝ)^2/n)*μ.mean (event₂ x y x z) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp (by positivity))
    apply lt_of_le_of_lt hu
    rw [he]
    have hpos : 0 < (n:ℝ)-2 := by linarith
    exact lt_of_le_of_lt (mul_le_mul htt (mul_le_mul_of_nonneg_right htu (by positivity))
      (by positivity) (by positivity)) (quadratic_margin hn' hm' hc)
  by_contra! bad
  apply hlt.not_ge
  rw [←smul_eq_mul,←map_smul]
  apply μ.mono
  intro g hg
  rw [Pi.smul_apply,smul_eq_mul,event₂]
  split
  · rename_i h
    rw [mul_one]
    exact bad g hg h.1 h.2
  · rw [mul_zero]
    exact extra_nonneg _ _ _

theorem quadratic_word (hn : 10000 ≤ n) (law : Level S s 3) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 4*(moved w).card ≤ n) :
    ∃ v ∈ ball S (4*(r+s)), v ≠ 1 ∧
      ((moved v).card:ℝ) < 3 + (309/100:ℝ)*((moved w).card:ℝ)^2/n := by
  obtain ⟨x,hx⟩ := exists_moved ne
  obtain ⟨z,hz⟩ : ∃ z, z ∉ moved w := by
    by_contra! h
    have hu := Finset.card_le_card (show Finset.univ ⊆ moved w from fun z _ => h z)
    rw [Finset.card_univ,Fintype.card_fin] at hu
    omega
  obtain ⟨u,hu,hx',hy',he⟩ := quadratic_match hn law hx hz (mem_support.mp hx).symm
  let a := u*w*u⁻¹
  have ha := conjugate_length hr hs hw hu
  have hsw := switch_length hr (by positivity : 0 ≤ r+2*s) hw ha
  rw [show 2*r+2*(r+2*s) = 4*(r+s) by ring] at hsw
  refine ⟨switch w a,hsw,switch_nontrivial (noncommuting_conjugate hx hz hx' hy'),?_⟩
  have hI : ((moved w ∩ moved a).card:ℝ) < 1 + (103/100:ℝ)*((moved w).card:ℝ)^2/n := by
    dsimp only [a]
    rw [moved_conj]
    have hcount := overlap_count hz hx' hy'
    linarith only [hcount,he]
  calc
    _ ≤ 3*((moved w ∩ moved a).card:ℝ) := by exact_mod_cast switch_support w a
    _ < 3*(1 + (103/100:ℝ)*((moved w).card:ℝ)^2/n) :=
      mul_lt_mul_of_pos_left hI (by norm_num)
    _ = _ := by ring

end Diameter250.XIII
end
end

section
/- Thirteen/SquareCycle.lean -/
/-! A three-cycle in length proportional to the square of the logarithm. -/

noncomputable section
open Real Vtlean.NonVN Babai.Alt
namespace Diameter250.XIII
variable {n : ℕ} {S : Finset (A n)} {r s B : ℝ} {w : A n}

/-- A quadratic step doubles the exponent in the support bound. -/
private lemma double_exponent {N m d : ℝ} {i : ℕ} (hn : 0 < N) (hm : 0 ≤ m)
    (small : 16*m ≤ N) (budget : 8*m*2^i ≤ N) (large : N ≤ m^2)
    (step : d*N < 3*N + (309/100:ℝ)*m^2) :
    d < m ∧ 8*d*2^(i+i) ≤ N := by
  have q : d*N < 8*m^2 := by linarith only [hn,large,step]
  constructor
  · apply (mul_lt_mul_iff_left₀ hn).mp
    linarith only [q,mul_le_mul_of_nonneg_right small hm,sq_nonneg m]
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    8*d*2^(i+i)*N = 8*2^(i+i)*(d*N) := by ring
    _ ≤ 8*2^(i+i)*(8*m^2) := mul_le_mul_of_nonneg_left q.le (by positivity)
    _ = (8*m*2^i)^2 := by rw [pow_add]; ring
    _ ≤ N^2 := pow_le_pow_left₀ (by positivity) budget 2
    _ = N*N := sq N

private lemma square_aux (hn : 10000 ≤ n) (hl : Level S s 3) (hs : 0 ≤ s)
    (hB : 0 ≤ B) (i : ℕ) (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1)
    (hsmall : 16*(moved w).card ≤ n)
    (budget : 8*((moved w).card:ℝ)*2^i ≤ n)
    (length : r+2*s ≤ (i:ℝ)^2*B) :
    ∃ v ∈ ball S ((4*7^16*16:ℝ)*log (n:ℝ)^2*B), v.val.IsThreeCycle := by
  induction w using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf
      generalizing i r with
  | h w ih =>
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hm : 3 ≤ ((moved w).card:ℝ) := by exact_mod_cast nontrivial_support hne
    obtain ⟨u,hu,hne',hmove⟩ := quadratic_word hn hl hs hr hw hne (by omega)
    have step : ((moved u).card:ℝ)*n < 3*(n:ℝ) + (309/100:ℝ)*((moved w).card:ℝ)^2 := by
      have e : ((moved u).card:ℝ)-3 < (309/100:ℝ)*((moved w).card:ℝ)^2/n := by
        linarith only [hmove]
      linarith only [(lt_div_iff₀ hn').mp e]
    have cost : 4*(r+s)+2*s ≤ 4*((i:ℝ)^2*B) := by linarith only [length,hs]
    rcases lt_or_ge (((moved w).card:ℝ)^2) (n:ℝ) with last | large
    · have tiny : ((moved u).card:ℝ) < 7 := by
        apply (mul_lt_mul_iff_left₀ hn').mp
        linarith only [hn',step,last]
      have tiny' : (moved u).card < 7 := by exact_mod_cast tiny
      obtain ⟨v,hv,h3⟩ := cycle_of_small hn hl hs (by positivity) hu hne' (by omega)
      refine ⟨v,ball_mono ?_ hv,card_support_eq_three_iff.mp h3⟩
      have exp_bound : (2:ℝ)^i ≤ n :=
        (le_mul_of_one_le_left (by positivity) (show 1 ≤ 8*((moved w).card:ℝ) by
          linarith only [hm])).trans budget
      have log_bound := log_le_log (by positivity) exp_bound
      rw [log_pow] at log_bound
      have index : (i:ℝ) ≤ 4*log (n:ℝ) := by
        linarith only [log_bound,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
          (Nat.cast_nonneg (α:=ℝ) i),Nat.cast_nonneg (α:=ℝ) i]
      calc
        ((moved u).card:ℝ)^16*(4*(r+s)+2*s)
            ≤ 7^16*(4*((i:ℝ)^2*B)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) tiny.le 16) cost
                (by positivity) (by positivity)
        _ ≤ 7^16*(4*((4*log (n:ℝ))^2*B)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) index 2) hB)
            (by norm_num)) (by positivity)
        _ = _ := by ring
    have small : 16*((moved w).card:ℝ) ≤ n := by exact_mod_cast hsmall
    obtain ⟨drop,hnext⟩ := double_exponent hn' (by positivity) small budget large step
    have lt : (moved u).card < (moved w).card := by exact_mod_cast drop
    refine ih u lt (i:=i+i) (r:=4*(r+s)) (by positivity) hu hne' (by omega) hnext ?_
    rw [Nat.cast_add]
    exact cost.trans_eq (by ring)

theorem square_cycle (hn : 10000 ≤ n) (hl : Level S s 3) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 16*(moved w).card ≤ n) :
    ∃ v ∈ ball S ((4*7^16*16:ℝ)*log (n:ℝ)^2*(r+2*s)), v.val.IsThreeCycle := by
  refine square_aux hn hl hs (by positivity) 1 hr hw hne hsmall ?_ ?_
  · have small : 16*((moved w).card:ℝ) ≤ n := by exact_mod_cast hsmall
    linarith only [small]
  · simp

end Diameter250.XIII
end
end

section
/- Thirteen/Support.lean -/
/-!
# Small support and the law on triples

Seven applications of Improved.Quick suffice to enter the quadratic range.
The cycle argument from Reduction.Fixing uses the given law for conjugation.
-/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.XIII
variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w v : A n}

private lemma transport_cycle (law : Level S r 3) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : w ∈ ball S s) (hc : (moved w).card = 3)
    (hv : (moved v).card = 3) : v ∈ ball S (s+2*r) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := cycle_form hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he'⟩ := cycle_form hv
  obtain ⟨u,hu,e⟩ := law.transport (by decide) (triple a b c hab hac hbc)
    (triple x y z hxy hxz hyz)
  obtain ⟨ha,hb,hc'⟩ := triple_eq.mp e
  have h : v = u*w*u⁻¹ := by
    apply Subtype.ext
    change v.val = u.val*w.val*u.val⁻¹
    rw [he,he',←mul_assoc,mul_swap_eq_swap_mul u.val,ha,hb,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u.val,hb,hc']
    group
  rw [h]
  exact conjugate_length hs hr hw hu

theorem diameter_of_cycle_at_level (hn : 5 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (law : Level S r 3)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : w ∈ ball S s) (hc : (moved w).card = 3) :
    diam S ≤ n*(s+2*r) := by
  let := simple hn
  apply (Vtlean.FiniteSimple.diam_le_iff gen (by positivity)).mpr
  intro v
  have h := product_of_cycles (by positivity : 0 ≤ s+2*r)
    (fun _ h => transport_cycle law hr hs hw hc h) v
  exact ball_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_bound v))
    (by positivity)) h

private lemma initial_support (hn : 10000 ≤ n) (hr : 0 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 4*(moved w).card ≤ n) (j : ℕ) :
    ∃ u ∈ ball S (8^j*r), u ≠ 1 ∧ 4*(moved u).card ≤ n ∧
      ((moved u).card ≤ 100 ∨ 100^j*(moved u).card ≤ 81^j*(moved w).card) := by
  induction j with
  | zero => exact ⟨w,by simpa using hw,ne,few,.inr (by simp)⟩
  | succ j ih =>
    obtain ⟨u,hu,hu',small,count⟩ := ih
    have base : r ≤ 8^j*r := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
    have price : 4*(8^j*r+r) ≤ 8^(j+1)*r := by
      rw [pow_succ]
      linarith only [base]
    by_cases done : (moved u).card ≤ 100
    · exact ⟨u,ball_mono (by linarith only [base,hr,price]) hu,hu',small,.inl done⟩
    obtain ⟨v,hv,hv',hc⟩ := Local.tiny_word hn (by omega) small law (by positivity) hr hu
    refine ⟨v,ball_mono price hv,hv',by omega,.inr ?_⟩
    calc
      _ = 100^j*(100*(moved v).card) := by rw [pow_succ,mul_assoc]
      _ ≤ 100^j*(81*(moved u).card) := Nat.mul_le_mul_left _ hc.le
      _ = 81*(100^j*(moved u).card) := by ac_rfl
      _ ≤ 81*(81^j*(moved w).card) := Nat.mul_le_mul_left _ (count.resolve_left done)
      _ = _ := by rw [pow_succ]; ac_rfl

private lemma bounded_cycle (hn : 10000 ≤ n) (law : Level S r 3)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : w ∈ ball S s) (ne : w ≠ 1)
    (few : 16*(moved w).card ≤ n) (hL : 1 ≤ log (n:ℝ)^2) :
    ∃ v ∈ ball S (100^16 * log (n:ℝ)^2 * (s+2*r)), (moved v).card = 3 := by
  by_cases done : (moved w).card ≤ 100
  · obtain ⟨v,hv,hc⟩ := cycle_of_small hn law hr hs hw ne (by omega)
    refine ⟨v,ball_mono ?_ hv,hc⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have m : ((moved w).card:ℝ) ≤ 100 := by exact_mod_cast done
    exact (pow_le_pow_left₀ (by positivity) m 16).trans
      (le_mul_of_one_le_right (by positivity) hL)
  obtain ⟨v,hv,hc⟩ := square_cycle hn law hr hs hw ne few
  refine ⟨v,ball_mono ?_ hv,card_support_eq_three_iff.mpr hc⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (sq_nonneg (log (n:ℝ)))) (by positivity)

/-- The triple law and the initial nonidentity word have a common radius. -/
theorem sharp_support (hn : 10000 ≤ n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ r) (law : Level S r 3) (hw : w ∈ ball S r) (ne : w ≠ 1)
    (few : 4*(moved w).card ≤ n) :
    diam S ≤ 10^39 * (n:ℝ) * r * log (n:ℝ)^2 := by
  have three : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hL : 1 ≤ log (n:ℝ)^2 :=
    one_le_pow₀ (Babai.Alt.log_three.trans (Real.log_le_log (by norm_num) three))
  obtain ⟨u,hu,hu',_,count⟩ := initial_support hn hr law hw ne few 7
  have small : 16*(moved u).card ≤ n := by
    rcases count with a|a
    · omega
    norm_num at a
    omega
  obtain ⟨v,hv,hc⟩ := bounded_cycle hn law hr (by positivity) hu hu' small hL
  apply (diameter_of_cycle_at_level (by omega) gen law hr (by positivity) hv hc).trans
  rw [show (10:ℝ)^39*n*r*log (n:ℝ)^2 = n*(10^39*r*log (n:ℝ)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  linarith only [hr,le_mul_of_one_le_right hr hL]

end Diameter250.XIII
end
end

section
/- Thirteen/Small.lean -/
/-! Section 2. The sharp support estimate is absorbed in the budget
for the first exit. Otherwise every short nontrivial fixer moves
more than a quarter of the points. -/
noncomputable section
open Real Vtlean.NonVN Babai.Alt
namespace Diameter250.XIII
open Finset Babai Babai.Alt.Nest
variable {n k t u : ℕ} {S : Finset (A n)} {w : A n} {r R : ℝ}

theorem small_six (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (s : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^6*r := by
  have hr0 := zero_le_one.trans hr
  apply (sharp_support hgnt.size hS hr0 law hw ne s).trans
  have big : (10:ℝ)^39 ≤ n := by
    rw [← log_le_log_iff (by positivity) hgnt.pos,log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),hgnt.log]
  have l := Real.log_le_sub_one_of_pos hgnt.pos
  have hl : 0 ≤ log (n:ℝ) := Real.log_nonneg hgnt.one.le
  calc
    _ ≤ (n:ℝ)*n*r*(n:ℝ)^2 := by
      gcongr
      linarith only [l]
    _ = (n:ℝ)^4*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgnt.one.le (by decide)) hr0

lemma predictable_fixers_six (hgnt : Large n) (hr : 1 ≤ R) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (law : Level S R 3) (he : u*log (n:ℝ) < volume S R) (hD : ¬diam S ≤ (n:ℝ)^6*(2*R)) :
    ∃ h, Fixers S (2*R) u h := by
  have hn := hgnt.size
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small_six hgnt hS (by linarith) (law.radius (by linarith)) hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem cheap_six (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (l : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^6*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  have hr := zero_le_one.trans hR
  have hn := hgnt.size
  by_cases c : diam S ≤ (n:ℝ)^6*(2*R)
  · exact .inl c
  obtain ⟨h,e⟩ := predictable_fixers_six hgnt hR hS (l.restrict (by omega)) he c
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

end Diameter250.XIII
end
end

section
/- Thirteen/High.lean -/
/-!
# Finishing from logarithmic volume at least n^0.009

Use a larger fixing set than the target tuple. The ratio then suffices
even for a constant input width. The proof of the transport cost follows
Improved.Exit with the wider range of tuple lengths.
-/
noncomputable section
open Real GroupDiameter Vtlean.NonVN Babai.Alt
namespace Diameter250.XIII
variable {n k t u : ℕ} {r : ℝ} {S : Finset (A n)}

private lemma high_ceil (hn : Room n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : a + 1/10^12 ≤ b) :
    (⌈(n:ℝ)^a⌉₊ : ℝ) ≤ (n:ℝ)^b := by
  have l := hn.L
  have h : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le ha
  have h2 : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [l]).trans
      (le_self_pow₀ (by linarith only [l]) (by decide))
  apply le_trans _ (hn.power hb)
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h))
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith only [h])

private lemma high_ratio (hn : Room n) (low : 200000001 ≤ k)
    (tp : 0 < (t:ℝ)) (ht : (t:ℝ) ≤ (n:ℝ)^(891/100000:ℝ))
    (hu : (n:ℝ)^(895/100000:ℝ) ≤ (u:ℝ)) :
    ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have p := hn.pos
  have l := hn.plus
  have up : 0 < (u:ℝ) := lt_of_lt_of_le (by positivity) hu
  have x := log_le_log tp ht
  have y := log_le_log (by positivity) hu
  rw [log_rpow p] at x y
  have w : (200000000:ℝ) ≤ (↑(k-1) : ℝ) := by
    exact_mod_cast (show 200000000 ≤ k-1 by omega)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow,
      log_div tp.ne' up.ne', Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_right w l.le,l]

private lemma high_scale (hn : Room n) (low : 200000001 ≤ k) (up : k ≤ start n) :
    ∃ t u : ℕ, k < t ∧ 3*t ≤ n ∧ t ≤ u ∧ u < n ∧
      (u:ℝ)*log (n:ℝ) < (n:ℝ)^(9/1000:ℝ) ∧
      ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ ∧
      (89/10000:ℝ)*log (n:ℝ) ≤ log (t:ℝ) ∧
      (t:ℝ) ≤ (n:ℝ)^(9/1000:ℝ) ∧ PastThreshold n t := by
  let t : ℕ := ⌈(n:ℝ)^(89/10000:ℝ)⌉₊
  let u : ℕ := ⌈(n:ℝ)^(895/100000:ℝ)⌉₊
  have p := hn.pos
  have l := hn.plus
  have long := hn.L
  have hL : 1 ≤ log (n:ℝ) := by linarith only [long]
  have tl : (n:ℝ)^(89/10000:ℝ) ≤ t := Nat.le_ceil _
  have ul : (n:ℝ)^(895/100000:ℝ) ≤ u := Nat.le_ceil _
  have th : (t:ℝ) ≤ (n:ℝ)^(891/100000:ℝ) :=
    high_ceil hn (a:=89/10000) (by norm_num) (by norm_num)
  have uh : (u:ℝ) ≤ (n:ℝ)^(896/100000:ℝ) :=
    high_ceil hn (a:=895/100000) (by norm_num) (by norm_num)
  have pol : log (n:ℝ)^10 ≤ (t:ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 89/10000)).trans tl)
  have more : start n < t := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact hn.start_le.trans_lt ((pow_lt_pow_right₀ (by linarith only [long])
      (by decide : (5:ℕ) < 10)).trans_le pol)
  have hlow : (89/10000:ℝ)*log (n:ℝ) ≤ log (t:ℝ) := by
    rw [← log_rpow p]
    exact log_le_log (rpow_pos_of_pos p _) tl
  have tt : 1 ≤ log (t:ℝ) := by linarith only [hlow,hn.long]
  have bound : (t:ℝ) ≤ (n:ℝ)^(9/1000:ℝ) :=
    th.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have third : 3*t ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have b := hn.power (by norm_num : (9:ℝ)/1000 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    have h3 : 3 ≤ log (n:ℝ)^10 :=
      (show 3 ≤ log (n:ℝ) by linarith only [long]).trans (le_self_pow₀ hL (by decide))
    exact (mul_le_mul h3 bound (by positivity) (by positivity)).trans b
  have tu : t ≤ u := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (89:ℝ)/10000 ≤ 895/100000))
  have un : u < n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    have h := rpow_lt_rpow_of_exponent_lt hn.one (by norm_num : (896:ℝ)/100000 < 1)
    rw [rpow_one] at h
    exact uh.trans_lt h
  have slack : (u:ℝ)*log (n:ℝ) < (n:ℝ)^(9/1000:ℝ) := by
    rw [mul_comm]
    apply lt_of_le_of_lt _ (rpow_lt_rpow_of_exponent_lt hn.one
      (by norm_num : (897:ℝ)/100000 < 9/1000))
    exact (mul_le_mul (le_self_pow₀ hL (by decide : (10:ℕ) ≠ 0)) uh
      (by positivity) (by positivity)).trans (hn.power (by norm_num))
  have tp : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) tl
  refine ⟨t,u,up.trans_lt more,third,tu,un,slack,high_ratio hn low tp th ul,hlow,bound,?_⟩
  have wide : (10:ℝ)^6 ≤ log (n:ℝ)^8 := by
    apply le_trans _ (le_self_pow₀ hL (by decide : (8:ℕ) ≠ 0))
    linarith only [hn.long]
  refine ⟨by omega, by omega, ?_⟩
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg t) tt)
  linarith only [pol,mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n:ℝ)))]

private lemma high_transport_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(9/1000:ℝ)) :
    Babai.mixRadius (A n) (12*(t:ℝ)^2*(2*r+2*r)) (repetitions n t) ≤
      (n:ℝ)^(1028/1000:ℝ) * r := by
  have l := hn.plus
  have s := hn.L
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [s]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  have ord : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*n*log (n:ℝ) := by
    linarith only [order_log n,one_le_mul_of_one_le_of_one_le hn.one.le m]
  have small : 4416 * log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^8 := s.trans (le_self_pow₀ m (by decide))
    linarith only [sq_nonneg (log (n:ℝ)),mul_le_mul_of_nonneg_right b (sq_nonneg (log (n:ℝ)))]
  have b : (n:ℝ) * ((n:ℝ)^(9/1000:ℝ))^3 = (n:ℝ)^(1027/1000:ℝ) := by
    rw [← rpow_mul_natCast (by positivity)]
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add y]
    norm_num
  unfold Babai.mixRadius
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)^2) * ((n:ℝ)* (t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * ((n:ℝ)* ((n:ℝ)^(9/1000:ℝ))^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

theorem high_exit (hn : Room n) (cost : EndCost n (89/10000) (528/100))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r) (lev : Level S r k)
    (low : 200000001 ≤ k) (up : k ≤ start n)
    (high : (n:ℝ)^(9/1000:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^(631/100:ℝ) * r := by
  obtain ⟨t,u,more,third,tu,un,slack,ratio,lower,top,past⟩ := high_scale hn low up
  have pos := zero_lt_one.trans_le hr
  have p := hn.pos
  rcases cheap_six hn.toLarge gen hr lev (by omega) more third tu un
      (slack.trans_le high) ratio with done | reach
  · have two : 2 ≤ (n:ℝ)^(31/100:ℝ) := by
      rw [rpow_def_of_pos p]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    apply done.trans
    rw [show (631/100:ℝ) = (↑(6:ℕ):ℝ)+31/100 by norm_num,
        rpow_add p,rpow_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two pos.le) (by positivity)
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have law := (law_of_transport (by omega) (by positivity) reach).radius
    (high_transport_price hn (by omega) pos.le top)
  apply (cost gen (by positivity) past lower law).trans
  rw [← mul_assoc,← Real.rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

end Diameter250.XIII
end
end

section
/- Thirteen/EndCost.lean -/
open Real Filter

namespace Diameter250.XIII

theorem end_big : ∀ᶠ n : ℕ in atTop, EndCost n (89/10000) (528/100) := by
  have h : log (1 / (89/10000 : ℝ)) ≤ 473/100 := by
    rw [show 1 / (89/10000 : ℝ) = (100/89 : ℝ) * 10^2 by norm_num]
    exact (log_decimal 2 (by norm_num : (0 : ℝ) < 100/89)).trans (by norm_num)
  exact Fast.end_cost (a := 89/10000) (b := 953/100) (p := 528/100)
    (by norm_num) (by linarith only [h]) (by norm_num) (by norm_num)

theorem end_mid : ∀ᶠ n : ℕ in atTop, EndCost n (999/1000000) (748/100) := by
  have h : log (1 / (999/1000000 : ℝ)) ≤ 6911/1000 := by
    rw [show 1 / (999/1000000 : ℝ) = (1000/999 : ℝ) * 10^3 by norm_num]
    exact (log_decimal 3 (by norm_num : (0 : ℝ) < 1000/999)).trans (by norm_num)
  exact Fast.end_cost (a := 999/1000000) (b := 1393/100) (p := 748/100)
    (by norm_num) (by linarith only [h]) (by norm_num) (by norm_num)

end Diameter250.XIII
end

section
/- Thirteen/Account.lean -/
/-!
# The exponent-thirteen calculation

The four assumptions below are the two ways to finish, the initial law or
early exit, and the promotion of a law when volume grows slowly. The running
radius is paid for by the product of two integer powers.
-/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN
namespace Diameter250.XIII

/-- Definitionally equal to Babai.Alt.Tight in Quantitative.Surface. -/
def Separated804 {n : ℕ} (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card : ℝ) < (n:ℝ)^(804/1000:ℝ)

def Opening (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    diam S ≤ (n:ℝ)^(127/10:ℝ) ∨ Level S ((n:ℝ)^(233/100:ℝ)) (start n)

def MidExit (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → (n:ℝ)^(1/1000:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(750/100:ℝ)*r

def FixedExit (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) → ¬Separated804 S r →
      diam S ≤ (n:ℝ)^(752/100:ℝ)*r

def Promotion (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    Level S ((n:ℝ)^(233/100:ℝ)) (start n) →
    ∀ {r : ℝ} {k : ℕ}, (n:ℝ)^(2001/1000:ℝ)*(n:ℝ)^(233/100:ℝ) ≤ r →
      start n ≤ k → Level S r k → Separated804 S (100*r) →
      volume S r < (n:ℝ)^(1/1000:ℝ) →
      volume S (40*r) - volume S r ≤ (48/10000:ℝ)*volume S r →
      Level S (300000*r) ⌊(105/100:ℝ)*k⌋₊

variable {n : ℕ} {S : Finset (A n)}

private def firstRadius (n : ℕ) : ℝ :=
  (n:ℝ)^(2001/1000:ℝ)*(n:ℝ)^(233/100:ℝ)

private def exitFactor (n : ℕ) : ℝ :=
  (n:ℝ)^(752/100:ℝ)*100

private lemma first_le (hn : Room n) : (n:ℝ)^(233/100:ℝ) ≤ firstRadius n :=
  le_mul_of_one_le_left (rpow_pos_of_pos hn.pos _).le (one_le_rpow hn.one.le (by norm_num))

private lemma first_one (hn : Room n) : 1 ≤ firstRadius n :=
  (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 233/100)).trans (first_le hn)

set_option exponentiation.threshold 300 in
private lemma volume_price : (40:ℝ) ≤ (10048/10000:ℝ)^771 := by
  rw [show (771:ℕ) = 257*3 by decide, pow_mul]
  apply (show (40:ℝ) ≤ (342/100:ℝ)^3 by norm_num).trans
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma level_price : (300000:ℝ) ≤ (10499/10000:ℝ)^259 := by
  rw [show (259:ℕ) = 37*7 by decide, pow_mul]
  apply (show (300000:ℝ) ≤ (606/100:ℝ)^7 by norm_num).trans
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma log_rate {a b x y : ℝ} {m : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (price : a ≤ b^m) (rise : b*x ≤ y) :
    log a + (m:ℝ)*log x ≤ (m:ℝ)*log y := by
  have cost := Real.log_le_log ha price
  have gain := Real.log_le_log (mul_pos hb hx) rise
  rw [Real.log_pow] at cost
  rw [Real.log_mul hb.ne' hx.ne'] at gain
  linarith only [cost, mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)]

private lemma rounded {k : ℕ} (h : 10000 ≤ k) :
    (10499/10000:ℝ)*k ≤ (⌊(105/100:ℝ)*k⌋₊ : ℝ) := by
  have big : (10000:ℝ) ≤ k := by exact_mod_cast h
  linarith only [big, Nat.lt_floor_add_one ((105/100:ℝ)*k)]

/-- The potential is the logarithm of E(r)^771 k^259. Only the state before
the step needs to satisfy the upper bound on the potential. -/
private lemma change_state (hn : Room n) (mid : MidExit n) (fixer : FixedExit n)
    (jump : Promotion n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (initial : Level S ((n:ℝ)^(233/100:ℝ)) (start n))
    (x : ℝ × ℕ) (hx : state S (firstRadius n) x) (hard : exitFactor n*x.1 < diam S) :
    potential S 771 259 x ≤ (1030/1000:ℝ)*log (n:ℝ) ∧
    ∃ y, state S (firstRadius n) y ∧ y.1 ≤ 300000*x.1 ∧
      potential S 771 259 x + 1 ≤ potential S 771 259 y ∧
      y.1 ≤ exp (potential S 771 259 y - potential S 771 259 x)*x.1 := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,lev⟩ := hx
  change firstRadius n ≤ r at hr
  change start n ≤ k at hk
  change Level S r k at lev
  change exitFactor n*r < diam S at hard
  have high := (first_one hn).trans hr
  have r0 := zero_le_one.trans high
  have baseLaw := lev.restrict hk
  have small : volume S r < (n:ℝ)^(1/1000:ℝ) := by
    apply lt_of_not_ge
    intro h
    have e := mid gen high baseLaw h
    have price : (n:ℝ)^(750/100:ℝ) ≤ exitFactor n :=
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (750/100:ℝ) ≤ 752/100)).trans
        (le_mul_of_one_le_right (rpow_pos_of_pos hn.pos _).le (by norm_num))
    exact hard.not_ge (e.trans (mul_le_mul_of_nonneg_right price r0))
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 10000).trans_le
    (hn.start_low.trans hk))
  have ep := kp.trans_le lev.size
  constructor
  · have u := Real.log_le_log ep small.le
    have v := Real.log_le_log kp (lev.size.trans small.le)
    rw [Real.log_rpow hn.pos] at u v
    simp only [potential]
    linarith only [u,v]
  by_cases low : volume S (40*r) - volume S r ≤ (48/10000:ℝ)*volume S r
  · have dr : r ≤ 100*r := le_mul_of_one_le_left r0 (by norm_num)
    have sep : Separated804 S (100*r) := by
      by_contra bad
      have e := fixer gen (high.trans dr) (baseLaw.radius dr) bad
      exact hard.not_ge (e.trans_eq (by unfold exitFactor; ring))
    let t := ⌊(105/100:ℝ)*k⌋₊
    have level : Level S (300000*r) t := jump gen initial hr hk lev sep small low
    have rise : (10499/10000:ℝ)*k ≤ (t:ℝ) := rounded (hn.start_low.trans hk)
    have kt : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp
      ((le_mul_of_one_le_left kp.le (by norm_num : (1:ℝ) ≤ 10499/10000)).trans rise)
    have more : r ≤ 300000*r := le_mul_of_one_le_left r0 (by norm_num)
    have cost := log_rate (by norm_num) (by norm_num) kp level_price rise
    push_cast at cost
    have vol := Real.log_le_log ep (volume_le (S:=S) (T:=S) (ball_mono more))
    have gain : log 300000 ≤ potential S 771 259 (300000*r,t) - potential S 771 259 (r,k) := by
      simp only [potential]
      linarith only [cost,vol]
    refine ⟨(300000*r,t), ⟨hr.trans more,hk.trans kt,level⟩, le_rfl, ?_, ?_⟩
    · have one : 1 ≤ log 300000 :=
        log_three.trans (Real.log_le_log (by norm_num) (by norm_num))
      change potential S 771 259 (r,k) + 1 ≤ potential S 771 259 (300000*r,t)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 300000)).mp gain) r0
  · have more : r ≤ 40*r := le_mul_of_one_le_left r0 (by norm_num)
    have rise : (10048/10000:ℝ)*volume S r ≤ volume S (40*r) := by
      linarith only [lt_of_not_ge low]
    have cost := log_rate (by norm_num) (by norm_num) ep volume_price rise
    push_cast at cost
    have gain : log 40 ≤ potential S 771 259 (40*r,k) - potential S 771 259 (r,k) := by
      simp only [potential]
      linarith only [cost]
    refine ⟨(40*r,k), ⟨hr.trans more,hk,lev.radius more⟩,
      mul_le_mul_of_nonneg_right (by norm_num : (40:ℝ) ≤ 300000) r0, ?_, ?_⟩
    · have one : 1 ≤ log 40 :=
        log_three.trans (Real.log_le_log (by norm_num) (by norm_num))
      change potential S 771 259 (r,k) + 1 ≤ potential S 771 259 (40*r,k)
      linarith only [gain,one]
    exact mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 40)).mp gain) r0

private lemma total_price (hn : Room n) :
    exitFactor n * 300000 * exp ((1030/1000:ℝ)*log (n:ℝ)) * firstRadius n ≤
      (n:ℝ)^((13:ℕ):ℝ) := by
  have c : (30000000:ℝ) ≤ log (n:ℝ)^10 :=
    (show (30000000:ℝ) ≤ (10000:ℝ)^10 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hn.L 10)
  let a : ℝ := 752/100 + 1030/1000 + 2001/1000 + 233/100
  have h : a + 1/10^12 ≤ ((13:ℕ):ℝ) := by norm_num [a]
  apply le_trans _ (hn.power h)
  apply le_trans _ (mul_le_mul_of_nonneg_right c (rpow_pos_of_pos hn.pos a).le)
  rw [mul_comm (1030/1000:ℝ), ← Real.rpow_def_of_pos hn.pos]
  unfold firstRadius exitFactor a
  rw [Real.rpow_add hn.pos, Real.rpow_add hn.pos, Real.rpow_add hn.pos]
  exact le_of_eq (by ring)

/-- The four inputs imply the bound in all degrees, with one absolute constant
for all generating sets. -/
theorem bound_thirteen
    (opening : ∀ᶠ n : ℕ in atTop, Opening n)
    (middle : ∀ᶠ n : ℕ in atTop, MidExit n)
    (fixedExit : ∀ᶠ n : ℕ in atTop, FixedExit n)
    (promote : ∀ᶠ n : ℕ in atTop, Promotion n) : Bound 13 := by
  apply uniform_bound
  filter_upwards [eventually_room, opening, middle, fixedExit, promote] with
    n hn init mid fixer jump
  intro S gen
  rcases init gen with done | initial
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have law := initial.radius (first_le hn)
  have one : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr
    ((by decide : 1 ≤ 10000).trans hn.start_low)
  have startCost : 0 ≤ potential S 771 259 (firstRadius n,start n) :=
    add_nonneg (mul_nonneg (by norm_num) (log_nonneg (one.trans law.size)))
      (mul_nonneg (by norm_num) (log_nonneg one))
  have price : 0 ≤ exitFactor n := by unfold exitFactor; positivity
  apply le_trans _ (total_price hn)
  exact Radius.account (X:=ℝ × ℕ) (r:=Prod.fst) (P:=potential S 771 259)
    (good:=state S (firstRadius n)) (by norm_num : (1:ℝ) ≤ 300000) price
    (fun _ hx => zero_le_one.trans ((first_one hn).trans hx.1))
    (change_state hn mid fixer jump gen initial)
    (firstRadius n,start n) ⟨le_rfl,le_rfl,law⟩ startCost
    (mul_nonneg (by norm_num) hn.plus.le)

end Diameter250.XIII
end
end

section
/- Thirteen/Mid.lean -/
/-!
# The volume exit at exponent 0.001

Choose the tuple length and the size of the fixing set separately.
Their ratio suffices even for constant input width. At the larger radius
we either have enough volume for the global exit or can afford local mixing.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.XIII
variable {n k t : ℕ} {S : Finset (A n)} {r : ℝ}

private lemma mid_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^(9/1000:ℝ)+2)*(12*(t:ℝ)^2*(2*r+2*r))) ≤
      (n:ℝ)^(13/1000:ℝ)*r := by
  have l := hn.plus
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  let H := (n:ℝ)^(9/1000:ℝ)
  have hH : 1 ≤ H := one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 9/1000)
  have ord : 2*H+2 ≤ 4*H := by linarith only [hH]
  have small : 4416 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
    linarith only [l,mul_le_mul_of_nonneg_right b l.le]
  have b : H * ((n:ℝ)^(1/1000:ℝ))^3 = (n:ℝ)^(12/1000:ℝ) := by
    unfold H
    rw [← rpow_mul_natCast (by positivity), ← rpow_add y]
    norm_num
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  have hp : 0 < H := zero_lt_one.trans_le hH
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)) * (H*(t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * (H*((n:ℝ)^(1/1000:ℝ))^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

private lemma mid_local (hn : Room n) (ht : 1 ≤ t) (kn : t+2 ≤ n) (hr : 0 < r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ))
    (reach : Reaches (ball S (12*(t:ℝ)^2*(2*r+2*r))) (Tuples n t))
    (small : volume S ((n:ℝ)^(13/1000:ℝ)*r) < (n:ℝ)^(9/1000:ℝ)) :
    Level S ((n:ℝ)^(13/1000:ℝ)*r) t := by
  have price := mid_price hn ht hr.le top
  let H := (n:ℝ)^(9/1000:ℝ)
  let R := 12*(t:ℝ)^2*(2*r+2*r)
  have l := hn.plus
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have tp : 0 < (t:ℝ) := by positivity
  have rp : 0 < R := by unfold R; positivity
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have paid : (2*H+2)*R ≤ (n:ℝ)^(13/1000:ℝ)*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono paid)).trans small.le
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S R _ H _ tr
    hp.le rp low reach (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*R)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

private lemma mid_scale (hn : Room n) (low : 200000001 ≤ k) :
    ∃ t u : ℕ, Diameter250.Scale n t (999/1000000) (9991/10000000) ∧
      t ≤ u ∧ u < n ∧ (u:ℝ)*log (n:ℝ) < (n:ℝ)^(1/1000:ℝ) ∧
      ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  obtain ⟨t,ht⟩ := exists_scale (a:=999/1000000) (d:=9991/10000000)
    hn (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u,hu⟩ := exists_scale (a:=9995/10000000) (d:=9996/10000000)
    hn (by norm_num) (by norm_num) (by norm_num)
  have p := hn.pos
  have l := hn.plus
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by have := ht.more; omega)
  have up : 0 < (u:ℝ) := Nat.cast_pos.mpr (by have := hu.more; omega)
  have hL : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have top : (t:ℝ) ≤ (n:ℝ)^(9991/10000000:ℝ) := by
    have two : (t:ℝ) ≤ ↑(2*t) := Nat.cast_le.mpr (by omega)
    exact two.trans ((le_mul_of_one_le_right (Nat.cast_nonneg (2*t)) hL).trans ht.slack.le)
  have x := log_le_log tp top
  rw [log_rpow p] at x
  have y := hu.lower
  have tu : t ≤ u := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← log_le_log_iff tp up]
    linarith only [x,y,l]
  have un : u < n := by
    have third := hu.third
    have more := hu.more
    omega
  refine ⟨t,u,ht,tu,un,?_,?_⟩
  · have two : (u:ℝ) ≤ ↑(2*u) := Nat.cast_le.mpr (by omega)
    exact (mul_le_mul_of_nonneg_right two l.le).trans_lt
      (hu.slack.trans_le (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  have w : (200000000:ℝ) ≤ (↑(k-1) : ℝ) := by
    exact_mod_cast (show 200000000 ≤ k-1 by omega)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow,
      log_div tp.ne' up.ne', Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_right w l.le,l]

theorem mid_general (hn : Room n) (big : EndCost n (89/10000) (528/100))
    (mid : EndCost n (999/1000000) (748/100))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r) (lev : Level S r k)
    (low : 200000001 ≤ k) (up : k ≤ start n) (vol : (n:ℝ)^(1/1000:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^(750/100:ℝ)*r := by
  have pos := zero_lt_one.trans_le hr
  have expand : r ≤ (n:ℝ)^(13/1000:ℝ)*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num))
  by_cases high : (n:ℝ)^(9/1000:ℝ) ≤ volume S ((n:ℝ)^(13/1000:ℝ)*r)
  · apply (high_exit hn big gen (hr.trans expand) (lev.radius expand) low up high).trans
    rw [← mul_assoc, ← rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le
  obtain ⟨t,u,h,tu,un,slack,ratio⟩ := mid_scale hn low
  have ht := up.trans_lt h.more
  have third := h.third
  rcases cheap_six hn.toLarge gen hr lev (by omega) ht third tu un
    (slack.trans_le vol) ratio with fast | reach
  · have two : 2 ≤ (n:ℝ)^(150/100:ℝ) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    apply fast.trans
    rw [show (750/100:ℝ) = (↑(6:ℕ):ℝ)+150/100 by norm_num,
      rpow_add hn.pos, rpow_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two pos.le) (by positivity)
  have law := mid_local hn (by omega) (by omega) pos h.upper reach (lt_of_not_ge high)
  apply (mid gen (pos.le.trans expand) h.threshold h.lower law).trans
  rw [← mul_assoc, ← rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

theorem mid_exit : ∀ᶠ n : ℕ in atTop, MidExit n := by
  filter_upwards [eventually_room, end_big, end_mid] with n hn big mid
  intro S gen r hr lev vol
  have low : 200000001 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    exact (show 200000001 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      ((le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
        (by decide : (2:ℕ) ≠ 0)).trans (start_sq n))
  exact mid_general hn big mid gen hr lev low le_rfl vol

end Diameter250.XIII
end
end

section
/- Faster/Renew.lean -/
/-!
# Renewing the opening law

Adapted from Sean Eberhard's Improved.Renew, Improved.FinalJump,
Improved.Boot and Improved.FromGrowth at cbf53a6 via Thirteen.Renew.
Use the sixth power for small support. When local mixing fails, the
global law and the volume exit cost 1.01 + 7.50 at the input radius.
The output radius already includes 0.01 of this cost.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt

namespace Diameter250.Faster
variable {n k t : ℕ} {r R : ℝ} {S : Finset (A n)}

def Outcome (S : Finset (A n)) (r : ℝ) : Prop :=
  diam S ≤ (n:ℝ)^(850/100:ℝ)*r ∨ Level S r (start n)

lemma Outcome.radius (h : Outcome S r) (le : r ≤ R) : Outcome S R :=
  h.imp (fun a => a.trans (mul_le_mul_of_nonneg_left le (by positivity)))
    (fun a => a.radius le)

lemma pay_early (hn : Room n) (hr : 1 ≤ r) (h : 2*R ≤ n*r)
    (e : diam S ≤ (n:ℝ)^6*(2*R)) : Outcome S r := by
  have d : diam S ≤ (n:ℝ)^7*r := by
    rw [show (7:ℕ) = 6+1 by decide,pow_succ (n:ℝ) 6,mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [←rpow_natCast (n:ℝ) 7] at d
  exact .inl (d.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (zero_le_one.trans hr)))

section
open Cheap
open Later (cap_of_start factor_price)

/-- With transport on the initial tuples we use the global mixing
bound only on the branch that already finishes the entire proof. -/
lemma recover (hn : Room n) (mid : XIII.MidExit n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (reach : Reaches (ball S (12*(start n:ℝ)^2*(2*r+2*r))) (Tuples n (start n))) :
    Outcome S ((n:ℝ)^(1/100:ℝ)*r) := by
  have z := zero_lt_one.trans_le hr
  have p := hn.pos
  have top := hn.toLarge.start_low
  rcases Local.buffered hn (by omega) (hn.toLarge.room le_rfl) z
      (cap_of_start hn le_rfl) reach with ok|big
  · exact .inr ok
  left
  have step := le_mul_of_one_le_left z.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 101/100))
  have hd : (n:ℝ)^(1/100:ℝ)*r ≤ (n:ℝ)^(101/100:ℝ)*r :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le
  have law' := (law_of_transport (hn.toLarge.room le_rfl) (by positivity) reach).radius
    (transport_price hn (by omega) z.le (cap_of_start hn le_rfl))
  apply (mid gen (hr.trans step) law'
    (big.trans (volume_le (ball_mono hd)))).trans
  simp only [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le

lemma high (hn : Room n) (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r) (l : Level S r k) (v : k < start n)
    (highVol : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S (Cheap.factor n k*r)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) := by
  have top := hn.toLarge
  have a := one_le_mul_of_one_le_of_one_le (factor_one (k:=k) top) hr
  have r0 := zero_lt_one.trans_le hr
  have p := hn.pos
  have z : 2*(n:ℝ)^(8/100:ℝ) ≤ n := by
    rw [← log_le_log_iff (by positivity) p,log_mul (by norm_num) (by positivity),log_rpow p]
    linarith only [hn.long,log_two_lt_d9]
  have f : 2*(factor n k*r) ≤ n*r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (factor_price hn hk) (by norm_num)).trans z) r0.le
  rcases XIII.cheap_six top gen a (l.radius (le_mul_of_one_le_left r0.le
      (factor_one top))) (by omega) v top.spare (cut_start top) (cut_lt top hk)
      highVol (ratio top hk) with e|e
  · exact (pay_early hn hr f e).radius (le_mul_of_one_le_left r0.le
      (one_le_rpow hn.one.le (by norm_num)))
  apply (recover hn mid gen a e).radius
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (factor_price hn hk) r0.le) (by positivity : 0 ≤ (n:ℝ)^(1/100:ℝ))).trans
  rw [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) r0.le

lemma renew (hn : Room n) (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r)
    (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S r) (Tuples n t)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) ∨ Level S (log (n:ℝ)^15 * boost n k * r) t := by
  by_cases h : volume S (Cheap.factor n k*r) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · exact .inr (short hn.toLarge ht hr walk h)
  exact .inl (high hn mid gen hk hr l (kt.trans_le ht) (lt_of_not_ge h))

end

open Babai.Alt.Boot Babai.Alt.Slot
open Later (Rich Far stop root_big root_stop ramp_le permits permits_small permits_low
  stop_ramp reduction_ratio stop_first)

private lemma renew_stop_price (hn : Tall n) :
    log (n:ℝ)^15 * Cheap.boost n (stop n) ≤ (n:ℝ)^(1/10000:ℝ) := by
  have l := hn.plus
  have p := hn.pos
  have z : 0 < Cheap.boost n (stop n) := exp_pos _
  rw [←log_le_log_iff (by positivity) (by positivity), log_rpow p]
  linarith only [Initial.refresh hn (Initial.width_top hn), Initial.width_charge hn, l]

lemma finish (hn : Tall n) (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (v : Rich S r) (lev : Level S r (stop n)) :
    Outcome S ((n:ℝ)^(1892/10000:ℝ)*r) := by
  have l := root_big hn
  have u := root_stop hn
  have a := ramp_le hn
  have b := permits_small hn
  have c := hn.toLarge.spare
  have p := hn.pos
  have q := zero_lt_one.trans_le hr
  have big := stop_ramp hn
  have t0 : 0 < (Shuffle.ramp n:ℝ) := Nat.cast_pos.mpr (by omega)
  have small : 4*Shuffle.ramp n ≤ n := by
    have hi : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^4 :=
      (Nat.cast_le.mpr a).trans ((permits_low hn).trans
        (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide)))
    have y : 4*(Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ)=6+4 by decide,pow_add]
      exact mul_le_mul ((by linarith only [hn.L] : 4 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))) hi t0.le (by positivity)
    have e := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1))
    rw [rpow_one] at e
    exact_mod_cast y.trans e
  rcases XIII.cheap_six (u:=permits n) hn.toLarge gen hr lev (by omega) big
      (by omega) a (by omega) (v.permits hn) (reduction_ratio hn) with done|arrived
  · have p2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size;omega)
    exact (pay_early hn.toRoom hr (mul_le_mul_of_nonneg_right p2 q.le) done).radius
      (le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num)))
  have reach : Babai.Reaches (ball S ((n:ℝ)^(1/10000:ℝ)*r)) (Tuples n (Shuffle.ramp n)) := by
    apply arrived.mono
    apply ball_mono
    have e : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^2 :=
      (Nat.cast_le.mpr a).trans (permits_low hn)
    have price : 48*(Shuffle.ramp n:ℝ)^2 ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ) = 6 + 2*2 by decide,pow_add,pow_mul]
      exact mul_le_mul (le_trans (by linarith only [hn.L] : 48 ≤ log (n:ℝ))
        (le_self_pow₀ (by linarith only [hn.L]) (by decide)))
        (pow_le_pow_left₀ t0.le e _) (by positivity) (by positivity)
    have bound := price.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1/10000)))
    linarith only [mul_le_mul_of_nonneg_right bound q.le]
  have up := le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1/10000))
  rcases renew hn.toRoom mid gen (by omega) (hr.trans up) (lev.radius up)
      big (a.trans b) reach with done|law
  · apply done.radius
    rw [← mul_assoc,←rpow_add p]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le
  have u' := law.radius (mul_le_mul_of_nonneg_right (renew_stop_price hn) (q.le.trans up))
  let R := (n:ℝ)^(179/1000:ℝ)*((n:ℝ)^(1/10000:ℝ)*((n:ℝ)^(1/10000:ℝ)*r))
  have z : 0 < R := by unfold R; positivity
  have top := hn.start_low
  have reach' : Babai.Reaches (ball S (12*(start n:ℝ)^2*(2*R+2*R)))
      (Tuples n (start n)) := by
    apply (Shuffle.short_ramp hn (by positivity) u').mono
    apply ball_mono
    change R ≤ _
    nlinarith only [z, mul_le_mul_of_nonneg_right (one_le_pow₀
      (Nat.one_le_cast.mpr (by omega : 1 ≤ start n)) (n:=2)) z.le]
  have base : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num))
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num)) (hr.trans up))
  apply (recover hn.toRoom mid gen base reach').radius
  unfold R
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←rpow_add p,←rpow_add p,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le

section
open Initial (Ample width width_big bill step_size step)

private lemma renew_charge (hn : Tall n) (base : width n ≤ k) :
    exp (bill n (k+width n) - 508/10000*log (n:ℝ)) *
      (log (n:ℝ)^15 * Cheap.boost n k) * step n^width n ≤
      exp (bill n k - 508/10000*log (n:ℝ)) := by
  rw [exp_sub,exp_sub,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Initial.charge hn base) (exp_pos _).le

private lemma renew_last (hn : Tall n) (top : k ≤ stop n) :
    (n:ℝ)^(1/10:ℝ) * step n^width n ≤ exp (bill n k - 508/10000*log (n:ℝ)) := by
  have p := hn.pos
  have a := zero_lt_one.trans_le (step_size hn).1
  rw [←log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_rpow p,log_pow]
  linarith only [hn.plus,Initial.floor_bill top,Initial.width_charge hn,
    mul_le_mul_of_nonneg_left (step_size hn).2 (Nat.cast_nonneg (α:=ℝ) (width n))]

/-- Each renewal preserves the radius needed for the next block. -/
lemma run {k : ℕ} {r : ℝ} (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^(161/100:ℝ) ≤ r)
    (chargeR : Initial.Tri.cost S ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (base : width n ≤ k) (cap : k ≤ stop n+width n)
    (mix : Level S r (min k (stop n))) :
    Outcome S (exp (bill n k - 508/10000*log (n:ℝ))*r) := by
  have u := width_big hn
  have hr : 1 ≤ r := (one_le_rpow hn.one.le (by norm_num)).trans rad
  have p := zero_lt_one.trans_le hr
  rcases le_or_gt (stop n) k with top|low
  · rw [min_eq_right top] at mix
    have e : (n:ℝ) ≤ r := ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))).trans rad
    have rich : Rich S r := le_trans v (volume_le (ball_mono e))
    apply (finish hn mid gen hr rich mix).radius
    apply mul_le_mul_of_nonneg_right _ p.le
    rw [←log_le_iff_le_exp (by have := hn.pos;positivity),log_rpow hn.pos]
    have z : 0 ≤ (stop n:ℝ) - k + width n := by
      have y := Nat.cast_le (α:=ℝ) |>.mpr cap
      rw [Nat.cast_add] at y
      linarith only [y]
    unfold bill
    linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11/10^8)
      (zero_le_one.trans (height_one n))) z]
  rw [min_eq_left low.le] at mix
  let t := min (k+width n) (stop n)
  have a : k < t := lt_min (by omega) low
  have b : t ≤ stop n := min_le_right _ _
  have c : t ≤ start n := b.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have stepR := le_mul_of_one_le_left p.le (one_le_pow₀ (step_size hn).1 (n:=width n))
  have reach := Initial.on_block_quick hn amp chargeR v far (by omega) mix a.le (min_le_left _ _) b
  rcases renew hn.toRoom mid gen (u.trans base) (hr.trans stepR) (mix.radius stepR) a c reach
    with done|lev
  · rw [←mul_assoc] at done
    exact done.radius (mul_le_mul_of_nonneg_right (renew_last hn low.le) p.le)
  have bound : 1 ≤ log (n:ℝ)^15 * Cheap.boost n k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [hn.L])) (Cheap.boost_one hn.toLarge)
  have grow := stepR.trans (le_mul_of_one_le_left (le_trans p.le stepR) bound)
  have res := run (k:=k+width n) mid gen hn amp (rad.trans grow) (chargeR.trans grow)
    v far (by omega) (by omega) lev
  rw [←mul_assoc,←mul_assoc] at res
  exact res.radius (mul_le_mul_of_nonneg_right (renew_charge hn base) p.le)
termination_by stop n - k

end

open Later Initial in
private lemma width_price (hn : Tall n) :
    bill n (width n) - 508/10000*log (n:ℝ) ≤ 1907/10000*log (n:ℝ) := by
  have hp := zero_lt_one.trans_le (height_one n)
  have l := hn.plus
  have h : (stop n:ℝ)*height n ≤ (10000:ℝ)*log (n:ℝ)+2*height n := by
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
    rw [stop,Nat.cast_add,Nat.cast_one]
    have q := mul_le_mul_of_nonneg_right x.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at q
    linarith only [q]
  have y := hn.logs
  rw [←ht hn] at y
  unfold bill
  linarith only [h,y,l]

lemma from_width (mid : XIII.MidExit n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hn : Tall n)
    (amp : Initial.Ample n) (v : Rich S (n:ℝ)) (far : Far S)
    (rad : (n:ℝ)^(161/100:ℝ) ≤ r) (chargeR : Initial.Tri.cost S ≤ r)
    (y : Level S r (Initial.width n)) :
    Outcome S ((n:ℝ)^(1907/10000:ℝ)*r) := by
  have w := Initial.width_top hn
  rw [← min_eq_left w] at y
  apply (run mid gen hn amp rad chargeR v far le_rfl (by omega) y).radius
  apply mul_le_mul_of_nonneg_right _ (le_trans (by positivity) rad)
  rw [←Real.le_log_iff_exp_le (by have := hn.pos; positivity),log_rpow hn.pos]
  exact width_price hn

end Diameter250.Faster
end
end
