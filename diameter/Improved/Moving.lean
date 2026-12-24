import Improved.Window
import Mathlib.Data.Nat.Find

/-!
# Charging overlapping intervals of radii

Let K(r) be the largest tuple level available at radius r.
To raise K we may need to multiply the radius by 18^6. Volume,
on the other hand, is measured over a factor of 18. Use the potential

    88150 log E(r) + 14100 ∑ i < 6, log K(18^i r).

One shift of the sum leaves just log K(18^6 r) − log K(r).
Thus both contributions can be used in the *same* step. We adjust
the accuracy of the prediction list to the observed volume growth.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Sharp
open Classical
namespace Diameter250.Moving
open Split
variable {n k K : ℕ} {S : Finset (A n)} {r R q : ℝ}

def best (S : Finset (A n)) (r : ℝ) : ℕ :=
  Nat.findGreatest (Level S r) n

lemma Level_best (h : Level S r k) : Level S r (best S r) :=
  Nat.findGreatest_spec (by have := h.1;omega) h

lemma le_best (h : Level S r k) : k ≤ best S r :=
  Nat.le_findGreatest (by have := h.1;omega) h

def height (S : Finset (A n)) (r : ℝ) : ℝ := log (best S r : ℝ)

def strip (S : Finset (A n)) (r : ℝ) : ℝ :=
  ∑ i ∈ range 6, height S (18^i*r)

def potential (S : Finset (A n)) (r : ℝ) : ℝ :=
  88150*log (volume S r) + 14100*strip S r

lemma slide (S : Finset (A n)) (r : ℝ) :
    strip S (18*r) - strip S r = height S (18^6*r) - height S r := by
  have e : strip S (18*r) = ∑ i ∈ range 6, height S (18^(i+1)*r) := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ,mul_assoc]
  have a := sum_range_succ (fun i : ℕ => height S (18^i*r)) 6
  rw [sum_range_succ'] at a
  rw [e,strip]
  simp only [pow_zero,one_mul] at a
  linarith only [a]

lemma initial_size (hn : Room n) (l : Level S r (start n)) :
    10^8 ≤ (best S r:ℝ) := by
  have a : (10000:ℝ)^2 ≤ (best S r:ℝ) := (pow_le_pow_left₀ (by norm_num) hn.L 2).trans
    ((start_sq _).trans (Nat.cast_le.mpr (le_best l)))
  linarith only [a]

lemma at_shift (hn : Room n) (hr : 1 ≤ r) (l : Level S r (start n)) (i : ℕ) :
    1 ≤ (best S (18^i*r):ℝ) ∧ (best S (18^i*r):ℝ) ≤ volume S (18^i*r) := by
  have lev := l.radius (le_mul_of_one_le_left (zero_le_one.trans hr)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 18) (n:=i)))
  exact ⟨le_trans (by norm_num) (initial_size hn lev),(Level_best lev).size⟩

lemma initial (hn : Room n) (hr : 1 ≤ r) (l : Level S r (start n)) :
    0 ≤ potential S r := by
  have a := at_shift hn hr l 0
  rw [pow_zero,one_mul] at a
  have b : 0 ≤ strip S r := sum_nonneg fun i _ => log_nonneg (at_shift hn hr l i).1
  exact add_nonneg (mul_nonneg (by norm_num) (log_nonneg (a.1.trans a.2)))
    (mul_nonneg (by norm_num) b)

lemma ceiling (hn : Room n) (hr : 1 ≤ r) (l : Level S r (start n))
    (small : volume S (18^5*r) < (n:ℝ)^beta) :
    potential S r ≤ (1002/1000)*log n := by
  have cap (t : ℝ) (ht : 0 < t) (top : t ≤ volume S (18^5*r)) :
      log t ≤ beta * log n := by
    rw [←log_rpow hn.pos]
    exact log_le_log ht (top.trans small.le)
  have a := at_shift hn hr l 0
  rw [pow_zero,one_mul] at a
  have x := cap (volume S r) (zero_lt_one.trans_le (a.1.trans a.2))
    (volume_le (ball_mono (le_mul_of_one_le_left (zero_le_one.trans hr)
      (one_le_pow₀ (by norm_num)))))
  have y : strip S r ≤ ∑ _i ∈ range 6, beta * log n := by
    apply sum_le_sum
    intro i hi
    have b := at_shift hn hr l i
    exact cap _ (zero_lt_one.trans_le b.1) (b.2.trans (volume_le (ball_mono
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ
        (mem_range.mp hi))) (zero_le_one.trans hr)))))
  rw [sum_const,card_range,nsmul_eq_mul] at y
  push_cast at y
  unfold potential
  unfold beta reachExponent at x y
  linarith only [x,y,hn.plus]

/-- A linear lower bound convenient at these small relative increments. -/
lemma charge {a g x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hg : 0 ≤ g) (hu : g ≤ 1/1000)
    (h : (1+g)*x ≤ y) : 999/1000*a*g ≤ a*(log y-log x) := by
  have b := Real.log_le_log (by positivity) h
  rw [log_mul (by positivity) hx.ne'] at b
  have d : 999/1000*g ≤ 1-(1+g)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [hg,mul_le_mul_of_nonneg_left hu hg]
  have c := d.trans (one_sub_inv_le_log_of_pos (show 0 < 1+g by positivity))
  rw [mul_comm (999/1000:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [b,c]) ha

lemma full_step (h : Level S r k) (hk : 1 ≤ (k:ℝ)) (hr : 0 ≤ r)
    (high : (1+1/30400)*volume S r ≤ volume S (18*r)) :
    2895/1000 ≤ potential S (18*r)-potential S r := by
  have b := (Level_best h)
  have up : height S r ≤ height S (18^6*r) :=
    log_le_log (zero_lt_one.trans_le (hk.trans (Nat.cast_le.mpr (le_best h))))
      (Nat.cast_le.mpr (le_best (b.radius (le_mul_of_one_le_left hr
        (one_le_pow₀ (by norm_num))))))
  have a := charge (by norm_num : (0:ℝ) ≤ 88150) (zero_lt_one.trans_le (hk.trans h.size))
    (by norm_num : (0:ℝ) ≤ 1/30400) (by norm_num) high
  unfold potential
  linarith only [a,up,slide S r]

lemma next_level (hn : Room n) (hh : cutoff ≤ log (n:ℝ)) (hK : 2 ≤ K)
    {w : A n} {m : ℕ} (plan : Screen S R K w m)
    (pos : 1 ≤ R) (hr : R ≤ r) (h : Level S r (start n))
    (sep : Tight S (36*r)) (small : (best S r:ℝ) < (n:ℝ)^beta)
    (low : volume S (18*r) < (1+1/30400)*volume S r) :
    2895/1000 ≤ potential S (18*r)-potential S r := by
  let k := best S r
  have lev : Level S r k := Level_best h
  have hk : start n ≤ k := le_best h
  have sz : 10^8 ≤ (k:ℝ) := initial_size hn h
  have kp : 0 < (k:ℝ) := by linarith only [sz]
  have p : 0 < volume S r := kp.trans_le lev.size
  have r0 := zero_le_one.trans (pos.trans hr)
  have top : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := small.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [beta,reachExponent]))
  have inc := plan.increment r hr sep hk top lev
  have rich := plan.usable r hr sep hk top lev
  have ne : 0 ≤ volume S (18*r)-volume S r := sub_nonneg.mpr
    (volume_le (ball_mono (by linarith only [r0])))
  let z : ScalePoint :=
    ⟨30400*(volume S (18*r)-volume S r)/volume S r,
      div_nonneg (by positivity) p.le, (div_le_iff₀ p).2 (by linarith only [low])⟩
  have bill : z.x/30400 * volume S r = volume S (18*r)-volume S r := by
    dsimp [z]
    field_simp
  have fuel : Fuel S r k z :=
    ⟨by linarith only [inc,low,p],bill.ge⟩
  let ζ := advance z / (401/100)
  have near : 1/10^6 ≤ ζ := by unfold ζ advance;linarith only [z.hi]
  have smallζ : ζ ≤ 1/1000 := by unfold ζ advance;linarith only [z.lo]
  have large : 100 ≤ ζ*k := by
    have t := mul_le_mul_of_nonneg_right near kp.le
    linarith only [sz,t]
  let t := ⌊(1+ζ)*(k:ℝ)⌋₊
  have go : (1+99/100*ζ)*k ≤ (t:ℝ) := by
    have lt := Nat.lt_floor_add_one ((1+ζ)*(k:ℝ))
    unfold t
    linarith only [large,lt]
  have kt : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [large,go])
  have run : Level S (18^6*r) t :=
    Split.jump hn.toLarge (divisor_room z hh) r0 sep hk hK rich lev fuel small kt
      (Nat.floor_le (mul_nonneg (by linarith only [near]) kp.le))
  have a := charge (by norm_num : (0:ℝ) ≤ 88150) p
    (div_nonneg z.lo (by norm_num) : 0 ≤ z.x/30400)
    (by linarith only [z.hi]) (show (1+z.x/30400)*volume S r ≤ volume S (18*r)
      by linarith only [bill])
  have b := charge (by norm_num : (0:ℝ) ≤ 14100) kp
    (by linarith only [near] : 0 ≤ 99/100*ζ) (by linarith only [smallζ])
    (go.trans (Nat.cast_le.mpr (le_best run)))
  change _ ≤ 14100 * (height S (18^6*r)-height S r) at b
  have mix : 2895/1000 ≤ 999/1000*88150*(z.x/30400) + 999/1000*14100*(99/100*ζ) := by
    unfold ζ advance
    norm_num
    linarith only [z.lo,z.hi]
  unfold potential
  rw [←slide S r] at b
  exact mix.trans ((add_le_add a b).trans_eq (by ring))

theorem cost (hn : Room n) (hh : cutoff ≤ log (n:ℝ)) (hK : 2 ≤ K)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R)
    (h : Level S R (start n)) (powers : Powers n K) (exit : Exits n q) :
    diam S ≤ (n:ℝ)^q * (18:ℝ)^6 * (n:ℝ)^(1002/1000:ℝ) * ((n:ℝ)^(2001/1000:ℝ)*R) := by
  let base := (n:ℝ)^(2001/1000:ℝ)*R
  have rp := zero_le_one.trans hr
  have ub : R ≤ base :=
    le_mul_of_one_le_left rp (one_le_rpow hn.one.le (by norm_num))
  have need : (n:ℝ)*R ≤ base :=
    mul_le_mul_of_nonneg_right ((rpow_one (n:ℝ)).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))) rp
  let factor := (n:ℝ)^q * (18:ℝ)^5
  have eq : (n:ℝ)^q * (18:ℝ)^6 = factor * 18 := by unfold factor;ring
  rw [eq,rpow_def_of_pos hn.pos (1002/1000),mul_comm (log (n:ℝ))]
  have fp : 0 ≤ factor := by unfold factor;positivity
  have ok := hr.trans ub
  refine Radius.account (X:=ℝ) (r:=id) (P:=potential S) (good:=fun r => base ≤ r)
    (by norm_num : (1:ℝ) ≤ 18) fp (fun _ z => rp.trans (ub.trans z)) ?_
    base le_rfl (initial hn ok (h.radius ub)) (mul_nonneg (by norm_num) hn.plus.le)
  intro r top hard
  change base ≤ r at top
  change factor*r < diam S at hard
  have high := ok.trans top
  have r0 := zero_le_one.trans high
  have dr : r ≤ 18^5*r := le_mul_of_one_le_left r0 (by norm_num)
  have lev := h.radius (ub.trans top)
  have hbig : volume S (18^5*r) < (n:ℝ)^beta := by
    by_contra! fail
    apply hard.not_ge
    unfold factor
    rw [mul_assoc]
    exact exit.high gen (high.trans dr) (lev.radius dr) fail
  have hi : (best S r:ℝ) < (n:ℝ)^beta :=
    ((Level_best lev).size.trans (volume_le (ball_mono dr))).trans_lt hbig
  have gain : 2895/1000 ≤ potential S (18*r) - potential S r := by
    rcases le_or_gt ((1+1/30400)*volume S r) (volume S (18*r)) with highE|lowE
    · exact full_step (Level_best lev) (le_trans (by norm_num) (initial_size hn lev)) r0 highE
    have hD : (n:ℝ)^q*r < diam S := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (rpow_pos_of_pos hn.pos q).le (by norm_num : (1:ℝ) ≤ 18^5)) r0) hard
    have sep := exit.sep gen high lev hD
    obtain ⟨w,m,p⟩ := powers rp h (sep.mono ((need.trans top).trans (by linarith only [r0])))
    exact next_level hn hh hK p ok top lev sep hi lowE
  refine ⟨ceiling hn high lev hbig,18*r,top.trans (by linarith only [r0]),le_rfl,
    by linarith only [gain],mul_le_mul_of_nonneg_right ?_ r0⟩
  exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 18)).mp (step_log.trans gain)

end Diameter250.Moving
