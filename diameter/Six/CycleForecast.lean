import TrimForecast
import Six.CycleTraining

/-! The two-test forecast with shifts in [0,n), paper.tex lines 198–211.
Adapted from Sharper/FineForecast. The change is the deletion estimate,
using the partial final block in CycleTraining instead of an lcm hypothesis.
The remaining proportion covers both the deletion cost and the
probability and size requirements for the certified set. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
open Diameter250 Diameter250.Faster Diameter250.Faster.Independent
namespace Six.CycleForecast
open Classical Babai.Alt.Decoder.Two TrimForecast

variable {n N u d : ℕ} {B S : Finset (A n)}
  {r W U J t : ℝ} {g : A n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

private lemma some_labels13 {G I : Type*} {C : Finset G} (ν : Babai.Law C) (f : Finset I)
    (hf : f.Nonempty) (P : I → G → Prop)
    [∀ v, DecidablePred (fun i => P i v)]
    (h : ∑ x ∈ f, ν.prob (fun v => ¬P x v) ≤ 1999/2000 * (f.card:ℝ)) :
    1/4096 ≤ ν.prob (fun v => f.card ≤ 4096*(f.filter fun x => P x v).card) := by
  let Q (v : G) := f.card ≤ 4096*(f.filter fun x => P x v).card
  have bound : 4095/4096 * (f.card:ℝ) * ν.prob (fun v => ¬Q v) ≤ 1999/2000 * (f.card:ℝ) := by
    have c := ν.mean_count f (fun x v => ¬P x v)
    refine le_trans (ν.markov (fun _ _ => by positivity) ?_) (c.le.trans h)
    intro v _ hv
    have count := card_filter_add_card_filter_not (s:=f) (p:=fun x => P x v)
    unfold Q at hv
    have u : 4095*f.card ≤ (f.filter fun x => ¬P x v).card * 4096 := by omega
    have w : 4095*(f.card:ℝ) ≤ ((f.filter fun x => ¬P x v).card:ℝ)*4096 := by exact_mod_cast u
    linarith only [w]
  rw [ν.complement] at bound
  have fp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hf)
  change 1/4096 ≤ ν.prob Q
  apply le_of_mul_le_mul_right _ fp
  linarith only [bound,fp]

variable (h : Trained hb hf l W t)
include h in
private lemma two_attempts13 (pos : 0 < N) (c : t ≤ 977/1000) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => ¬agrees g l v x x) ≤
      999471/1000000 * ((colour g d).card:ℝ) := by
  let ν := Law.uniform (canDraw hb hf u pos)
  let e (x : Fin n) := ν.prob (fun v => ¬allows g l v x x)
  have ps (x : Fin n) (_ : x ∈ colour g d) :
      (runN hb hf u 2 pos).prob (fun v => ¬agrees g l v x x) ≤ 954529/1000000 + 46/1000*e x := by
    unfold e ν
    rw [Law.complement,independentTests,Law.complement]
    nlinarith only [sq_nonneg ((Law.uniform (canDraw hb hf u pos)).prob (fun v =>
      allows g l v x x) - 23/1000)]
  refine (sum_le_sum ps).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have z : ∑ x ∈ colour g d, e x ≤ (colour g d).card * t := missesN h pos
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
theorem pairs_interval (pos : 0 < n) (p : Peak g d) (wp : 0 < W) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).mean (fun v => ((options g l v x).card:ℝ)) ≤
      (colour g d).card * (2*W^2*(1+log (n:ℝ))*Factors.count d) := by
  have e (x : Fin n) :
      (runN hb hf u 2 pos).mean (fun v => ((options g l v x).card:ℝ)) =
      ∑ z, (runN hb hf u 2 pos).prob (fun v => agrees g l v x z) :=
    Law.mean_count _ _ (fun z v => agrees g l v x z)
  simp_rw [e, independentTests]
  exact CycleTraining.pairs h p wp (nonempty_range_iff.mpr pos.ne')

include h in
private lemma deleted13 (pos : 0 < n)
    (p : Peak g d) (hw : 300 ≤ W) (hp : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => U < (options g l v x).card) ≤
      (colour g d).card / 50000 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (runN hb hf u 2 pos).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((pairs_interval h pos p wp).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private theorem partial_often13 (pos : 0 < n)
    (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 977/1000) :
    1/4096 ≤ (runN hb hf u 2 pos).prob
      (fun v => (colour g d).card ≤ 4096*(Two.certified g (colour g d) l U v).card) := by
  apply some_labels13 _ _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := runN hb hf u 2 pos
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (two_attempts13 h pos c) (deleted13 h pos p hw hU room)).trans (by linarith)


private theorem make_fine (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g n) (pos : 0 < n)
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (hJnext : ∀ D : Block n (u+1), ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t)
    (miss : t ≤ 977/1000)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log (colour g d).card)) ≤
      4855/10000*volume S r) :
    Nonempty (Forecast13 (ball S r) (colour g d) (exp (4855/10000*volume S r))
      ((ball S r).card:ℝ) U) := by
  obtain ⟨l,h⟩ := Babai.Alt.Reading.Insert.learn_insertion hb p.positive (by linarith : 1 < W) hJnext cost
  have hcost := log_tickets (S:=S) (r:=r) (F:=colour g d) (m:=2) (u:=u)
    (θ:=4855/10000) (η:=0) (q:=0) (p.pos.trans_le p.top)
    (Nat.cast_pos.mpr (card_pos.mpr p.positive)) hp
    (by simpa only [zero_mul, mul_zero, add_zero] using pay)
  simp only [zero_mul, mul_zero, Real.rpow_zero, mul_one] at hcost
  have scaled := mul_le_mul_of_nonneg_right hcost (exp_pos (4855/10000*volume S r)).le
  have scale : exp ((1-4855/10000)*volume S r) * exp (4855/10000*volume S r) =
      ((ball S r).card:ℝ) := by
    rw [← exp_add, show (1-4855/10000)*volume S r + 4855/10000*volume S r =
      volume S r by ring, volume, exp_log (Nat.cast_pos.mpr (card_pos.mpr hb))]
  rw [mul_assoc _ (exp ((1-4855/10000)*volume S r)),scale] at scaled
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (canDraw hb p.positive u pos) 2,
    Two.certified g (colour g d) l U, encode g, fun _ => Two.truncate g l U,
    fun _ _ => filter_subset _ _, partial_often13 h pos p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price_ticketsN hr powers hv
      (Nat.cast_nonneg _) hJ scaled,
    fun _ _ a _ => Two.truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => Two.correct _ _ _ _ _ hx⟩⟩

private lemma train_room (hn : Room n) (divs : Factors.count d ≤ (n:ℝ)^(1/10000:ℝ)) :
    100000*((n:ℝ)^(1325/100000:ℝ))^2*(1+log (n:ℝ))*Factors.count d ≤
      (n:ℝ)^(26601/1000000:ℝ) := by
  have lp := hn.plus
  have one : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have big : 200000 ≤ log (n:ℝ)^9 :=
    (show 200000 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ one (by decide))
  have h : 100000*(1+log (n:ℝ)) ≤ log (n:ℝ)^10 := by
    linarith only [one,mul_le_mul_of_nonneg_right big lp.le]
  apply (mul_le_mul_of_nonneg_left divs (by positivity :
    0 ≤ 100000*((n:ℝ)^(1325/100000:ℝ))^2*(1+log (n:ℝ)))).trans
  calc
    _ = 100000*(1+log (n:ℝ))*((n:ℝ)^(1325/100000+1325/100000+1/10000:ℝ)) := by
      rw [rpow_add hn.pos,rpow_add hn.pos]
      ring
    _ ≤ log (n:ℝ)^10 * ((n:ℝ)^(1325/100000+1325/100000+1/10000:ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := hn.power (by norm_num)

/-- Each record uses two tests. Insert the proposed answer among the
training coordinates and read the completed list from the left. -/
theorem forecast_fine (hn : Room n) (hr : 0 ≤ r) (low : (start n:ℝ) ≤ volume S r)
    (slow : volume S (4*r) - volume S r ≤ (527/100000:ℝ)*volume S r)
    (peak : Peak g d) (many : (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card)
    (powers : ShortPowers S r g n) (pos : 0 < n)
    (images : ∀ {l : ℕ} (D : Fin l → Fin n), ((listImages S r D (colour g d)).card:ℝ) ≤
      exp (598/100000 * volume S r))
    (divs : Factors.count d ≤ (n:ℝ)^(1/10000:ℝ)) :
    Nonempty (Forecast13 (ball S r) (colour g d) (exp (4855/10000 * volume S r))
      ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) := by
  have np := hn.pos
  have lp := hn.plus
  have ep := volume_nonneg S r
  have hw : 300 ≤ (n:ℝ)^(1325/100000:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (by positivity),log_rpow np]
    linarith only [hn.long,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 300)]
  let u := ⌊462/1000*volume S r/log (n:ℝ)⌋₊
  have lower : 462/1000 * volume S r ≤ ((u:ℝ)+1)*log (n:ℝ) := by
    apply (div_le_iff₀ lp).mp
    exact (Nat.lt_floor_add_one _).le
  have upper : (u:ℝ)*log (n:ℝ) ≤ 462/1000 * volume S r + log (n:ℝ) := by
    have f := (le_div_iff₀ lp).mp (Nat.floor_le
      (by positivity : 0 ≤ 462/1000*volume S r/log (n:ℝ)))
    unfold u
    linarith only [f,lp]
  refine make_fine (u:=u) (t:=977/1000) (J:=exp (598/100000 * volume S r))
    ⟨1,one_ball S r⟩ peak hr powers pos hw
    (rpow_pos_of_pos np _) (train_room hn divs)
    (by positivity) (fun D => images D) (fun D => images D) ?_ le_rfl ?_
  · rw [log_exp,log_rpow np]
    linarith only [lower,ep]
  have hf := log_le_log (rpow_pos_of_pos np _) many
  rw [log_rpow np] at hf
  have sq : (1000*log (n:ℝ))^2 ≤ volume S r := (Nat.le_ceil _).trans low
  have one : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have spare : 1000000*log (n:ℝ) ≤ volume S r := by
    linarith only [sq,mul_le_mul_of_nonneg_right one lp.le]
  rw [log_exp]
  push_cast
  linarith only [slow,upper,spare,ep,
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) u)]

end Six.CycleForecast
end
