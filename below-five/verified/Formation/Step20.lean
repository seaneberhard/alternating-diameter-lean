import Formation.Step19

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CycleTraining.lean -/
/-!
# The n-shift prediction bound for the existing training law

Paper.tex, lines 198–211. Identify the concrete uniform trial on a training
sample and a shift with the independent average in CyclePredict.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Six.CycleTraining
open Classical

variable {n u d : ℕ} {B : Finset (A n)} {W t : ℝ} {g : A n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

def labels (l : Look n u) (v : Sample n u) (y : Fin n) : Finset (Fin n) :=
  l v.2 (outcome v) (v.1.val y)

lemma trial (hb : B.Nonempty) (hf : (colour g d).Nonempty) (l : Look n u)
    (hn : (range n).Nonempty) (x z : Fin n) :
    (Law.uniform ((hb.product (pool_ready hf u)).product hn)).prob
      (fun v => allows g l v x z) =
    CyclePredict.testProb g.val (Law.uniform (hb.product (pool_ready hf u))).mean
      (labels l) x z := by
  rw [Law.prob, Law.uniform_pair (hb.product (pool_ready hf u)) hn, CyclePredict.testProb, Fintype.card_fin]
  congr 1
  funext v
  change ((range n).card:ℝ)⁻¹ * (∑ i ∈ range n, bit (allows g l (v,i) x z)) = _
  rw [card_range, CyclePredict.shiftProb, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : allows g l (v,i) x z
  · rw [bit, ite_eq_left h]
    exact (ite_eq_left h).symm
  rw [bit, ite_eq_right h]
  exact (ite_eq_right h).symm

/-- The probability for two independent successful trials is the square
of the one-trial probability, averaged over the n available shifts. -/
theorem pairs (h : Trained hb hf l W t) (p : Peak g d) (hw : 0 < W) (hn : (range n).Nonempty) :
    ∑ x ∈ colour g d, ∑ z,
      (Law.uniform ((hb.product (pool_ready hf u)).product hn)).prob
        (fun v => allows g l v x z) ^ 2 ≤
      (colour g d).card * (2 * W ^ 2 * (1 + log (n:ℝ)) * Factors.count d) := by
  have peak : CyclePredict.Peak g.val d := ⟨p.positive, p.bound⟩
  have e : Factors.divisors d = d.divisors := by
    ext k
    rw [Factors.mem p.pos, Nat.mem_divisors, and_iff_left p.pos.ne']
  have bound := CyclePredict.pairs_old_bound (Law.uniform (hb.product (pool_ready hf u))).cap
    (labels l) (W := W) (fun _ _ _ => h.1 _ _ _) peak hw.le
  rw [Fintype.card_fin] at bound
  simp_rw [trial hb hf l hn]
  rw [Factors.count, e]
  exact bound

end Six.CycleTraining
end
end

section
/- Six/CycleForecast.lean -/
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
end

section
/- Thirteen/Divisor.lean -/
/-! The divisor and period bounds for the two prediction tests. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Diameter250.XIII

variable {n d : ℕ}

theorem divisor13 (h : (2:ℝ)^30000 ≤ log (n:ℝ)) (hd : 0 < d) (top : d ≤ n) :
    Factors.count d ≤ (n:ℝ)^(1/10000:ℝ) :=
  Factors.divisor_bound hd top h (by norm_num)

theorem peak13 (hn : Room n) (g : A n) :
    ∃ d, Peak g d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card := by
  obtain ⟨d,p⟩ := peak_exists g (by have := hn.size; omega)
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have a : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
  have b : 1 + log (n:ℝ) ≤ log (n:ℝ)^10 := by
    linarith only [m,mul_le_mul_of_nonneg_right a hn.plus.le]
  exact ⟨d,p,broad_peak p b
    (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))⟩

end Diameter250.XIII
end
end

section
/- Six/CycleBridge.lean -/
/-!
# Forecast from one interval of n powers

Paper.tex, lines 47–214 and 3244. Separation for differences can use the
larger fixed-point threshold. The original powers themselves still use .804.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
open Diameter250 Diameter250.XIII Diameter250.Faster
open Six.CycleList Six.CycleStart Six.CycleLong
namespace Six.CycleBridge

variable {n b a m : ℕ} {S : Finset (A n)} {u : A n} {r R ρ : ℝ}

/-- This is the precise probabilistic input needed from lines 112–170.
For each radius comparison used by the existing telescope there must be
a distribution on the two masks for which the two specified image tests
are correct with probability ≥ 19/20 at every eligible letter. -/
def ReadingEstimate (S : Finset (A n)) (u : A n) (r ρ : ℝ) : Prop :=
  ∀ a b m, Prepared S u r ρ a b m → Tests S u r a b m

/-- From the filtered power and the two estimates to the existing forecast
interface, with no lcm bound on any pair of periods. -/
theorem forecast_of_tests (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hρ : ρ ≤ 808/1000) (pr : Prepared S u r ρ a b m) (tests : Tests S u r a b m)
    (low : (start n:ℝ) ≤ volume S r)
    (sep : TightAt S (14*stage r 219) (cutoff n ρ)) (cost : Calm S r) :
    ∃ d, Peak u d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour u d).card ∧
      Nonempty (Forecast13 (ball S r) (colour u d) (exp (4855/10000 * volume S r))
        ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) := by
  obtain ⟨d,peak,many⟩ := peak13 hn u
  exact ⟨d,peak,many,CycleForecast.forecast_fine hn pr.setup.rad low
    (stage_record pr.setup.rad cost) peak many pr.setup.power pr.setup.size
    (fun D => CycleLong.long_list hn hρ pr tests low sep cost D peak.pos peak.top)
    (divisor13 large peak.pos peak.top)⟩

theorem forecast_of_order (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hR : 0 ≤ R) (hr : (n:ℝ) * R ≤ r) (hu : u ∈ ball S R)
    (ho : n ^ 3 < orderOf u)
    (read : ReadingEstimate S u r (804/1000)) (base : Level S r (start n))
    (sep : Tight S (14*stage r 219)) (cost : Calm S r) :
    ∃ d, Peak u d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour u d).card ∧
      Nonempty (Forecast13 (ball S r) (colour u d) (exp (4855/10000 * volume S r))
        ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) := by
  have r0 := (mul_nonneg (Nat.cast_nonneg n) hR).trans hr
  have le : r ≤ 14*stage r 219 := (by linarith : r ≤ 100*r).trans (stage_local r0)
  have ρ : (804:ℝ)/1000 ≤ 808/1000 := by norm_num
  obtain ⟨a,b,m,pr⟩ := prepare_of_order hn ρ hR hr hu ho (sep.mono le)
  exact forecast_of_tests hn large ρ pr (read a b m pr) base.size (tight_at sep) cost

end Six.CycleBridge
end
end

section
/- Six/CycleMasks.lean -/
/-!
# Independent opening masks for the reading argument

Paper.tex, lines 97–174. We transport the ordinary opening law on the
alternating group to the finite mask space of CycleRead. The second
test is discharged by CycleSecond, leaving estimates for the first.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond
namespace Six.CycleMasks

variable {n m N T h score a b : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w : A n} {S : Finset (A n)} {r s t ρ : ℝ}

def mask (z : A n × A n) : CycleRead.Masks (Fin n) := (z.1.val,z.2.val)

lemma inj : Function.Injective (mask (n := n)) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

def weights (μ : Babai.Law B) : CycleRead.Masks (Fin n) → ℝ :=
  Function.extend mask (μ.independent μ).weight 0

def masks (B : Finset (A n)) := (B ×ˢ B).image mask

lemma mass_eq (μ : Babai.Law B) (Q : CycleRead.Masks (Fin n) → Prop) :
    CycleRead.mass (masks B) (weights μ) Q =
      (μ.independent μ).prob (fun z => Q (mask z)) := by
  classical
  rw [CycleRead.mass, sum_filter, masks, sum_image inj.injOn, Law.prob, Law.weighted]
  refine sum_congr rfl fun z _ => ?_
  rw [weights, inj.extend_apply]
  by_cases h : Q (mask z) <;> simp [h]

lemma mass_one (μ : Babai.Law B) : ∑ z ∈ masks B, weights μ z = 1 := by
  rw [masks, sum_image inj.injOn, ← (μ.independent μ).sum_weight]
  exact sum_congr rfl fun z _ => inj.extend_apply _ _ _

lemma mask_support (p : CycleRead.Masks (Fin n)) (hp : p ∈ masks B) :
    p.1 ∈ view B ∧ p.2 ∈ view B := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  exact ⟨mem_image_of_mem _ (mem_product.mp hz).1, mem_image_of_mem _ (mem_product.mp hz).2⟩

lemma mask_nonneg (μ : Babai.Law B) (p : CycleRead.Masks (Fin n)) (hp : p ∈ masks B) :
    0 ≤ weights μ p := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hp
  rw [weights, inj.extend_apply]
  exact Law.weight_nonneg _ _

lemma second_word (a c u : A n) (p : A n × A n) :
    CycleRead.word (mask p) (a.val,c.val,u.val) * ((mask p).2 * c.val)⁻¹ =
      (readLeft (word a c u p.1 p.2) (p.2*c)).val := by
  unfold readLeft word
  rw [← mul_assoc a]
  rfl

/-- The first mask estimate is stated for a fixed number of short samples,
uniformly in the two commuters and the conjugate chosen by the encoding. -/
def First (μ : Babai.Law B) (C : Finset (A n)) (w : A n) (m N h score : ℕ) : Prop :=
  ∀ a ∈ C, ∀ c ∈ C, ∀ u : A n, (fixed u).card = m →
    ∀ x, window n m < period w x → period w x ≤ N →
      19/20 ≤ (μ.independent μ).prob (fun p => ∀ y,
        CycleRead.firstTest (view C) w.val N (window n m) h score (mask p).2
          (CycleRead.word (mask p) (a.val,c.val,u.val)) x y ↔ y = c.val x)

theorem reading (pr : CycleStart.Prepared S u r ρ a b m) (hn : Room n)
    {μ : Babai.Law (ball S r)} (law : Opening μ)
    (first : First μ (commuters S (6*s) (u^b)) (u^b) m (n/b) h score) :
    Reading S (u^b) (u^a) r s t (n/b) (window n m) h score
      (masks (ball S r)) (weights μ) := by
  have size (v) (hv : v ∈ CycleList.conjugates (ball S t) (u ^ a)) :
      (fixed v).card = m := by
    obtain ⟨g,_,rfl⟩ := mem_image.mp hv
    exact (fixed_conjugate g _).trans pr.witness
  refine ⟨mask_support,mask_nonneg μ,by rw [mass_one]; norm_num,?_,?_⟩
  · intro f hf c hc v hv x hx hx'
    obtain ⟨f',hf',rfl⟩ := mem_image.mp hf
    obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
    rw [mass_one, mass_eq]
    linarith only [first f' hf' c' hc' v' (size _ hv') x hx hx']
  intro f hf c hc v hv x hx _
  obtain ⟨f',hf',rfl⟩ := mem_image.mp hf
  obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
  obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
  rw [mass_one, mass_eq]
  simp_rw [second_word]
  have sc : Scale n m := ⟨hn,pr.lower,pr.limit⟩
  have bound := second_pair sc law (C := commuters S (6*s) (u^b)) (w := u^b)
    (fun _ hd => (mem_commuters.mp hd).2) hf' hx.le c' (size _ hv')
  unfold accept at bound
  linarith only [bound]

end Six.CycleMasks
end
end

section
/- Six/CycleWrong.lean -/
/-!
# Errors at wrong images in the first mask test

Paper.tex, lines 140–168. The opening law pays for four disjoint arrows,
including the union over all candidate images. The other error is reduced
to a joint estimate for h pairs of disjoint cycles with specified scores.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleMasks
namespace Six.CycleWrong

variable {n m N T h score : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c d : A n} {x : Fin n}

private noncomputable def eqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

def Rows (w c d : A n) (N T h b : ℕ) (x : Fin n) (σ V : A n) : Prop :=
  let A := fun z => V.val (d.val z)
  let B' := fun z => V.val (c.val (σ.val z))
  ∃ F ⊆ Babai.Alt.segment w x T, F.card = h ∧
    (∀ z ∈ F, d.val z ≠ c.val (σ.val z) ∧ T < period w (A z) ∧
      CycleRead.matched w.val N (A z) (B' z) ∧
      b ≤ (CycleRead.hits w.val N T (V*c).val (V*c*σ).val (A z) (B' z)).card) ∧
    ∀ z ∈ F, ∀ z' ∈ F, z ≠ z' →
      ¬w.val.SameCycle (A z) (A z') ∧ ¬w.val.SameCycle (B' z) (B' z') ∧
      ¬w.val.SameCycle (A z) (B' z')

/-- The second part of the error estimate, after the first mask is fixed. -/
def Joint (μ : Babai.Law B) (w c d : A n) (N T h b : ℕ) (x : Fin n) : Prop :=
  ∀ σ : A n, μ.prob (Rows w c d N T h b x σ) ≤ 1/(100*(n:ℝ))

lemma arrows (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (u c d : A n) :
    μ.prob (fun W => CycleRead.fourArrows w.val (signal u W).val (window n m)
      x c.val d.val) ≤ 1/(10000*(n:ℝ)) := by
  have ht : (@CycleRead.segment _ (eqFin n) w.val (window n m) x).card = window n m := by
    rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
    simpa only [CycleRead.segment, Babai.Alt.segment, Subgroup.coe_pow] using segment_card hx
  refine le_trans (μ.prob_mono ?_) (sc.four law ht u 1 (c⁻¹*d).val)
  rintro W _ ⟨F,hF,hcard,hits,dis⟩
  have e (z) (hz : z ∈ F) : (signal u W).val z = (c⁻¹*d).val z :=
    c.val.eq_symm_apply.mpr (hits z hz).symm
  refine ⟨F,hF,hcard,?_,?_⟩
  · intro z hz y hy
    rw [← e y hy]
    exact dis z hz y hy
  exact fun z hz => signal_graph.mp (e z hz)

def pass (C : Finset (A n)) (w a c u : A n) (N T h score : ℕ)
    (x y : Fin n) (p : A n × A n) : Prop :=
  CycleRead.firstTest (view C) w.val N T h score (mask p).2
    (CycleRead.word (mask p) (a.val,c.val,u.val)) x y

/-- Keep the same possible candidates, but arrange that the chosen
representative witnesses acceptance. -/
lemma wrong_witness (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (hd : d ∈ C) {y : Fin n} (he : d.val x = y) (wrong : y ≠ c.val x)
    {p : A n × A n} (hp : pass C w a c u N T h score x y p) :
    CycleRead.fourArrows w.val (signal u p.1).val T x c.val d.val ∨
      Rows w c d N T h score x (signal u p.1) p.2 := by
  have commD : ∀ v ∈ view C, v * w.val = w.val * v := by
    intro v hv
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    exact congrArg Subtype.val (comm g hg)
  have hp' : @CycleRead.firstTest _ (eqFin n) (view C) w.val N T h score p.2.val
      (a.val * p.2.val * c.val * (signal u p.1).val) x y := by
    rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
    exact hp
  obtain ⟨v,hv,hvy,ev⟩ := CycleRead.wrong_first (a := a.val) (c := c.val)
    (V₀ := p.2.val) (σ := (signal u p.1).val) (N := N) (T := T) (h := h) (b := score)
    (x := x) commD (mem_image_of_mem _ ha) (mem_image_of_mem _ hc) wrong hp'
  have same (z) (hz : z ∈ @CycleRead.segment _ (eqFin n) w.val T x) : d.val z = v z :=
    (@CycleRead.segment_agree_iff _ (eqFin n) w.val d.val v T x z
      (congrArg Subtype.val (comm d hd)) (commD v hv) hz).mpr (he.trans hvy.symm)
  rcases ev with ev|ev
  · obtain ⟨F,hF,hcard,agree,dis⟩ := ev
    exact Or.inl ⟨F,hF,hcard,fun z hz => (same z (hF hz)).trans (agree z hz),dis⟩
  obtain ⟨F,hF,hcard,rows,dis⟩ := ev
  have sub : F ⊆ Babai.Alt.segment w x T := by
    have e : @CycleRead.segment _ (eqFin n) w.val T x = Babai.Alt.segment w x T := by
      rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
      simp only [CycleRead.segment, Babai.Alt.segment, Subgroup.coe_pow]
    rw [← e]
    exact hF
  refine Or.inr ⟨F,sub,hcard,?_,?_⟩
  · intro z hz
    dsimp only
    rw [same z (hF hz)]
    exact rows z hz
  intro z hz z' hz' hne
  dsimp only
  rw [same z (hF hz),same z' (hF hz')]
  exact dis z hz z' hz' hne


/-- A probability for h joint scores, after excluding coincident arrows,
is the only remaining input for all wrong candidates together. -/
theorem false_bound (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (joint : ∀ d ∈ C, d.val x ≠ c.val x → Joint μ w c d N (window n m) h score x)
    (u : A n) :
    (μ.independent μ).prob (fun p => ∃ y, y ≠ c.val x ∧
      pass C w a c u N (window n m) h score x y p) ≤ 101/10000 := by
  let Q (y : Fin n) (p : A n × A n) :=
    y ≠ c.val x ∧ pass C w a c u N (window n m) h score x y p
  have per (y : Fin n) (_ : y ∈ univ) : (μ.independent μ).prob (Q y) ≤
      1/(10000*(n:ℝ)) + 1/(100*(n:ℝ)) := by
    by_cases hy : ∃ d ∈ C, d.val x = y ∧ y ≠ c.val x
    · obtain ⟨d,hd,rfl,hne⟩ := hy
      refine μ.conditional μ (by positivity) (arrows sc law hx u c d) ?_
      intro W _ hW
      refine (μ.prob_mono ?_).trans (joint d hd hne (signal u W))
      intro V _ hV
      exact (wrong_witness comm ha hc hd rfl hV.1 hV.2).resolve_left hW
    apply (μ.independent μ).cap
    intro p _
    rw [bit_no (by
      rintro ⟨hne,d,hd,he,_⟩
      obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
      exact hy ⟨d',hd',he,hne⟩)]
    positivity
  refine ((μ.independent μ).union_bound univ Q (fun _ _ ⟨y,hy⟩ =>
    ⟨y,mem_univ y,hy⟩) per).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := sc.room.pos
  exact le_of_eq (by field_simp; ring)

end Six.CycleWrong
end
end

section
/- Six/CycleTrue.lean -/
/-!
# The correct candidate in the first reading

Paper.tex, lines 128–139. We retain 4h+16 fixed letters selected after W.
For the second mask the one-letter score error controls the number of
failures by Markov. Two-letter accuracy bounds the chance of repeated
cycles. Thus only a one-letter score estimate is needed on a typical W.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleMasks Six.CycleWrong
namespace Six.CycleTrue

variable {n m N T h score : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c d : A n} {x : Fin n}

def rate (n m : ℕ) : ℝ := (window n m:ℝ)*m/n
def quota (n m : ℕ) : ℕ := ⌊rate n m / 10⌋₊

lemma enough (sc : Scale n m) :
    ((4*quota n m+16:ℕ):ℝ) ≤ rate n m / 2 := by
  have lo : 10000 ≤ rate n m := sc.expectation
  have up : (quota n m:ℝ) ≤ rate n m / 10 := Nat.floor_le (by linarith)
  push_cast
  linarith only [up,lo]

lemma rate_upper (sc : Scale n m) : rate n m ≤ 9*log (n:ℝ) := by
  rw [rate, div_le_iff₀ sc.room.pos]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sc.span_bound)
    (Nat.cast_nonneg _)).trans (Diameter250.Code.trial sc.room sc.root sc.high true).1.above

lemma rare (sc : Scale n m) :
    rate n m ^ 2 * (2*(m:ℝ)/n) ≤ 1/100 := by
  have hn := sc.room
  have np := hn.pos
  have lp := hn.plus
  have l8 : 16200 ≤ log (n:ℝ)^8 :=
    (by linarith only [hn.long] : 16200 ≤ log (n:ℝ)).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (8:ℕ) ≠ 0))
  have k : 200 * rate n m ^ 2 ≤ log (n:ℝ)^10 := by
    have hp : 0 ≤ rate n m := by unfold rate; positivity
    rw [show (10:ℕ) = 8+2 by decide,pow_add]
    linarith only [pow_le_pow_left₀ hp (rate_upper sc) 2,
      mul_le_mul_of_nonneg_right l8 (sq_nonneg (log (n:ℝ)))]
  have e := hn.power (x := 804/1000) (y := 1) (by norm_num)
  rw [rpow_one] at e
  rw [← mul_div_assoc, div_le_div_iff₀ np (by norm_num)]
  linarith only [(mul_le_mul k sc.high (Nat.cast_nonneg _) (by positivity)).trans e]

lemma point_pair (hn : Room n) (law : Opening μ) {x y : Fin n} (hxy : x ≠ y)
    (z t : Fin n) :
    μ.prob (fun V => V.val x = z ∧ V.val y = t) ≤ 2 / (n:ℝ)^2 := by
  by_cases he : z = t
  · apply μ.cap
    intro V _
    rw [bit_no (fun h => hxy (V.val.injective (h.1.trans (he.trans h.2.symm))))]
    positivity
  have hk : 2 ≤ start n := by have := hn.start_low; omega
  have hp := hit_factor (x := 1) (n := n) (ε := (n:ℝ)⁻¹)
    (by linarith only [hn.huge]) le_rfl
  refine (μ.prob_mono (Q := fun V => V • pair x y hxy = pair z t he)
    (fun _ _ => pair_eq.mpr)).trans ((Spread.upper law hk _ _).trans ?_)
  rw [one_pow,one_mul,div_pow,one_pow] at hp
  refine hp.trans ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

def Clash (w : A n) (N : ℕ) (y z : Fin n) : Prop :=
  period w y ≤ N ∧ period w z = period w y

lemma clash (hn : Room n) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    {x y : Fin n} (hxy : x ≠ y) :
    μ.prob (fun V => Clash w N (V.val x) (V.val y)) ≤ 2*(m:ℝ)/n := by
  let Q (z : Fin n) (V : A n) :=
    V.val x = z ∧ period w z ≤ N ∧ V.val y ∈ colour w (period w z)
  have bound (z : Fin n) (_ : z ∈ univ) :
      μ.prob (Q z) ≤ m * (2 / (n:ℝ)^2) := by
    by_cases hz : period w z ≤ N
    · refine (μ.union_bound (colour w (period w z)) (fun t V => V.val x = z ∧ V.val y = t)
        (fun V _ hv => ⟨_,hv.2.2,hv.1,rfl⟩) (fun t _ => point_pair hn law hxy z t)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (classes _ (period_pos w z) hz))
        (by positivity)
    apply μ.cap
    intro V _
    rw [bit_no (fun hv => hz hv.2.1)]
    positivity
  refine (μ.union_bound univ Q (fun V _ hv =>
    ⟨_,mem_univ _,rfl,hv.1,mem_colour.mpr hv.2⟩) bound).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := hn.pos
  exact le_of_eq (by field_simp)

def Collision (w c : A n) (N : ℕ) (F : Finset (Fin n)) (V : A n) : Prop :=
  ∃ y ∈ F, ∃ z ∈ F, y ≠ z ∧ Clash w N (V.val (c.val y)) (V.val (c.val z))

lemma collision (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c : A n) {F : Finset (Fin n)} (hF : (F.card:ℝ) ≤ rate n m) :
    μ.prob (Collision w c N F) ≤ 1/100 := by
  let Q (p : Fin n × Fin n) (V : A n) := p.1 ≠ p.2 ∧
    Clash w N (V.val (c.val p.1)) (V.val (c.val p.2))
  have bound (p : Fin n × Fin n) (_ : p ∈ F ×ˢ F) : μ.prob (Q p) ≤ 2*(m:ℝ)/n := by
    by_cases he : p.1 = p.2
    · apply μ.cap
      intro V _
      rw [bit_no (fun h => h.1 he)]
      positivity
    exact (μ.prob_mono (fun _ _ h => h.2)).trans
      (clash sc.room law classes (c.val.injective.ne he))
  refine (μ.union_bound (F ×ˢ F) Q ?_ bound).trans ?_
  · rintro _ _ ⟨y,hy,z,hz,h⟩
    exact ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,h⟩
  rw [card_product,Nat.cast_mul,←sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hF 2)
    (by positivity)).trans (rare sc)

/-- A true row follows one and the same cycle from A in the two columns. -/
def Good (w c σ : A n) (N T score : ℕ) (z : Fin n) (V : A n) : Prop :=
  let A := V.val (c.val z)
  T < period w A ∧ period w A ≤ N ∧
    score ≤ (CycleRead.hits w.val N T (V*c).val (V*c*σ).val A A).card

/-- Single-row error for a typical first mask, at each fixed letter. -/
def Single (μ : Babai.Law B) (w c u : A n) (N T score : ℕ) (x : Fin n) : Prop :=
  ∃ Q : A n → Prop, μ.prob (fun W => ¬ Q W) ≤ 1/100 ∧
    ∀ W ∈ B, Q W → ∀ z ∈ Babai.Alt.segment w x T, (signal u W).val z = z →
      μ.prob (fun V => ¬ Good w c (signal u W) N T score z V) ≤ 1/1000

lemma clash_of_cycle {y z : Fin n} (hy : period w y ≤ N) (h : w.val.SameCycle y z) :
    Clash w N y z := by
  obtain ⟨i,hi⟩ := h.exists_nat_pow_eq
  have h' : (w^i).val y = z := hi
  exact ⟨hy,h' ▸ period_shift w y i⟩

lemma good_pass (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    {W V : A n} {F E : Finset (Fin n)} (sub : F ⊆ Babai.Alt.segment w x T)
    (fix : ∀ z ∈ F, (signal u W).val z = z) (he : E ⊆ F) (big : 3*h+12 ≤ E.card)
    (good : ∀ z ∈ E, Good w c (signal u W) N T score z V)
    (dist : ¬ Collision w c N F V) : pass C w a c u N T h score x (c.val x) (W,V) := by
  let Z := a.val * V.val * c.val * (signal u W).val
  let A (z : Fin n) := V.val (c.val z)
  have ca : a.val*w.val = w.val*a.val := congrArg Subtype.val (comm a ha)
  have cc : c.val*w.val = w.val*c.val := congrArg Subtype.val (comm c hc)
  have eq (z) (hz : z ∈ E) : Z z = a.val (A z) := by
    change a.val (V.val (c.val ((signal u W).val z))) = _
    rw [fix z (he hz)]
  have no (z) (hz : z ∈ E) (z') (hz' : z' ∈ E) (hne : z ≠ z') :
      ¬w.val.SameCycle (A z) (A z') :=
    fun h => dist ⟨z,he hz,z',he hz',hne,clash_of_cycle (good z hz).2.1 h⟩
  change CycleRead.firstTest (view C) w.val N T h score V.val Z x (c.val x)
  refine ⟨c.val,mem_image_of_mem _ hc,rfl,E,he.trans sub,big,?_,?_⟩
  · intro z hz
    obtain ⟨hl,hu,hs⟩ := good z hz
    rw [eq z hz]
    refine ⟨hl,⟨(CycleRead.period_commutes ca (A z)).symm,hu⟩,?_⟩
    unfold Z
    rw [CycleRead.hits_transport ca cc]
    exact hs
  intro z hz z' hz' hne
  rw [eq z hz,eq z' hz']
  refine ⟨no z hz z' hz' hne,?_⟩
  intro same
  have e := same.conj (g := a.val⁻¹)
  have ca' : a.val⁻¹ * w.val = w.val * a.val⁻¹ := (Commute.inv_left ca).eq
  rw [ca',mul_inv_cancel_right] at e
  apply no z hz z' hz' hne
  simpa only [Perm.coe_inv, Equiv.symm_apply_apply] using e

lemma markov_rows {F : Finset (Fin n)} (pos : 0 < F.card) (P : Fin n → A n → Prop)
    (bad : ∀ z ∈ F, μ.prob (P z) ≤ 1/1000) [∀ V, DecidablePred (fun z => P z V)] :
    μ.prob (fun V => F.card ≤ 4 * (F.filter fun z => P z V).card) ≤ 4/1000 := by
  have fp : (0:ℝ) < F.card := Nat.cast_pos.mpr pos
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < F.card / 4 by positivity)
  refine (μ.markov (f := fun V => ((F.filter fun z => P z V).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) ?_).trans ?_
  · intro V _ hv
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hv
  rw [μ.mean_count F P]
  exact (sum_le_sum bad).trans (by rw [sum_const,nsmul_eq_mul]; ring_nf; exact le_rfl)

theorem true_bound (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (hu : (fixed u).card = m) (single : Single μ w c u N (window n m) score x) :
    (μ.independent μ).prob (fun p =>
      ¬ pass C w a c u N (window n m) (quota n m) score x (c.val x) p) ≤ 34/1000 := by
  classical
  obtain ⟨Q,hq,single⟩ := single
  let T := Babai.Alt.segment w x (window n m)
  have ht : T.card = window n m := segment_card hx
  let K (W : A n) := hits T (fixed u) 1 W⁻¹
  let h := quota n m
  let low (W : A n) := (K W).card < 4*h+16
  have hlo : μ.prob low ≤ 1/100 := by
    have hn := sc.room
    have size : 1000000 ≤ n := by
      exact_mod_cast (show (1000000:ℝ) ≤ n by linarith only [hn.huge])
    have e : 10000 ≤ (T.card:ℝ) * (fixed u).card / n := by
      rw [ht,hu]
      exact sc.expectation
    refine le_trans (μ.prob_mono ?_) ((Spread.inverse law).few_hits
      (by have := hn.start_low; omega) (by positivity) le_rfl size 1 e)
    intro W _ hw
    rw [ht,hu]
    exact (Nat.cast_le.mpr (le_of_lt hw)).trans (enough sc)
  have hw : μ.prob (fun W => ¬ Q W ∨ low W) ≤ 1/100 + 1/100 :=
    (μ.split_le (fun _ _ e => e)).trans (add_le_add hq hlo)
  rw [show (34:ℝ)/1000 = (1/100 + 1/100) + (4/1000 + 1/100) by norm_num]
  refine μ.conditional μ (by norm_num) hw ?_
  intro W hW high
  obtain ⟨hq,hk⟩ := not_or.mp high
  obtain ⟨F,hF,card⟩ := exists_subset_card_eq (show 4*h+16 ≤ (K W).card from not_lt.mp hk)
  have sub : F ⊆ T := hF.trans (filter_subset _ _)
  have fix (z) (hz : z ∈ F) : (signal u W).val z = z :=
    signal_fixed.mpr (mem_filter.mp (hF hz)).2
  let P (z : Fin n) (V : A n) := ¬ Good w c (signal u W) N (window n m) score z V
  have bad (z) (hz : z ∈ F) : μ.prob (P z) ≤ 1/1000 :=
    single W hW (not_not.mp hq) z (sub hz) (fix z hz)
  have hf : (F.card : ℝ) ≤ rate n m := by
    rw [card]
    exact (enough sc).trans (by have h' : 10000 ≤ rate n m := sc.expectation; linarith)
  refine (μ.split_le ?_).trans (add_le_add (markov_rows (by omega) P bad)
    (collision sc law classes c hf))
  intro V _ fail
  by_contra! e
  let E := F.filter fun z => ¬ P z V
  have count := card_filter_add_card_filter_not (s := F) (p := fun z => P z V)
  have big : 3*h+12 ≤ E.card := by unfold E; omega
  exact fail (good_pass comm ha hc sub fix (filter_subset _ _) big
    (fun z hz => not_not.mp (mem_filter.mp hz).2) e.2)

end Six.CycleTrue
end
end

section
/- Six/CycleProof.lean -/
/-!
# The remaining first-test estimates and their consequence

Paper.tex, lines 47–215. This module isolates the one-row and joint
score bounds for the first reading. All the events below involve
the actual permutations and the two independent opening masks.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder Equiv
open Diameter250 Diameter250.Faster
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleMasks Six.CycleWrong Six.CycleTrue
namespace Six.CycleProof

variable {n m N score a b : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w : A n} {S : Finset (A n)} {r s t R ρ : ℝ}

def density (w : A n) (N : ℕ) : ℝ := by
  classical
  exact ((univ.filter (fun p : Fin n × Fin n => CycleRead.matched w.val N p.1 p.2)).card : ℝ) /
    (n:ℝ)^2

def thresholdScore (w : A n) (N m : ℕ) : ℕ :=
  ⌈(window n m:ℝ) * density w N + CycleTrue.rate n m / 2⌉₊

def Coverage (w : A n) (N m : ℕ) : Prop :=
  log (n:ℝ) ^ (1/3:ℝ) * ((n:ℝ) -
    ((univ.filter fun x => window n m < period w x ∧ period w x ≤ N).card : ℝ)) ≤
    21000000 * n

/-- The two estimates still required for the first image in the reading
argument. Single bounds a score loss on a fixed row for a typical W.
Joint bounds the simultaneous score event on distinct cycle pairs after W. -/
structure Estimates (μ : Babai.Law B) (w : A n) (N m score : ℕ) : Prop where
  single : ∀ c : A n, c*w = w*c → ∀ u : A n, (fixed u).card = m →
    ∀ x, window n m < period w x → period w x ≤ N →
      Single μ w c u N (window n m) score x
  joint : ∀ c d : A n, c*w = w*c → d*w = w*d →
    ∀ x, window n m < period w x → period w x ≤ N → d.val x ≠ c.val x →
      Joint μ w c d N (window n m) (quota n m) score x

def ScoreEstimates (n : ℕ) : Prop :=
  ∀ {B : Finset (A n)} {μ : Babai.Law B}, Opening μ →
    ∀ {m N : ℕ}, Scale n m → ∀ w : A n, Coverage w N m →
      (∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) →
      Estimates μ w N m (thresholdScore w N m)

theorem first (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (comm : ∀ v ∈ C, v*w = w*v) (est : Estimates μ w N m score) :
    First μ C w m N (quota n m) score := by
  intro f hf c hc v hv x hx hx'
  have good := CycleTrue.true_bound sc law hx.le comm hf hc classes hv
    (est.single c (comm _ hc) v hv x hx hx')
  have bad := CycleWrong.false_bound (score := score) (h := quota n m) sc law hx.le comm hf hc
    (fun d hd he => est.joint c d (comm _ hc) (comm _ hd) x hx hx' he) v
  let P (y : Fin n) (p : A n × A n) := pass C w f c v N (window n m) (quota n m) score x y p
  let E (p : A n × A n) := ∀ y, P y p ↔ y = c.val x
  have fail : (μ.independent μ).prob (fun p => ¬ E p) ≤ 34/1000 + 101/10000 := by
    refine ((μ.independent μ).split_le ?_).trans (add_le_add good bad)
    intro p _ h
    by_contra! h'
    apply h
    intro y
    constructor
    · exact fun h => by_contra fun e => h'.2 y e h
    rintro rfl
    exact h'.1
  rw [Law.complement] at fail
  change 19/20 ≤ (μ.independent μ).prob E
  linarith only [fail]

/-- Keep the full quantitative loss bound for use with the scores. -/
theorem filter_with_coverage (hn : Room n) (pr : CycleStart.Prepared S u r ρ a b m) :
    ∃ c, CycleStart.Prepared S u r ρ a c m ∧ Coverage (u^c) (n/c) m := by
  have hf : CycleFilter.FixedBound u.val m := by
    intro i hi hin
    rw [Fintype.card_fin] at hin
    rw [CycleStart.fixedLetters_eq]
    exact pr.fixed_le i hi hin
  obtain ⟨c,hc,ht,cost,length,mark,cls,e⟩ := interval u.val (Fintype.card_fin n)
    pr.setup.size (by linarith only [hn.long]) hf pr.limit
  have cov : Coverage (u^c) (n/c) m := e
  let G := univ.filter fun x => window n m < period (u^c) x ∧ period (u^c) x ≤ n/c
  have low : 210000000 ≤ (log (n:ℝ))^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) hn.plus.le (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith only [hn.long]
  have sub : G.card ≤ n := by simpa using card_le_univ G
  have bnd := mul_le_mul_of_nonneg_right low
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr sub))
  change log (n:ℝ) ^ (1/3:ℝ) * ((n:ℝ) - G.card) ≤ _ at e
  have good : 9 * n ≤ 10 * G.card := by
    exact_mod_cast (show 9 * (n:ℝ) ≤ 10 * G.card by linarith only [bnd,e])
  exact ⟨c,⟨⟨pr.setup.size,pr.setup.rad,pr.setup.cap,pr.setup.gap,pr.setup.power,mark⟩,
    pr.index_pos,pr.index_le,pr.witness,pr.fixed_le,pr.lower,pr.limit,hc,ht,cost,length,cls,good⟩,cov⟩

theorem tests (hn : Room n) (pr : CycleStart.Prepared S u r ρ a b m)
    (base : Level S r (start n)) (cov : Coverage (u^b) (n/b) m) (est : ScoreEstimates n) :
    CycleLong.Tests S u r a b m := by
  obtain ⟨μ,law⟩ := opening hn base
  have sc : Scale n m := ⟨hn,pr.lower,pr.limit⟩
  have ht (s t : ℝ) : CycleLong.TestsAt S u r s t a b m := by
    have prob := est law sc (u^b) cov pr.classes
    exact ⟨_,_,_,_,reading pr hn law (first sc law pr.classes
      (fun _ hd => (mem_commuters.mp hd).2) prob)⟩
  exact ⟨fun _ _ => ht _ _,fun _ _ _ => ht _ _⟩

/-- The forecast used at the promotion radius, conditionally on the two
remaining finite score estimates. -/
theorem forecast (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hR : 0 ≤ R) (hr : (n:ℝ) * R ≤ r) (hu : u ∈ ball S R)
    (ho : n ^ 3 < orderOf u) (est : ScoreEstimates n)
    (base : Level S r (start n)) (sep : Tight S (14*stage r 219)) (cost : Calm S r) :
    ∃ d, Peak u d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour u d).card ∧
      Nonempty (Forecast13 (ball S r) (colour u d) (exp (4855/10000 * volume S r))
        ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) := by
  have hr0 := (mul_nonneg (Nat.cast_nonneg n) hR).trans hr
  have le : r ≤ 14*stage r 219 := (by linarith : r ≤ 100*r).trans (stage_local hr0)
  have hρ : (804:ℝ)/1000 ≤ 808/1000 := by norm_num
  obtain ⟨a,b,m,pr⟩ := CycleStart.prepare_of_order hn hρ hR hr hu ho (sep.mono le)
  obtain ⟨c,pc,cov⟩ := filter_with_coverage hn pr
  exact CycleBridge.forecast_of_tests hn large hρ pc (tests hn pc base cov est)
    base.size (CycleStart.tight_at sep) cost

end Six.CycleProof
end
end

section
/- Six/CycleConcentration.lean -/
/-! Moment estimates used twice in paper.tex, lines 128–139. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleMasks Six.CycleWrong
open Six.CycleProof
namespace Six.CycleConcentration

variable {n m N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}

theorem small_error (hn : Room n) : (n:ℝ)⁻¹ ≤ 1/1000000000000000 := by
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn.huge])

theorem falling (hn : Room n) {j : ℕ} (hj : j ≤ 4) :
    (1+(n:ℝ)⁻¹)*(n.descFactorial j:ℝ)⁻¹ ≤ (1+1/100000000000)/(n:ℝ)^j := by
  have np := hn.pos
  let r := (999999999999999:ℝ)/1000000000000000
  have hr : 0 < r := by norm_num [r]
  have low : r*(n:ℝ) ≤ ((n + 1 - j:ℕ):ℝ) := by
    rw [Nat.cast_sub (by have := hn.size; omega), Nat.cast_add, Nat.cast_one]
    unfold r
    have j4 : (j:ℝ) ≤ 4 := by exact_mod_cast hj
    linarith only [hn.huge,j4]
  have den : r^j*(n:ℝ)^j ≤ (n.descFactorial j:ℝ) := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (by positivity) low _).trans (by
      exact_mod_cast Nat.pow_sub_le_descFactorial n j)
  have pos : 0 < (n.descFactorial j:ℝ) := lt_of_lt_of_le (by positivity) den
  have e : 1 + (n:ℝ)⁻¹ ≤ (1 + 1/100000000000) * r^j := by
    have rr : r^4 ≤ r^j := pow_le_pow_of_le_one hr.le (by norm_num [r]) hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rr (by norm_num))
    unfold r
    linarith only [small_error hn]
  rw [←div_eq_mul_inv, div_le_div_iff₀ pos (by positivity)]
  exact (mul_le_mul_of_nonneg_right e (by positivity)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left den (by norm_num)))

/-- A common lower-tail estimate, also applying when the comparison value a is
small relative to the scale M. The coefficient 3 covers adjacent arrows. -/
theorem tail {G : Type*} {B : Finset G} (μ : Babai.Law B) (f : G → ℝ)
    {a M : ℝ} (large : 10^13 ≤ M) (ha : 0 ≤ a) (ham : a ≤ M)
    (hf : ∀ v ∈ B, 0 ≤ f v)
    (lo : a - M / 100000000000 ≤ μ.mean f)
    (hi : μ.mean (fun v => f v ^ 2) ≤ 3*μ.mean f + (1+1/100000000000)*a^2) :
    μ.prob (fun v => f v < a-M/10) ≤ 1/100000000 := by
  by_cases h : a ≤ M/10
  · apply μ.cap
    intro v hv
    rw [bit_no (not_lt.mpr ((sub_nonpos.mpr h).trans (hf v hv)))]
    norm_num
  have mp : 0 < M := by linarith only [large]
  have b : (M/10)^2 * μ.prob (fun v => f v < a-M/10) ≤ μ.mean (fun v => (f v-a)^2) := by
    apply μ.markov (fun _ _ => sq_nonneg _)
    intro v _ hv
    rw [←neg_sq (f v - a)]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hv]) _
  rw [μ.deviation] at b
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (M/10)^2)
  have bound := mul_le_mul_of_nonneg_left lo (by linarith only [h,large] : 0 ≤ 2*a-3)
  linarith only [b,hi,bound,mul_le_mul_of_nonneg_right ham mp.le,
    pow_le_pow_left₀ ha ham 2,ham,mul_le_mul_of_nonneg_right large mp.le,mp]

theorem large_m (sc : Scale n m) : (10:ℝ)^16 ≤ m :=
  (Real.le_sqrt_of_sq_le (by linarith only [sc.room.huge] :
    ((10:ℝ)^16)^2 ≤ n)).trans sc.root

theorem large_rate (sc : Scale n m) : 10^16 ≤ CycleTrue.rate n m := by
  have hl : 10^16 ≤ log (n:ℝ) ^ (2/3:ℝ) := by
    have a := rpow_le_rpow (by norm_num : 0 ≤ (10:ℝ)^60) sc.room.long
      (by norm_num : 0 ≤ (2:ℝ)/3)
    rw [←rpow_natCast_mul (by norm_num)] at a
    norm_num at a
    linarith only [a]
  refine hl.trans ((le_div_iff₀ sc.room.pos).mpr ?_)
  exact (div_le_iff₀ sc.mp).mp (Nat.le_ceil _)

def eligible (w : A n) (T N : ℕ) :=
  univ.filter fun y => T < period w y ∧ period w y ≤ N

theorem eligible_large (hn : Room n) (cov : Coverage w N m) :
    (1 - 1/1000000000000) * (n:ℝ) ≤ (eligible w (window n m) N).card := by
  let G := eligible w (window n m) N
  have low : (10:ℝ)^20 ≤ (log (n:ℝ))^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) hn.plus.le (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,←pow_mul]
    exact hn.long
  have sub : G.card ≤ n := by simpa using card_le_univ G
  have bnd := mul_le_mul_of_nonneg_right low
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr sub))
  change log (n:ℝ) ^ (1/3:ℝ) * ((n:ℝ) - G.card) ≤ _ at cov
  change _ ≤ (G.card:ℝ)
  linarith only [bnd,cov,hn.pos]

def relation (w : A n) (N : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun p => CycleRead.matched w.val N p.1 p.2

@[simp] theorem mem_relation (w : A n) (N : ℕ) (x y : Fin n) :
    (x,y) ∈ relation w N ↔ period w x = period w y ∧ period w x ≤ N := by
  classical
  simp only [relation,mem_filter,mem_univ,true_and]
  rfl

theorem relation_le (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) :
    (relation w N).card ≤ n*m := by
  let f (x : Fin n) := if period w x ≤ N then {x} ×ˢ colour w (period w x) else ∅
  have sub : relation w N ⊆ univ.biUnion f := by
    rintro ⟨x,y⟩ h
    obtain ⟨eq,le⟩ := (mem_relation w N x y).mp h
    exact mem_biUnion.mpr ⟨x,mem_univ _,by
      rw [show f x = _ from ite_eq_left le]
      exact mem_product.mpr ⟨mem_singleton_self _, mem_colour.mpr eq.symm⟩⟩
  apply le_trans (b := (univ : Finset (Fin n)).card * m) _ (by simp)
  refine (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro x _
  unfold f
  split
  · rw [card_product,card_singleton,one_mul]
    exact classes _ (period_pos _ _) ‹_›
  simp

end Six.CycleConcentration
end
end

section
/- Six/CycleShort.lean -/
/-! Shorter power interval for training, paper.tex lines 3000–3171. -/
noncomputable section
open Real Finset Equiv Babai Babai.Alt Diameter250
open Six.CycleInterval Six.CycleStart Six.CycleProof Six.CycleConcentration
namespace Six.CycleShort
variable {n D : ℕ} {u : A n}

theorem interval (hn : Room n) (lo : (n:ℝ)^(55/100:ℝ) ≤ D) (_top : D ≤ n)
    (small : ∀ x, (period u x:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ))
    (fix : ∀ i : ℕ, 0 < i → i ≤ D → ((fixed (u^i)).card:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ)) :
    ∃ a b m : ℕ, 0 < a ∧ a ≤ D ∧ (fixed (u^a)).card=m ∧ n ≤ m^2 ∧
      (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ) ∧ 0 < b ∧ b ≤ D ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark ((u^b).val) p).card) ∧
      (∀ i, 0 < i → i ≤ D/b → (colour (u^b) i).card ≤ m) ∧
      Coverage (u^b) (D/b) m ∧ 9*n ≤ 10*(eligible (u^b) (window n m) (D/b)).card := by
  have dp : 1 ≤ D := Nat.one_le_cast.mp
    ((one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 55/100)).trans lo)
  obtain ⟨a,ha,top⟩ := exists_max_image (Icc 1 D) (fun i => (fixed (u^i)).card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,dp⟩⟩
  obtain ⟨pa,da⟩ := mem_Icc.mp ha
  let m := (fixed (u^a)).card
  have mp : (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ) := fix _ pa da
  have hfix : CycleShortFilter.Limit u.val m D := by
    constructor
    · intro x
      exact Nat.cast_le.mp ((small x).trans
        ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans lo))
    intro i hi e
    rw [fixedLetters_eq]
    exact top i (mem_Icc.mpr ⟨hi,e⟩)
  have sq : n ≤ m^2 := by simpa using hfix.square
  obtain ⟨b,hb,_,_,span,mark,cls,cov⟩ :=
    CycleShortBudget.interval u.val (Fintype.card_fin n) (by have := hn.size; omega)
      (by linarith only [hn.long]) hfix lo mp
  have cov' : Coverage (u^b) (D/b) m := cov
  have span' : 1 ≤ (window n m:ℝ) := by
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := hn.size; by_contra! h; simp [show m=0 by omega] at sq; omega)
    have np := hn.pos
    have lp := hn.plus
    exact Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have db : b ≤ D := Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) span').trans
    (span.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans lo)))
  refine ⟨a,b,m,pa,da,rfl,sq,mp,hb,db,?_,cls,cov',?_⟩
  · simpa only [Subgroup.coe_pow] using mark
  exact_mod_cast (show 9*(n:ℝ) ≤ 10*(eligible (u^b) (window n m) (D/b)).card by
    linarith only [eligible_large hn cov',hn.pos])

end Six.CycleShort
end
end
