import Thirteen.Insertion
import Thirteen.Forecast
import Improved.Success

/-!
# Two independent tests at a higher miss probability

Adapted from Sean Eberhard's Improved.Success and Quantitative.Periods.
At each letter use the tangent to the square of the success probability
at 3/100. Before joining the two records, express the cost of each
record relative to the size of the ball.
-/
open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Decoder.Two
open Classical
variable {n u m d K k q i : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}


private lemma some_labels13 {G I : Type*} {C : Finset G} (ν : Law C) (f : Finset I)
    (hf : f.Nonempty) (P : I → G → Prop)
    [∀ v, DecidablePred (fun i => P i v)]
    (h : ∑ x ∈ f, ν.prob (fun v => ¬P x v) ≤ 12489/12500 * (f.card:ℝ)) :
    1/4096 ≤ ν.prob (fun v => f.card ≤ 4096*(f.filter fun x => P x v).card) := by
  let Q (v : G) := f.card ≤ 4096*(f.filter fun x => P x v).card
  have bound : 4095/4096 * (f.card:ℝ) * ν.prob (fun v => ¬Q v) ≤ 12489/12500 * (f.card:ℝ) := by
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
private lemma two_attempts13 (c : t ≤ 97/100) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤
      9991/10000 * ((colour g d).card:ℝ) := by
  let ν := Law.uniform (can_draw hb hf u)
  let e (x : Fin n) := ν.prob (fun v => ¬allows g l v x x)
  have ps (x : Fin n) (_ : x ∈ colour g d) :
      (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤ 9409/10000 + 6/100*e x := by
    unfold e ν
    rw [Law.complement,probability,Law.complement]
    nlinarith only [sq_nonneg ((Law.uniform (can_draw hb hf u)).prob (fun v =>
      allows g l v x x) - 3/100)]
  refine (sum_le_sum ps).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have z : ∑ x ∈ colour g d, e x ≤ (colour g d).card * t := h.misses
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private lemma deleted13 (p : Peak g d) (hw : 300 ≤ W) (hp : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => U < (options g l v x).card) ≤
      (colour g d).card / 50000 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (run hb hf u 2).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((pairs h p wp).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private theorem partial_often13 (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 97/100) :
    1/4096 ≤ (run hb hf u 2).prob
      (fun v => (colour g d).card ≤ 4096*(certified g (colour g d) l U v).card) := by
  apply some_labels13 _ _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := run hb hf u 2
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (two_attempts13 h c) (deleted13 h p hw hU room)).trans (by linarith)


theorem make13 (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g (n^2))
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (hJnext : ∀ D : Block n (u+1), ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t)
    (miss : t ≤ 97/100)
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
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (can_draw hb p.positive u) 2,
    certified g (colour g d) l U, encode g, fun _ => truncate g l U,
    fun _ _ => filter_subset _ _, partial_often13 h p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price_tickets hr powers hv
      (Nat.cast_nonneg _) hJ scaled,
    fun _ _ a _ => truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => correct _ _ _ _ _ hx⟩⟩

end Babai.Alt.Decoder.Two
