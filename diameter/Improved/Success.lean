import Improved.Partial
import Improved.Packets
import Quantitative.Periods

/-!
# Two independent guesses

Keeping a small positive fraction of correct labels is enough.
At a given letter the chance of success twice is the square of
the one-test chance. We use the tangent line to this square at 3/20.
-/
open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Decoder.Two
open Classical
variable {n u m d K k q i : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}


lemma some_labels {G I : Type*} {C : Finset G} (ν : Law C) (f : Finset I)
    (hf : f.Nonempty) (P : I → G → Prop)
    [∀ v, DecidablePred (fun i => P i v)]
    (h : ∑ x ∈ f, ν.prob (fun v => ¬P x v) ≤ 79/80 * (f.card:ℝ)) :
    1/256 ≤ ν.prob (fun v => f.card ≤ 256*(f.filter fun x => P x v).card) := by
  let Q (v : G) := f.card ≤ 256*(f.filter fun x => P x v).card
  have bound : 255/256 * (f.card:ℝ) * ν.prob (fun v => ¬Q v) ≤ 79/80 * (f.card:ℝ) := by
    have c := ν.mean_count f (fun x v => ¬P x v)
    refine le_trans (ν.markov (fun _ _ => by positivity) ?_) (c.le.trans h)
    intro v _ hv
    have count := card_filter_add_card_filter_not (s:=f) (p:=fun x => P x v)
    unfold Q at hv
    have u : 255*f.card ≤ (f.filter fun x => ¬P x v).card * 256 := by omega
    have w : 255*(f.card:ℝ) ≤ ((f.filter fun x => ¬P x v).card:ℝ)*256 := by exact_mod_cast u
    linarith only [w]
  rw [ν.complement] at bound
  have fp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hf)
  change 1/256 ≤ ν.prob Q
  apply le_of_mul_le_mul_right _ fp
  linarith only [bound,fp]

variable (h : Trained hb hf l W t)
include h in
lemma two_attempts (c : t ≤ 85/100) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤
      391/400 * ((colour g d).card:ℝ) := by
  let ν := Law.uniform (can_draw hb hf u)
  let e (x : Fin n) := ν.prob (fun v => ¬allows g l v x x)
  have ps (x : Fin n) (_ : x ∈ colour g d) :
      (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤ 289/400 + 3/10*e x := by
    unfold e ν
    rw [Law.complement,probability,Law.complement]
    nlinarith only [sq_nonneg ((Law.uniform (can_draw hb hf u)).prob (fun v =>
      allows g l v x x) - 3/20)]
  refine (sum_le_sum ps).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have z : ∑ x ∈ colour g d, e x ≤ (colour g d).card * t := h.misses
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
theorem partial_often (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 85/100) :
    1/256 ≤ (run hb hf u 2).prob
      (fun v => (colour g d).card ≤ 256*(certified g (colour g d) l U v).card) := by
  apply some_labels _ _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := run hb hf u 2
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (two_attempts h c) (deleted h p hw hU room)).trans (by linarith)


/-- The examples are read using the inverse of the training word. It
remains in the same ball, so we need the list bound only at radius r. -/
private lemma training_same (μ : Law (ball S r ×ˢ pool F u)) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J) :
    μ.given outcome Prod.snd ≤ log J := by
  apply μ.given_size _ _ (fun D => listImages S r D F) _ hp (fun _ _ => hJ _)
  intro v hv
  obtain ⟨hb,hp⟩ := mem_product.mp hv
  refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1⁻¹,(mem_ball_inv hb),?_⟩,pool_mem.mp hp⟩
  exact funext fun i => v.1.val.symm_apply_apply (v.2 i)

private theorem learn_same (hb : (ball S r).Nonempty) (hf : F.Nonempty)
    (hu : 1 ≤ u) (hw : 1 < W) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t) :
    ∃ l : Look n u, Trained hb hf l W t := by
  let μ := Law.uniform (hb.product (pool_ready hf u))
  obtain ⟨x,_⟩ := id hf
  obtain ⟨i,hi⟩ := cheap μ x hu
  have hF : ∀ v ∈ ball S r ×ˢ pool F u, coord i v ∈ F :=
    fun _ hv => pool_mem.mp (mem_product.mp hv).2 i
  refine ⟨lookup μ x i W,fun _ _ _ => μ.likely_size _ _ hF (zero_lt_one.trans hw) _,?_⟩
  let miss (z : Sample n u) := coord i z ∉ μ.likely (side x i) (coord i) F W (side x i z)
  refine le_trans (b:=μ.prob miss) (le_of_eq ?_) ?_
  · rw [Law.prob,← Law.fresh hb hf i (fun v => bit (miss v))]
    refine μ.congr fun v _ => (Law.uniform hf).congr fun y _ => ?_
    exact congrArg bit (propext (not_congr (actual μ x i W v y)))
  have a := (mul_le_mul_of_nonneg_left (μ.likely_loss (side x i) _ hF (W:=W))
    (Nat.cast_nonneg (α:=ℝ) u)).trans (hi.trans ((training_same μ hp hJ).trans cost))
  rw [← mul_assoc] at a
  exact le_of_mul_le_mul_left a (mul_pos (Nat.cast_pos.mpr hu) (log_pos hw))


theorem make_partial (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g (n^2))
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hu : 1 ≤ u) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t)
    (miss : t ≤ 85/100)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log (colour g d).card)) + 40*(η*q)*log n ≤ θ*volume S r) :
    Nonempty (PartialForecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) (U)) := by
  obtain ⟨l,h⟩ := learn_same hb p.positive hu (by linarith : 1 < W) hp hJ cost
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (can_draw hb p.positive u) 2,
    certified g (colour g d) l U, encode g, fun _ => truncate g l U,
    fun _ _ => filter_subset _ _, partial_often h p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price_tickets hr powers hv (exp_pos _).le hJ
      (log_tickets (p.pos.trans_le p.top) (Nat.cast_pos.mpr (card_pos.mpr p.positive)) hp pay),
    fun _ _ a _ => truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => correct _ _ _ _ _ hx⟩⟩

end Babai.Alt.Decoder.Two
