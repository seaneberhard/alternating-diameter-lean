import Quantitative.Schedule

/-!
# Summing the entropy deficit over the revealed labels

The increase in log(Dᵢ) − log(Dᵢ₊₁) pays for the deficit at label i+1.
The total penalty is at most (1081/200) γ E log(1/ε). With ε = δ/32
and γ = δ/(29 log(1/ε)) this is less than 6 ε E.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Scores
open Classical Nest Cube Joint Finish
variable {n k d m t i j u a b : ℕ}
  {p q N r s R ε δ γ E D L : ℝ}
  {S B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {I P : Finset (Fin n)} {x : Fin n}

def earned (δ E L : ℝ) (i : ℕ) :=
  i*L - (1081/200*progress δ*E)*(log E-log (E-i*L))

lemma shift_bound (h : 0 < D-L) (hd : 0 < D) :
    L/D ≤ log D - log (D-L) := by
  have v := log_le_sub_one_of_pos (div_pos h hd)
  rw [log_div h.ne' hd.ne',sub_div,div_self hd.ne'] at v
  linarith only [v]

lemma step_price (hp : 0 < E-(↑(i+1:ℕ):ℝ)*log (n:ℝ)) (ep : 0 < E)
    (dp : 0 < progress δ) :
    earned δ E (log (n:ℝ)) (i+1) ≤ earned δ E (log (n:ℝ)) i +
      bound n (testLevel (loss δ E (E-i*log (n:ℝ)))) := by
  let D := E-i*log (n:ℝ)
  have z : E-↑(i+1:ℕ)*log (n:ℝ) = D-log (n:ℝ) := by
    unfold D
    rw [Nat.cast_succ]
    ring
  rw [z] at hp
  have pp : 0 < D := by linarith only [hp,Real.log_natCast_nonneg n]
  have y := mul_le_mul_of_nonneg_left (shift_bound hp pp)
    (by positivity : 0 ≤ 1081/200*progress δ*E)
  have c : 1081/200*progress δ*E*(log (n:ℝ)/D) = 115/100 * loss δ E D * log (n:ℝ) := by
    unfold loss
    field_simp
    ring
  rw [c] at y
  unfold earned bound testLevel
  rw [z,Nat.cast_succ]
  unfold D at *
  linarith only [y]

namespace Budget
variable (h : Joint.Band n δ ε E)
include h

lemma target (f : FineSizes n t u ε E) :
    (1-7*ε)*E ≤ earned δ E (log (n:ℝ)) t := by
  have positive := mul_pos h.ep h.pos
  have c : ε*E ≤ E-t*log (n:ℝ) := by linarith only [f.hi]
  have z := Real.log_le_log positive c
  rw [log_mul h.ep.ne' h.pos.ne'] at z
  have y : log E-log (E-t*log (n:ℝ)) ≤ priceLog δ := by
    have eq : ε = δ/32 := h.price
    unfold priceLog
    rw [←eq]
    linarith only [z]
  unfold earned
  have dp := progress_pos h.positive h.bound
  have ep := h.pos
  linarith only [f.lo,positive,h.extra,
    mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1081/200*progress δ*E),
    congrArg (fun v => v*E) (progress_mul h.positive h.bound),
    congrArg (fun v => v*E) h.paid]

end Budget

section Recover
variable {μ₀ : Law (ball S r)} (h : Joint.Band n δ ε (volume S r)) (d0 : 1/10^7 ≤ δ)
    (law : μ₀.Mixes (Tuples n (start n)) (precision n (start n)))
    (hr : 0 ≤ r) (far : Far S r)
    (slow : volume S (4*r) ≤ (1+progress δ)*volume S r)
    (hc : (ball S r).Nonempty)
include h d0 law hr far slow

lemma per_position (hi : (i:ℝ)*log (n:ℝ) ≤ (1-ε)*volume S r) :
    control (Law.uniform hc) (i+1) (testLevel (loss δ (volume S r) (volume S r-i*log (n:ℝ)))) := by
  obtain ⟨lo,up⟩ := Budget.slack h i hi
  obtain ⟨a,e,c,s⟩ := Budget.sets h hi
  have p := Budget.bounds h d0 lo up
  refine forcing h.large p a e law hr far c s ?_ hc
  let m := batchSize (loss δ (volume S r) (volume S r-i*log (n:ℝ)))
  exact (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left slow
    (Nat.cast_nonneg (α:=ℝ) m)) _) _).trans (Budget.price h d0 lo up)

lemma total_information (hi : (I.card:ℝ)*log (n:ℝ) ≤ (1-ε)*volume S r) :
    earned δ (volume S r) (log (n:ℝ)) I.card ≤ (randomPerm n).mean
       (fun v => (Law.uniform hc).info (viewAt (rename v I))) := by
  induction I using Finset.induction_on with
  | empty => simp [earned,viewAt,rename,Law.seen_empty,Law.const]
  | @insert x I hx ih =>
    rw [card_insert_of_notMem hx] at hi ⊢
    have l := h.large.plus
    have before : (I.card:ℝ)*log (n:ℝ) ≤ (1-ε)*volume S r := by
      rw [Nat.cast_succ] at hi
      linarith only [hi,l]
    have ctrl := per_position h d0 law hr far slow hc before
    have hp := (mul_pos h.ep h.pos).trans_le (Budget.slack h (I.card+1) hi).1
    have small : I.card+1 < n := by
      apply Nat.cast_lt (α:=ℝ) |>.mp
      apply lt_of_mul_lt_mul_right _ l.le
      linarith only [hp,h.cap]
    have cost := ctrl.unknown h.large small (Nat.le_succ I.card) hx
    have d (v : Sym n) : (Law.uniform hc).info (viewAt (rename v (insert x I))) =
        (Law.uniform hc).info (viewAt (rename v I)) +
        (Law.uniform hc).given (viewAt (rename v I)) (atLabel (v x)) := by
      rw [rename,map_insert]
      exact (Law.uniform hc).info_insert atLabel _ _
    simp_rw [d]
    rw [Law.mean_add]
    exact (step_price hp h.pos (progress_pos h.positive h.bound)).trans (add_le_add (ih before) cost)

include hc in
theorem mean_width (f : FineSizes n t u ε (volume S r)) :
    (1-7*ε)*volume S r ≤ Cube.avg (layer (Fin n) t) (width (ball S r)) := by
  obtain ⟨I,hI⟩ := layer_ready ((h.above_cut f).le.trans (h.small_set f).le)
  have hi := layer_mem.mp hI
  refine (Budget.target h f).trans ?_
  have w := total_information (I:=I) h d0 law hr far slow hc (by rw [hi];exact f.hi)
  rw [←hi,←rename_mean I]
  exact w.trans (Law.mono _ (fun _ _ => info_width _ _))

end Recover

theorem entropy_gain (z : Joint.Band n δ ε (volume S r)) (d0 : 1/10^7 ≤ δ)
    (a : Blocks.Size n q) (hr : 0 ≤ r) (far : Far S (33*r))
    (level : Level S r (start n)) : (1+progress δ)*volume S r < volume S (297*r) := by
  by_contra! slow
  obtain ⟨_,μ,law⟩ := level
  have np := Nat.cast_pos.mp a.large.pos
  have e := (grow_mono S (by linarith : 4*r ≤ 297*r)).trans slow
  have g := Scores.mean_width z d0 law hr (far_short far hr) e ⟨1,one_ball _ _⟩ z.sizes
  obtain ⟨v,h⟩ := z.control z.sizes (γ:=progress δ) (by
    linarith only [progress_le z.positive z.bound,z.paid,z.ep])
  have b0 : 1 ≤ Joint.trials n := by
    have y : 1 ≤ Joint.depth n := Nat.one_le_cast (α:=ℝ) |>.mp
      (le_trans (by linarith only [a.large.L] : (1:ℝ) ≤ 3*log n) (Nat.le_ceil _))
    unfold Joint.trials
    omega
  obtain ⟨f,hf⟩ := Amplify.supply a hr (far_short far hr) h.upper law h.degree b0 h.higher h.space h.fewer
  have z := careful_fine h.indices h.degree law (by unfold tolerance;positivity) h.up f
  have b := (h.indices.ab.trans h.indices.bn).le
  obtain ⟨P,hP,wide,ok⟩ := choose_fine (Law.uniform (layer_ready b))
    (wide_fine (y:=75/10) (by norm_num) (by norm_num) b h.small h.pos g) z
  have c := layer_mem.mp hP
  have o := orbit a hr hf (above_ready (c.le.trans h.indices.ab.le) h.indices.bn.le)
    (by rw [c];linarith only [h.space,Nat.cast_le (α:=ℝ) |>.mpr h.indices.ab.le])
    (by rw [c];exact h.mass) ok
  have v := o.debt np (by positivity) far
  rw [c,show 9*(33*r) = 297*r by ring] at v
  apply h.margin.not_ge
  have rr : r ≤ 33*r := by linarith
  refine (grow_mono S rr).trans (v.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) _))
  linarith only [slow,wide.trans (width_shift S P rr)]


theorem increase (h : Joint.Zone n δ ε) (d0 : 1/10^7 ≤ δ) (hr : 0 ≤ r) (far : Far S (33*r))
    (lev : Level S r (start n)) (lower : (n:ℝ)^δ ≤ volume S r) :
    (1+progress δ)*volume S r < volume S (297*r) := by
  obtain ⟨q,a⟩ := Blocks.size_of_large h.large
  exact entropy_gain ⟨h,lower,(far_short far hr).cap h.large hr⟩ d0 a hr far lev

end Babai.Alt.Scores
