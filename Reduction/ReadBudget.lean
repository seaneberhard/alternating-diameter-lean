import Reduction.Prediction

/-!
Section 9. A fixed choice of the six training lists, powers and insertion
positions leaves seven uniform words. The training analysis instead fixes
the completed list and averages over its insertion position.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Decoder

variable {n k t u : ℕ} {E Δ L c ω r : ℝ} {S : Finset (A n)}

def trainingLength (E L : ℝ) : ℕ := ⌊E/(100*L)⌋₊

structure TrainingBudget (k : ℕ) (E Δ L c ω : ℝ) : Prop where
  scale : 1 ≤ L
  level : 1 ≤ k
  rate : 0 < ω
  small : ω ≤ 1
  pos : 0 < c
  cheap : c ≤ ω/1000000
  lists : k*L ≤ 5*Δ
  slow : Δ ≤ c*E

namespace TrainingBudget
variable (h : TrainingBudget k E Δ L c ω)
include h

lemma one : 1 ≤ k*L := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr h.level) h.scale

lemma energy_pos : 0 < E := by
  have p : 0 < c*E := by linarith only [h.one,h.lists,h.slow]
  exact pos_of_mul_pos_right p h.pos.le

/-- Both sides of the floor are needed, for different parts of the proof. -/
lemma lengths :
    (trainingLength E L:ℝ) * (100*L) ≤ E ∧
    E < ((trainingLength E L:ℝ)+1) * (100*L) := by
  have p : 0 < 100*L := by linarith only [h.scale]
  exact ⟨(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg h.energy_pos.le p.le)),
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)⟩

lemma six :
    -E + 6*((trainingLength E L:ℝ)*L+Δ) ≤ -E/2 := by
  have hc : c ≤ 1/1000000 := by linarith only [h.small,h.cheap]
  linarith only [h.slow,h.lengths.1,h.energy_pos,mul_le_mul_of_nonneg_right hc h.energy_pos.le]

lemma misses :
    6*(2*Δ+log 2)/(ω*L*((trainingLength E L:ℝ)+1)) < 1/100 := by
  have lp : 0 < L := by linarith only [h.scale]
  have op := h.rate
  apply (div_lt_iff₀ (by positivity : 0 < ω*L*((trainingLength E L:ℝ)+1))).mpr
  linarith only [log_two_le,h.one,h.lists,h.slow,
    mul_le_mul_of_nonneg_right h.cheap h.energy_pos.le,
    mul_lt_mul_of_pos_left h.lengths.2 op,mul_pos op h.energy_pos]

end TrainingBudget

/-- Number of candidates agreeing on the first i entries of the true list.
Repetitions are permitted. -/
def leftCount (C : Finset (Block n u)) (w : Block n u) (i : ℕ) : ℝ :=
  (C.filter fun z => ∀ j : Fin u, j.val < i → z j = w j).card

/-- Failure of the frequency test on the true answer at the next entry. -/
def failsAt (C : Finset (Block n u)) (w : Block n u) (W : ℝ) (i : ℕ) : Prop :=
  W * leftCount C w (i+1) < leftCount C w i

theorem training_loss {C : Finset (Block n u)} {w : Block n u}
    (hw : w ∈ C) {W : ℝ} (hW : 0 < W) :
    ((range u).filter (failsAt C w W)).card * log W ≤ log (C.card:ℝ) := by
  let f := leftCount C w
  have unit (i : ℕ) : 1 ≤ f i := Nat.one_le_cast.mpr
    (card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, fun _ _ => rfl⟩⟩)
  have pos (i : ℕ) : 0 < f i := zero_lt_one.trans_le (unit i)
  have mono (i : ℕ) : f (i+1) ≤ f i := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,fun j hj => h j (by omega)⟩
  have step (i : ℕ) :
      bit (failsAt C w W i) * log W ≤ log (f i) - log (f (i+1)) := by
    by_cases a : failsAt C w W i
    · rw [bit_yes a,one_mul,le_sub_iff_add_le,← log_mul hW.ne' (pos _).ne']
      exact Real.log_le_log (mul_pos hW (pos _)) (le_of_lt a)
    rw [bit_no a,zero_mul]
    exact sub_nonneg.mpr (Real.log_le_log (pos _) (mono i))
  have s := sum_le_sum (s:=range u) (fun i _ => step i)
  rw [← sum_mul,bit_sum _ (failsAt C w W),sum_range_sub' (fun i => log (f i))] at s
  have z : f 0 = (C.card:ℝ) := by simp [f,leftCount]
  rw [z] at s
  exact s.trans (sub_le_self _ (log_nonneg (unit _)))

/-- For any completed training list in F and Y in the original ball, three
times the fraction of bad insertion positions is below one percent. -/
theorem three_test_hit {F : Finset (Fin n)} (h : TrainingBudget k E Δ (log n) c ω)
    (hn : 1 ≤ n) (ht : t = trainingLength E (log n))
    (few : ∀ T : Block n (t+1), ((listImages S r T F).card:ℝ) ≤ 2 * exp (2*Δ))
    (w : Block n (t+1)) (hw : ∀ i, w i ∈ F) (Y : A n) (hy : Y ∈ ball S r) :
    let C := listImages S r (Y • w) F
    3 * (((range (t+1)).filter (failsAt C w ((n:ℝ)^(ω/2)))).card:ℝ) /
      ((t:ℝ)+1) < 1/100 := by
  intro C
  have wc : w ∈ C := mem_filter.mpr ⟨mem_reachable.mpr
    ⟨Y⁻¹, mem_ball_inv hy, inv_smul_smul Y w⟩,hw⟩
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have loss := (training_loss wc (by positivity : 0 < (n:ℝ)^(ω/2))).trans
    (Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨w,wc⟩)) (few _))
  rw [log_rpow np,log_mul (by norm_num) (by positivity),log_exp] at loss
  have cost := h.misses
  rw [← ht] at cost
  have lp : 0 < log (n:ℝ) := zero_lt_one.trans_le h.scale
  have op := h.rate
  rw [div_lt_iff₀ (by positivity)] at cost ⊢
  apply lt_of_mul_lt_mul_left _ (mul_pos op lp).le
  linarith only [loss,cost]

/-- The exact charge in the two records combined, before summing over fibres. -/
theorem six_test_exponent (h : TrainingBudget k (volume S r)
    (volume S (36*r) - volume S r) (log n) c ω) (hr : 0 ≤ r) (hn : 1 ≤ n)
    (ht : t = trainingLength (volume S r) (log n)) :
    (((n:ℝ)^t * ((ball S (4*r)).card:ℝ))^6) / ((ball S r).card:ℝ)^7 ≤
      exp (-volume S r/2) := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have p : 0 < ((ball S r).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have q : 0 < ((ball S (4*r)).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have cost := h.six
  rw [← ht] at cost
  have hi : volume S (4*r) ≤ volume S (36*r) :=
    volume_le (ball_mono (by linarith only [hr]))
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp]
  unfold volume at *
  push_cast
  linarith only [hi,cost]

/-- A second way to read the same budget, for the existing leave-one-out
decoder. Even t entries, without the inserted one, suffice. -/
theorem decoder_cost (h : TrainingBudget k E Δ (log n) c ω) (hn : 1 ≤ n)
    (ht : t = trainingLength E (log n)) :
    1 ≤ t ∧ 1 < (n:ℝ)^(ω/2) ∧
    log (2 * exp (2*Δ)) ≤ (t:ℝ) * log ((n:ℝ)^(ω/2)) * (1/320) := by
  have lp : 0 < log (n:ℝ) := zero_lt_one.trans_le h.scale
  have op := h.rate
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have small := mul_le_mul_of_nonneg_right h.cheap h.energy_pos.le
  have hi := h.lengths.2
  rw [← ht] at hi
  have lc : 200000*log (n:ℝ) ≤ E := by
    have low := le_mul_of_one_le_left lp.le (Nat.one_le_cast (α:=ℝ) |>.mpr h.level)
    linarith only [h.lists,h.slow,small,low,mul_le_of_le_one_left h.energy_pos.le h.small]
  have room : E < 200*(t:ℝ)*log n := by linarith only [lc,hi,lp]
  have w : 0 < log ((n:ℝ)^(ω/2)) := by rw [log_rpow np]; positivity
  refine ⟨?_,?_,?_⟩
  · by_contra! a
    rw [show t = 0 by omega,Nat.cast_zero,mul_zero,zero_mul] at room
    exact h.energy_pos.not_gt room
  · rw [← log_lt_log_iff zero_lt_one (by positivity),log_one]
    exact w
  rw [log_mul (by norm_num) (by positivity),log_exp,log_rpow np]
  linarith only [log_two_le,h.one,h.lists,h.slow,small,mul_lt_mul_of_pos_left room op,
    mul_pos op h.energy_pos]

/-- Supply the Trained hypothesis used by the three-test pair bounds.
Only the list count on the original ball is required. -/
theorem trained_at_budget {F : Finset (Fin n)} (hb : (ball S r).Nonempty) (hf : F.Nonempty)
    (h : TrainingBudget k E Δ (log n) c ω) (hn : 1 ≤ n)
    (ht : t = trainingLength E (log n))
    (few : ∀ T : Block n t, ((listImages S r T F).card:ℝ) ≤ 2 * exp (2*Δ)) :
    ∃ l : Look n t, Trained hb hf l ((n:ℝ)^(ω/2)) (1/320) := by
  obtain ⟨hu,hw,cost⟩ := decoder_cost h hn ht
  let W := (n:ℝ)^(ω/2)
  let μ := Law.uniform (hb.product (pool_ready hf t))
  have budget : μ.given outcome Prod.snd ≤ log (2 * exp (2*Δ)) := by
    apply μ.given_size _ _ (fun T => listImages S r T F) _ (by positivity) (fun _ _ => few _)
    intro v hv
    obtain ⟨hy,hD⟩ := mem_product.mp hv
    refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1⁻¹,mem_ball_inv hy,?_⟩,pool_mem.mp hD⟩
    exact funext fun i => v.1.val.symm_apply_apply (v.2 i)
  obtain ⟨x,_⟩ := id hf
  obtain ⟨i,hi⟩ := cheap μ x hu
  have hF : ∀ v ∈ ball S r ×ˢ pool F t, coord i v ∈ F :=
    fun _ hv => pool_mem.mp (mem_product.mp hv).2 i
  refine ⟨lookup μ x i W,fun _ _ _ => μ.likely_size _ _ hF (zero_lt_one.trans hw) _,?_⟩
  let miss (z : Decoder.Sample n t) := coord i z ∉ μ.likely (side x i) (coord i) F W (side x i z)
  refine le_trans (b:=μ.prob miss) (le_of_eq ?_) ?_
  · rw [Law.prob,← Law.fresh hb hf i (fun v => bit (miss v))]
    refine μ.congr fun v _ => (Law.uniform hf).congr fun y _ => ?_
    exact congrArg bit (propext (not_congr (Decoder.actual μ x i W v y)))
  have a := (mul_le_mul_of_nonneg_left (μ.likely_loss (side x i) _ hF (W:=W))
    (Nat.cast_nonneg (α:=ℝ) t)).trans (hi.trans (budget.trans cost))
  rw [← mul_assoc] at a
  exact le_of_mul_le_mul_left a (mul_pos (Nat.cast_pos.mpr hu) (log_pos hw))

end Babai.Alt.Reading
end
