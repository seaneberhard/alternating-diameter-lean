import TrimRate

/-! Adapt the right-hand decoder of Improved.Uncrossed, Improved.Hits
and Improved.Decode to a freely chosen number of period classes. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.TrimDecode
open Diameter250.Code
variable {n t m q : ℕ} {w u : A n} {x : Fin n}
    {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
    {a b d : A n}

private lemma light_small_at (w : A n) (m H : ℕ) :
    (H:ℝ)*((light w (TrimRate.cap m H)).card:ℝ) ≤ (n:ℝ)*m := by
  have v := light_le w (TrimRate.cap m H)
  have z := Nat.mul_le_mul_left n (Nat.div_mul_le_self (1000000*m) H)
  change n * (TrimRate.cap m H * H) ≤ n*(1000000*m) at z
  exact_mod_cast (show H*(light w (TrimRate.cap m H)).card ≤ n*m by
    nlinarith only [Nat.mul_le_mul_right H v,z])

private lemma light_two_at {H : ℕ} (low : 2 ≤ H) (w : A n) (m : ℕ) :
    2*((light w (TrimRate.cap m H)).card:ℝ) ≤ (n:ℝ)*m :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast low) (Nat.cast_nonneg _)).trans
    (light_small_at w m H)

private lemma score_price_at (h : Trial n m t q) {H : ℕ}
    (low : 2 ≤ H) (rate : TrimRate.RateAt n m t q H) (w : A n) :
    ∃ a : ℝ, 0 ≤ a ∧ (t:ℝ)*(a*(light w (TrimRate.cap m H)).card/(99/100*(n:ℝ))^2) ≤
      log (1+a)*((6*q-108:ℕ):ℝ) - log m - 98/1000*log n := by
  obtain ⟨a,ap,pay⟩ := rate
  refine ⟨a,ap,?_⟩
  have np := h.room.pos
  have rp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ rp
  apply le_trans _ pay
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) np]
  have u := light_small_at w m H
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (t:ℝ)*n*a by positivity),
    show 0 ≤ (t:ℝ)*m*n^2*a by positivity]

private lemma light_bound_at (h : Draw μ m t q) {H : ℕ}
    (low : 2 ≤ H) (rate : TrimRate.RateAt n m t q H)
    (ht : T.card = t) (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 6*q-108 ≤ (outside T (light w (TrimRate.cap m H)) f g V).card) ≤
      1/(10000*(m:ℝ)*cost n) := by
  have np := h.trial.room.pos
  have mp := h.trial.mp
  have cp := cost_pos h.trial.room
  obtain ⟨a,ap,pay⟩ := score_price_at h.trial low rate w
  let R := light w (TrimRate.cap m H)
  let b : ℝ := a*R.card/(99/100*(n:ℝ))^2
  have bp : 0 ≤ b := by unfold b;positivity
  have ht' := score_mean (T:=T) h.spread (by positivity) (by omega : 2*(6*q-108) ≤ 12*q)
    np f g R (by have := h.trial.gap;omega) ap
  rw [ht] at ht'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1+a)^(6*q-108) by positivity)
  apply le_trans ht'
  change (1+(n:ℝ)⁻¹)*(1+b)^t ≤ (1+a)^(6*q-108)*(1/(10000*(m:ℝ)*cost n))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 10000*(m:ℝ)*cost n)]
  apply le_trans (b:=(20000*(m:ℝ)*cost n)*(1+b)^t)
  · linarith only [mul_le_mul_of_nonneg_right h.error_le
      (show 0 ≤ (m:ℝ)*cost n*(1+b)^t by positivity)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) cp.ne',log_mul (by norm_num) mp.ne',log_pow,log_pow]
  have z : log (1+b) ≤ b := by linarith only [log_le_sub_one_of_pos (show 0 < 1+b by positivity)]
  change (t:ℝ)*b ≤ _ at pay
  rw [cost,log_rpow np]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) t),pay,
    h.trial.room.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20000)]

private lemma right_good_at (h : Draw μ m t q) {H : ℕ}
    (W : A n) (hW : 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card)
    (hh : 1000000*(heavy w 1000000 (TrimRate.cap m H)).card ≤ n) (ha : a*w = w*a) (b : A n) :
    μ.prob (fun V => ¬ rightTest T w (TrimRate.cap m H) q a b u b (W,V)) ≤ 1/1000 := by
  have hq := h.trial.repeats
  have ht' : 0 < (hits T (fixed u) 1 W⁻¹).card := by omega
  refine le_trans (μ.prob_mono ?_) (losses h.spread (by omega) h.error_le
    (by have := h.trial.room.size;omega) hh ht' b.val)
  intro V _ he
  have hc := (card_le_card (right_true (T:=T) (V:=V) (W:=W) (m:=TrimRate.cap m H) (b:=b) (u:=u)
    ha)).trans (card_union_le _ _)
  change ¬ 6*q ≤ (rightScore T w (TrimRate.cap m H) (word a b u W V) V b).card at he
  omega

private lemma both_at (h : Draw μ m t q) {H : ℕ}
    (ht : T.card = t) (hu : (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (TrimRate.cap m H)).card ≤ n) (ha : a*w = w*a) (b : A n) :
    2*(cost n)⁻¹ ≤ (μ.independent μ).prob (fun p => leftTest T 2 a b u a p ∧
      rightTest T w (TrimRate.cap m H) q a b u b p) := by
  have e := mul_le_mul_of_nonneg_left (h.enough ht hu) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [←mul_assoc,show (1:ℝ)/2*4 = 2 by norm_num,Babai.Law.prob,←μ.scale] at e
  rw [Babai.Law.independent_prob]
  refine e.trans (μ.mono ?_)
  intro W _
  by_cases hW : 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card
  · rw [bit_yes hW,mul_one]
    have b1 := h.left_good ht hu a b W
    have b2 := right_good_at h W hW hh ha b
    have c := (μ.split_le (fun V _ hq => not_and_or.mp hq)).trans (add_le_add b1 b2)
    rw [μ.complement] at c
    linarith only [c]
  rw [bit_no hW,mul_zero]
  exact μ.prob_nonneg _

private lemma right_false_bound_at (h : Draw μ m t q) {H : ℕ}
    (low : 2 ≤ H) (rate : TrimRate.RateAt n m t q H)
    (ht : T.card = t) (ha : a*w = w*a)
    (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (hu : (fixed u).card = m) :
    (μ.independent μ).prob (rightTest T w (TrimRate.cap m H) q a b u d) ≤ 3/(10000*(m:ℝ)*cost n) := by
  let R := light w (TrimRate.cap m H)
  have sz : (t:ℝ)*R.card ≤ 5*log (n:ℝ)*(n:ℝ)^2 := by
    have p := h.trial.room.pos
    unfold R
    linarith only [mul_le_mul_of_nonneg_left (light_two_at low w m) (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_right h.trial.above p.le,mul_nonneg h.trial.room.plus.le (sq_nonneg (n:ℝ))]
  let P (p : A n × A n) := 3*32 ≤ (Draw.overlap T R d.val b u p.1 p.2).card
  let Q (p : A n × A n) := rightTest T w (TrimRate.cap m H) q a b u d p ∧ ¬P p
  rw [show (3:ℝ)/(10000*(m:ℝ)*cost n) = 1/(10000*(m:ℝ)*cost n) +
      (1/(10000*(m:ℝ)*cost n) + 1/(10000*(m:ℝ)*cost n)) by ring]
  refine le_trans ((μ.independent μ).split_le (P:=P) (Q:=Q) ?_)
    (add_le_add ((h.rare_overlap ht h.trial.upperM hu d.val b sz).trans (h.allow 1 (by norm_num))) ?_)
  · intro p _ he
    exact or_iff_not_imp_left.mpr (fun hp => ⟨he,hp⟩)
  have cp := cost_pos h.trial.room
  refine μ.conditional μ (by positivity) ((h.graph_bound ht u 1 (b⁻¹*d).val).trans (h.allow 1 (by norm_num))) ?_
  intro W _ hW
  refine le_trans (μ.prob_mono ?_) (light_bound_at h low rate ht w d.val (b*signal u W).val)
  rintro V _ ⟨he,ho⟩
  have hc : 6*q ≤ (rightScore T w (TrimRate.cap m H) (word a b u W V) V d).card := he
  have hd := hc.trans ((card_le_card (right_false ha hwrong)).trans (card_union_le _ _))
  change ¬ 3*32 ≤ (Draw.overlap T R d.val b u W V).card at ho
  change 6*q-108 ≤ (outside T R d.val (b*signal u W).val V).card
  have hh : (matchesOn T R d.val (b*signal u W).val V).card ≤
      (Draw.overlap T R d.val b u W V).card + (outside T R d.val (b*signal u W).val V).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro z hz
    by_cases e : (b*signal u W).val z ∈ T.map d.val.toEmbedding
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,e⟩)
  unfold R at *
  omega

theorem decode (h : Draw μ m t q) {H : ℕ}
    (low : 2 ≤ H) (rate : TrimRate.RateAt n m t q H)
    {N : ℕ} (f : Palette w N m)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : 1000000*(heavy w 1000000 (TrimRate.cap m H)).card ≤ n) (hx : t ≤ period w x) :
    (cost n)⁻¹ ≤ (μ.independent μ).prob (fun p => Readable U w (TrimRate.cap m H) t q a b u p x) := by
  have loc : ∀ d ∈ U, d.val x ∈ colour w (period w x) :=
    fun d hd => mem_colour.mpr (period_commutes (hc d hd) x)
  have cap := f.colour_le (period_pos w x) (period_le w x)
  let T := segment w x t
  have ht : T.card = t := segment_card hx
  have hl : (μ.independent μ).prob
      (fun p => leftTest T 2 a b u a p ∧ ¬ Decodes U x a (fun d => leftTest T 2 a b u d p)) ≤ 1/2*(cost n)⁻¹ := by
    refine decode_bound _ (leftTest T 2 a b u) loc cap h.trial.mp ?_
      (cost_pos h.trial.room) ?_
    · intro c hc' d hd' he p
      have e (R : A n) : leftScore T R c = leftScore T R d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold leftTest
      rw [e]
    intro d hd' he
    exact h.left_false_bound ht
      (fun _ hz => mt (segment_agree (hc _ ha) (hc _ hd') hz).mp he) _ _
  have hr : (μ.independent μ).prob
      (fun p => rightTest T w (TrimRate.cap m H) q a b u b p ∧ ¬ Decodes U x b (fun d => rightTest T w (TrimRate.cap m H) q a b u d p)) ≤ 1/2*(cost n)⁻¹ := by
    refine decode_bound _ (rightTest T w (TrimRate.cap m H) q a b u) loc cap h.trial.mp ?_
      (cost_pos h.trial.room) ?_
    · intro c hc' d hd' he p
      have e (Z V : A n) : rightScore T w (TrimRate.cap m H) Z V c = rightScore T w (TrimRate.cap m H) Z V d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold rightTest
      rw [e]
    intro d hd' he
    exact right_false_bound_at h low rate ht (hc _ ha)
      (fun _ hz => mt (segment_agree (hc _ hb) (hc _ hd') hz).mp he) hu
  have good := both_at h ht hu hh (hc _ ha) b
  let P (p : A n × A n) := Readable U w (TrimRate.cap m H) t q a b u p x
  have d : 2*(cost n)⁻¹ ≤ (μ.independent μ).prob P + (1/2*(cost n)⁻¹ + 1/2*(cost n)⁻¹) := by
    refine good.trans (((μ.independent μ).split_le (P:=P) ?_).trans
      (add_le_add le_rfl (((μ.independent μ).split_le (fun _ _ h => h)).trans (add_le_add hl hr))))
    rintro p _ ⟨l,r⟩
    by_cases h : P p
    · exact Or.inl h
    right
    rcases not_and_or.mp h with h|h
    · exact Or.inl ⟨l,h⟩
    exact Or.inr ⟨r,h⟩
  change _ ≤ (μ.independent μ).prob P
  linarith only [d]


end Diameter250.Faster.Independent.TrimDecode
