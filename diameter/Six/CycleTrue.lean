import Six.CycleWrong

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
