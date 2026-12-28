import Six.CycleSharp
import Six.CycleSingle

/-! The true first image at the accuracy for paper.tex, lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleTrue Six.CycleWrong
  Six.CycleProof
namespace Six.CycleSharpTrue

variable {n m N : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c : A n} {x : Fin n}

lemma rare (sc : Scale n m) :
    CycleTrue.rate n m ^ 2 * (2*(m:ℝ)/n) ≤ 1/100000000 := by
  have hn := sc.room
  have np := hn.pos
  have lp := hn.plus
  have l8 : 16200000000 ≤ log (n:ℝ)^8 :=
    (by linarith only [hn.long] : 16200000000 ≤ log (n:ℝ)).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (8:ℕ) ≠ 0))
  have k : 200000000 * CycleTrue.rate n m ^ 2 ≤ log (n:ℝ)^10 := by
    have hp : 0 ≤ CycleTrue.rate n m := by unfold CycleTrue.rate; positivity
    rw [show (10:ℕ) = 8+2 by decide,pow_add]
    linarith only [pow_le_pow_left₀ hp (rate_upper sc) 2,
      mul_le_mul_of_nonneg_right l8 (sq_nonneg (log (n:ℝ)))]
  have e := hn.power (x := 804/1000) (y := 1) (by norm_num)
  rw [rpow_one] at e
  rw [← mul_div_assoc, div_le_div_iff₀ np (by norm_num)]
  linarith only [(mul_le_mul k sc.high (Nat.cast_nonneg _) (by positivity)).trans e]

lemma collision (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c : A n) {F : Finset (Fin n)} (hF : (F.card:ℝ) ≤ CycleTrue.rate n m) :
    μ.prob (Collision w c N F) ≤ 1/100000000 := by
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

lemma markov_rows {F : Finset (Fin n)} (pos : 0 < F.card) (P : Fin n → A n → Prop)
    (bad : ∀ z ∈ F, μ.prob (P z) ≤ 1/100000000) [∀ V, DecidablePred (fun z => P z V)] :
    μ.prob (fun V => F.card ≤ 4 * (F.filter fun z => P z V).card) ≤ 4/100000000 := by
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
    (hu : (fixed u).card = m) (cov : Coverage w N m) :
    (μ.independent μ).prob (fun p =>
      ¬ pass C w a c u N (window n m) (quota n m) (thresholdScore w N m) x (c.val x) p) ≤ 8/100000000 := by
  classical
  let score := thresholdScore w N m
  obtain ⟨Q,hq,single⟩ := CycleSingle.strong sc law cov classes c hu
  let T := Babai.Alt.segment w x (window n m)
  have ht : T.card = window n m := segment_card hx
  let K (W : A n) := hits T (fixed u) 1 W⁻¹
  let h := quota n m
  let low (W : A n) := (K W).card < 4*h+16
  have hlo : μ.prob low ≤ 1/100000000 := by
    refine le_trans (μ.prob_mono ?_) (CycleSharp.fixed_count sc law ht hu 1)
    intro W _ hw
    exact (Nat.cast_le.mpr (le_of_lt hw)).trans (enough sc)
  have hw : μ.prob (fun W => ¬ Q W ∨ low W) ≤ 2/100000000 + 1/100000000 :=
    (μ.split_le (fun _ _ e => e)).trans (add_le_add hq hlo)
  rw [show (8:ℝ)/100000000 = (2/100000000 + 1/100000000) + (4/100000000 + 1/100000000) by norm_num]
  refine μ.conditional μ (by norm_num) hw ?_
  intro W hW high
  obtain ⟨hq,hk⟩ := not_or.mp high
  obtain ⟨F,hF,card⟩ := exists_subset_card_eq (show 4*h+16 ≤ (K W).card from not_lt.mp hk)
  have sub : F ⊆ T := hF.trans (filter_subset _ _)
  have fix (z) (hz : z ∈ F) : (signal u W).val z = z :=
    signal_fixed.mpr (mem_filter.mp (hF hz)).2
  let P (z : Fin n) (V : A n) := ¬ Good w c (signal u W) N (window n m) score z V
  have bad (z) (hz : z ∈ F) : μ.prob (P z) ≤ 1/100000000 :=
    single W (not_not.mp hq) z
  have hf : (F.card : ℝ) ≤ CycleTrue.rate n m := by
    rw [card]
    exact (enough sc).trans (by have h' : 10000 ≤ CycleTrue.rate n m := sc.expectation; linarith)
  refine (μ.split_le ?_).trans (add_le_add (markov_rows (by omega) P bad)
    (collision sc law classes c hf))
  intro V _ fail
  by_contra! e
  let E := F.filter fun z => ¬ P z V
  have count := card_filter_add_card_filter_not (s := F) (p := fun z => P z V)
  have big : 3*h+12 ≤ E.card := by unfold E; omega
  exact fail (good_pass comm ha hc sub fix (filter_subset _ _) big
    (fun z hz => not_not.mp (mem_filter.mp hz).2) e.2)

end Six.CycleSharpTrue
end
