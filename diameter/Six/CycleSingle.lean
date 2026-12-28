import Six.CycleMean

/-!
# The true image in the reading test

Paper.tex, lines 128–139. The first mask gives an excess of at least 3m/4
in the number of possible targets. A loss of one tenth in the second
sampling still leaves an excess of half the signal.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleSecond Six.CycleProof Six.CycleConcentration
  Six.CycleSample Six.CycleSignal Six.CycleMean Six.CycleTrue
namespace Six.CycleSingle

variable {n m T N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}
  {D : Finset (Fin n)} {z : Fin n}

lemma hit_subset (w U σ : A n) (T N : ℕ) (z : Fin n) :
    samples w T N (targets w σ N) z U ⊆
      CycleRead.hits w.val N T U.val (U*σ).val (U.val z) (U.val z) := by
  classical
  intro i hi
  obtain ⟨h,_,r⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨h,?_⟩
  have e := (mem_filter.mp (mem_filter.mp r).2).2
  rw [Subgroup.coe_mul,mul_inv_rev,Perm.mul_apply]
  exact e

lemma high (sc : Scale n m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (hd : ((relation w N).card:ℝ)/n + 3*m/4 ≤ D.card) :
    (window n m:ℝ) * density w N + CycleTrue.rate n m / 2 ≤
      (window n m:ℝ)*D.card/n - ((window n m:ℝ)*D.card/n)/10 := by
  have hp := mass_le sc.room classes
  change (window n m:ℝ) * ((relation w N).card / (n:ℝ)^2) + ((window n m:ℝ)*m/n) / 2 ≤ _
  rw [show (window n m:ℝ) * ((relation w N).card / (n:ℝ)^2) =
    (window n m:ℝ)/n * ((relation w N).card/n) by ring]
  have q : 0 ≤ (window n m:ℝ)/n := by positivity
  have j : ((relation w N).card:ℝ)/n + m/2 ≤ D.card - (D.card:ℝ)/10 :=
    by linarith only [hp,hd,sc.mp]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left j q).trans_eq ?_) <;> ring

lemma low_event (sc : Scale n m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c V σ : A n) (z : Fin n)
    (hd : ((relation w N).card:ℝ)/n + 3*m/4 ≤ (targets w σ N).card)
    (fail : ¬ Good w c σ N (window n m) (thresholdScore w N m) z V) :
    ((samples w (window n m) N (targets w σ N) z (V*c)).card:ℝ) <
      (window n m:ℝ)*(targets w σ N).card/n -
        ((window n m:ℝ)*(targets w σ N).card/n)/10 := by
  classical
  by_contra! h
  let F := samples w (window n m) N (targets w σ N) z (V*c)
  have he := (high sc classes hd).trans h
  have pos : (0:ℝ) < F.card := by
    have den : 0 ≤ (window n m:ℝ) * density w N := by unfold density; positivity
    exact lt_of_lt_of_le (by linarith only [den,large_rate sc]) he
  have enough : thresholdScore w N m ≤ F.card := Nat.ceil_le.mpr he
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have a : (V*c).val z ∈ eligible w (window n m) N := (mem_filter.mp hi).2.1
  exact fail ⟨(mem_filter.mp a).2.1,(mem_filter.mp a).2.2,
    enough.trans (card_le_card (hit_subset w (V*c) σ _ _ z))⟩

theorem strong (sc : Scale n m) (law : Opening μ)
    (cov : Coverage w N m) (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c : A n) (hu : (fixed u).card = m) :
    ∃ Q : A n → Prop, μ.prob (fun W => ¬ Q W) ≤ 2/100000000 ∧
      ∀ W, Q W → ∀ z, μ.prob (fun V =>
        ¬ Good w c (signal u W) N (window n m) (thresholdScore w N m) z V) ≤ 1/100000000 := by
  refine ⟨_,typical sc law hu classes cov,?_⟩
  intro W hw z
  have hd : 3*(m:ℝ)/4 ≤ (targets w (signal u W) N).card :=
    (le_add_of_nonneg_left (by positivity)).trans hw
  exact (μ.prob_mono (fun V _ h => low_event sc classes c V _ z hw h)).trans
    (CycleMean.deviation sc (right_mul law c) cov hd z)

theorem single (sc : Scale n m) (law : Opening μ)
    (cov : Coverage w N m) (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c : A n) (hu : (fixed u).card = m) (x : Fin n) :
    Single μ w c u N (window n m) (thresholdScore w N m) x := by
  obtain ⟨Q,hQ,e⟩ := strong sc law cov classes c hu
  exact ⟨Q,hQ.trans (by norm_num),fun W _ h z _ _ => (e W h z).trans (by norm_num)⟩

/-- This is the outstanding upper tail for h simultaneous false readings. -/
def JointEstimates (n : ℕ) : Prop :=
  ∀ {B : Finset (A n)} {μ : Babai.Law B}, Opening μ →
    ∀ {m N : ℕ}, Scale n m → ∀ w : A n, Coverage w N m →
      (∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) →
      ∀ c d : A n, c*w = w*c → d*w = w*d →
        ∀ x, window n m < period w x → period w x ≤ N → d.val x ≠ c.val x →
          CycleWrong.Joint μ w c d N (window n m) (quota n m) (thresholdScore w N m) x

theorem score_of_joint (h : JointEstimates n) : ScoreEstimates n := by
  intro B μ law m N sc w cov classes
  exact ⟨fun c _ _ hu x _ _ => single sc law cov classes c hu x,
    h law sc w cov classes⟩

end Six.CycleSingle
end
