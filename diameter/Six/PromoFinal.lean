import Six.PromoPairs
import Six.PromoStrong
import Six.PromoPairRatio
import Six.PromoCombine
import Six.PromoTrue
import Six.PromoReindex
import Six.TrainingRetained

/-! Prediction success from the actual training data. Combine the cycle
selector, two independent narrow tests, rejection counts and estimate for
oversized lists, paper.tex 3019–3040 and 3050–3076. -/
noncomputable section
open Real Finset Babai.Alt Diameter250
open Six.PromoMass Six.PromoBudget Six.PromoHistories Six.PromoDecoder
open Six.PromoAverage Six.PromoRecovery Six.CyclePredict Six.PromoCert
open Six.PromoRetention Six.PromoStrong Six.PromoKernel Six.PromoSuccess Six.PromoTrials
open Six.PromoReindex Six.MomentTraining
open scoped Classical

namespace Six.PromoFinal
set_option maxHeartbeats 300000

variable {n s t w h m d D l a : ℕ} {X : Type}
  {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)] [Fintype X] [DecidableEq X] [Nonempty X]
  (P : Setup u d X D s t w h m)

theorem success (room : Room n) (peak : Peak u d)
    (divs : (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.000001:ℝ))
    (maxF : ((colour u d).card:ℝ) ≤ (n:ℝ)^(0.524:ℝ))
    (ht : t ≤ 23) {α β δ : ℝ} (hz : t=0 → δ=1)
    (hb : 0<t → β=CostTrainTail.beta δ t)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (hN : 1 < P.N) (he : ∀ x, P.e x = x.val)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hne : P.B.Nonempty)
    (hn : 0 < D) (cut : ((colour u d).card:ℝ) ≤ 2 * ((colour u d).card/(n:ℝ)^δ) * D)
    (hc : ((colour u d).card:ℝ) ≤ P.N)
    (len : h+l=m) (hh : 0 < h) (ha : a ≤ t)
    {U b ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε)
    (himages : ∀ y : Fin (m+1) → Fin n, log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (htail : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → Fin n,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (hα : 0 < α) (hlen : U/(0.9999*(α*log n)) ≤ (↑(m+1:ℕ):ℝ))
    (hsize : 100000/(P.N-1) ≤ α*log n)
    (herr : 0 < l → error P.N ((colour u d).card/(n:ℝ)^δ) b ε u d l a ≤ (10:ℝ)^(-100:ℤ))
    (hw : ∀ g : Fin t → Equiv.Perm (Fin n), (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w), 0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible P ⟨g,x,g₁,g₂⟩ hn (β*log n) v ∧
        Cover P (broad P ⟨g,x,g₁,g₂⟩ v) (β*log n))
    (G : Finset (PromoMoment.Aux (colour u d) (Fin D) X t w m))
    (hG : G = (draws P).filter ((actual P).Good len a (colour u d).card b
      (β*log n) (allowance U P.N ε m h l) ε (Equiv.refl _)))
    (ready : G.Nonempty) :
    1000 / C₁ ≤ (Babai.Law.uniform ready).prob (fun y => ((colour u d).card:ℝ) ≤
      (PromoCert.certified P (1/(n:ℝ)^α) (1/Real.exp (t*(β*log n))) ((n:ℝ)^(2*α+0.000005)) y).card * C₁) := by
  have hf : 1 ≤ (colour u d).card := card_pos.mpr (nonempty_coe_sort.mp inferInstance)
  have hp := room.pos
  have hR : 1 < (n:ℝ)^α := Real.one_lt_rpow room.one hα
  have hK : 0 < exp (t * (β * log n)) := exp_pos _
  have hk0 : t=0 → exp (t * (β * log n)) = 1 := by intro h; simp [h]
  have hΔ : (0:ℝ) ≤ (colour u d).card/(n:ℝ)^δ := by positivity
  have hpairs := PromoPairs.all_pairs P hσ hτ hN peak hn cut hΔ
    (zero_lt_one.trans hR) hK hk0 stable
  have hk : exp (t * (β * log n)) = (n:ℝ)^((t:ℝ)*β) := by
    rw [rpow_def_of_pos hp]
    congr 1
    ring
  have sub : G ⊆ draws P := by rw [hG]; exact filter_subset _ _
  refine PromoBudget.often P _ _ (by positivity) ready sub hf
    (p:=(10:ℝ)^(-40:ℤ)*(colour u d).card) ?_ hpairs ?_
  · rw [hG]
    apply PromoCombine.combine
    intro g hg
    obtain ⟨S,hs,hok⟩ := hw g (Fintype.mem_piFinset.mp hg)
    refine ⟨S,hs,fun x hx => PromoCombine.preserve P _ _ _ g x ?_ ?_⟩
    · have tr := sum_le_sum (s:=univ) fun v _ =>
        PromoTrue.truth_count P (broad P ⟨g,x,1,1⟩ v) (hok x hx 1 1 v).2
          hσ hτ hN he (stable _) hB hne hn hR
          (by rw [log_rpow hp]; exact hlen)
          (by rw [log_rpow hp]; exact hsize) himages
      rw [sum_const, card_univ, nsmul_eq_mul] at tr
      refine le_trans ?_ tr
      change _ ≤ (Fintype.card (Shifts t D):ℝ) *
        ((10:ℝ)^(-24:ℤ) * (colour u d).card * Fintype.card (T P) * Fintype.card (T P))
      unfold PromoCombine.count
      exact le_of_eq (by ring)
    · apply PromoCombine.rejects
      intro y hy y' hy'
      let Z : Original u d t w := ⟨g,x,y,y'⟩
      by_cases hl : 0 < l
      · exact PromoBad.fraction P Z hσ hτ peak hn cut hΔ
          (fun v => stable (broad P Z v)) len hh hl ha hN hc hB hy hy' b hε hU htail
          (fun v => (hok x hx y y' v).1) (herr hl)
      · have zl : l=0 := by omega
        have hg (z : Short t D m X) :
            (actual P).Good len a (colour u d).card b (β*log n)
              (allowance U P.N ε m h l) ε (Equiv.refl _)
              (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2) :=
          Training.full_pass P len zl (Training.full_allowance hε len zl) hε.le _ hy hy'
        rw [filter_false_of_mem (fun z _ h => h (hg z)),card_empty,Nat.cast_zero]
        positivity
  · rw [hk]
    exact PromoPairRatio.ratio room divs hf maxF ht hz hb

#print axioms success

end Six.PromoFinal
