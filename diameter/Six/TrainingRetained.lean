import Six.PromoMass
import Six.PromoStrong

/-! Retaining the actual samples on the selected wide fibres, including a
zero-length tail, short-conjugates.tex lines 3050–3076. -/
noncomputable section
namespace Six.Training
open Real Finset CyclePredict PromoHistories PromoTrials PromoMass PromoRetention
open PromoStrong PromoSuccess PromoKernel PromoSplit PromoRecovery
open scoped Classical

variable {n d s D t w m h l a : ℕ} {X : Type} [Fintype X]

/-- When the entire word is given by its initial letters the decoder has
neither loss sums nor normalisers to pay for. -/
theorem full_pass {α β θ : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (P : Plan α β θ X s t w h m) (len : h+l=m) (hl : l=0)
    {K J F b v : ℝ} (hK : 0 < K) (hJ : 0 ≤ J)
    (z : Draw α β θ X t w m) (hg : z.2.1.2.1 ∈ P.B) (hg' : z.2.2.2.1 ∈ P.B) :
    (actual P).Good len a F b v K J (Equiv.refl β) z := by
  have he : PromoDiagonal.rounds h m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  refine ⟨hg,hg',?_,?_,?_⟩
  · simp [PromoCross.failed,he,not_le.mpr hK]
  · simp [PromoCross.failed,he,not_le.mpr hK]
  · simp [PromoTraining.Decoder.passes,he,hl,hJ]

theorem full_allowance {U N ε : ℝ} (hε : 0 < ε) (len : h+l=m) (hl : l=0) :
    0 < allowance U N ε m h l := by
  have : m = h := by omega
  rw [allowance,this,hl]
  by_cases hh : h=0
  · simp [hh,hε]
  · simp [div_self (by positivity : (h:ℝ) ≠ 0),hε]

variable {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)] [Nonempty X]

/-- The selector must supply the wide mean bound and jointly cover
the true answers for every admissible tuple of test words. -/
def Coverage (P : Setup u d X D s t w h m) (hn : 0 < D) (V : ℝ) : Prop :=
  ∀ g : Fin t → Equiv.Perm (Fin n), (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w), 0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible P ⟨g,x,g₁,g₂⟩ hn V v ∧
        Cover P (broad P ⟨g,x,g₁,g₂⟩ v) V

set_option maxHeartbeats 280000 in
theorem retention [DecidableEq X] (P : Setup u d X D s t w h m)
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card:ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x))
    (len : h+l=m) (hh : 0 < h) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    {U V ε b : ℝ} (hε : 0 < ε) (hU : 0 ≤ U)
    (images : ∀ {k : ℕ} (y : Fin k → Fin n), log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (ok : Coverage P hn V)
    (herr : error P.N Δ b ε u d l a ≤ (10:ℝ)^(-100:ℤ)) :
    (10:ℝ)^(-100:ℤ) * (draws P).card ≤
      (((draws P).filter ((actual P).Good len a (colour u d).card b V
        (allowance U P.N ε m h l) ε (Equiv.refl _))).card:ℝ) := by
  apply draws_fraction P len
  intro g hg hg₁ hg₂
  by_cases hl : l=0
  · have all : univ.filter (success P len a b V (allowance U P.N ε m h l) ε g) =
        (univ : Finset (Bundle u d t w D m X)) := by
      apply filter_true_of_mem
      intro z _
      exact full_pass P len hl (full_allowance hε len hl) hε.le (pack P g z) hg₁ hg₂
    rw [all,card_univ]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  obtain ⟨S,hs,ok⟩ := ok g.1 hg
  have herr' : (10:ℝ)^(-100:ℤ) ≤ 0.00002 * (1-error P.N Δ b ε u d l a) :=
    le_trans (by norm_num : (10:ℝ)^(-100:ℤ) ≤ 0.00002 * (1-(10:ℝ)^(-100:ℤ)))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left herr _) (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_right herr' (by positivity))
    (portion (success P len a b V (allowance U P.N ε m h l) ε g) S
      (sub_nonneg.mpr (herr.trans (by norm_num))) hs (fun x hx => retain hn _ ?_))
  let Z : Original u d t w := ⟨g.1,x,g.2.1,g.2.2⟩
  have hbad := bad_average P Z hσ hτ peak hn hcut hΔ
    (fun v => stable (broad P Z v)) len hh (Nat.pos_of_ne_zero hl)
    ha hN hc hB hg₁ hg₂ b hε hU (fun _ _ => images)
    univ (fun v _ => (ok x hx g.2.1 g.2.2 v).1)
  simp only [mem_univ, ite_true] at hbad
  exact hbad

end Six.Training
#print axioms Six.Training.retention
