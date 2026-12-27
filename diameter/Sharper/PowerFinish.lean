import PowerBase
import FromGap

/-! The radius of the collision witness is the radius of one draw of μ.
The symmetrised power appears only inside the collision test. -/
noncomputable section
open Real Equiv GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerFinish

variable {n k m : ℕ} {R δ a d : ℝ} {S : Finset (A n)} {μ : Law (A n)}

/-- Viewing an alternating word as a permutation preserves the support exactly. -/
theorem mem_support {g : Perm (Fin n)} :
    g ∈ (liftLaw (RandomPrefix.asMean μ)).support ↔ ∃ v ∈ μ.support, v.val = g := by
  change g ∈ (μ.map (fun v => v.val)).support ↔ _
  exact Law.mem_support_map

/-- The law given to the diameter argument is the original one-step law. -/
theorem collision (hn : 1 ≤ n) (hk : k ≤ n) (hδ : δ ≤ 1)
    (hs : μ.support ⊆ ball S R)
    (hd : (RandomPrefix.asMean μ).Damps (Tuples n k) ((1-δ)^2))
    (budget : (k:ℝ) * log (n:ℝ) ≤ m*δ) :
    ∃ ν : Law (Perm (Fin n)),
      (∀ g ∈ ν.support, ∃ v ∈ ball S R, v.val = g) ∧
      collisions k (symmetrize ν ^ m) ≤ 2 := by
  refine ⟨liftLaw (RandomPrefix.asMean μ), ?_, FromGap.collision hn hk hδ hd budget⟩
  intro g hg
  obtain ⟨v,hv,e⟩ := mem_support.mp hg
  exact ⟨v,hs hv,e⟩

/-- Supply the hypothesis of finish_five at radius n². -/
theorem start_five (past : PastThreshold n k) (ha : 1/10^11 ≤ a)
    (hl : a * log (n:ℝ) ≤ log (k:ℝ)) (hd₀ : 0 ≤ d) (hm : (m:ℝ) ≤ (n:ℝ)^d)
    (pay : 2*2 + d + 20073/10000 * log (1/a) ≤ 89995/10000)
    (hR : R ≤ (n:ℝ)^2) (hδ : δ ≤ 1) (hs : μ.support ⊆ ball S R)
    (hd : (RandomPrefix.asMean μ).Damps (Tuples n k) ((1-δ)^2))
    (budget : (k:ℝ) * log (n:ℝ) ≤ m*δ) :
    StartFive S := by
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ (2:ℕ)) (past.two_le.trans past.le)
  obtain ⟨ν,supp,test⟩ := collision hn past.le hδ hs hd budget
  refine ⟨k,m,a,2,d,ν,past,ha,hl,by norm_num,hd₀,hm,pay,?_,test⟩
  intro g hg
  obtain ⟨v,hv,e⟩ := supp g hg
  refine ⟨v,ball_mono ?_ hv,e⟩
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact hR

end Diameter250.Faster.Independent.PowerFinish
end
