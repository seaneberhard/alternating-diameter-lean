import Six.PromoMass
import Six.PromoMoment
import Six.WalkStabiliser

/-! The masked words of all t+2 tests lie in the single enlarged ball.
See short-conjugates.tex, lines 1312–1316, 1950–1954 and 3076. -/

noncomputable section
open Finset Babai.Alt
open scoped Classical
namespace Six.Training
open PromoMass PromoHistories PromoRecovery PromoMoment PromoSplit CyclePredict
open WalkStabiliser

variable {n d D s t w h m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Metric (A n) E} {x y u : A n} {r R : ℝ}

/-- The recorded permutation is g·uⁱ·(x⁻¹y)⁻¹. -/
private theorem header_word (hr : 0 ≤ r) (hy : y ∈ ball M ((R+1)*r)) (hx : x ∈ ball M r)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ (ball M r).image Subtype.val)
    {i : ℕ} (hp : len M (u^i) ≤ r/10^80) :
    outputMap (hidden y x) (u.val^i) g ∈ (ball M ((R+3.01)*r)).image Subtype.val := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  have inv (v : A n) : len M v⁻¹ = len M v := TraceQuotients.ell_inv _ _ _ M.inv _
  have hm := (inv (x⁻¹*y)).trans_le
    (len_mul M ((inv x).trans_le ((mem_ball M).mp hx)) ((mem_ball M).mp hy))
  refine mem_image.mpr ⟨a * u^i * (x⁻¹*y)⁻¹, (mem_ball M).mpr ?_, ?_⟩
  · exact (len_mul M (len_mul M ((mem_ball M).mp ha) hp) hm).trans (by linarith only [hr])
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv,
      Subgroup.coe_mul, Subgroup.coe_inv]
    rfl

/-- Apply the short-power estimate to the recorded output of every sampled
test. The shift zero also occurs among the draws. -/
theorem header_bound {X : Type} [Fintype X]
    {z : Draw (colour u.val d) (Fin n) (Fin D) X t w m}
    (P : Setup u.val d X D s t w h m)
    (hr : 0 ≤ r) (hσ : ∀ i, P.σ i = u.val ^ i.val)
    (hpow : ∀ l : ℕ, 0 < l → l ≤ 10000 * D → len M (u^l) ≤ r/10^80)
    (hB : P.B = (ball M r).image Subtype.val)
    (hy : y ∈ ball M ((R+1)*r)) (hx : x ∈ ball M r) (hz : z ∈ draws P) :
    header (P.code (hidden y x) z) ∈
      PromoPrefix.pool (univ ×ˢ (ball M ((R+3.01)*r)).image Subtype.val) t := by
  have step (i : Fin D) (g : Equiv.Perm (Fin n)) (hg : g ∈ P.B) :
      (i, outputMap (hidden y x) (P.σ i) g) ∈
        univ ×ˢ (ball M ((R+3.01)*r)).image Subtype.val := by
    rw [hσ]
    rw [hB] at hg
    refine mem_product.mpr ⟨mem_univ _, header_word hr hy hx hg ?_⟩
    by_cases hi : i.val = 0
    · rw [hi,pow_zero]
      exact (mem_ball M).mp (ball_one M (by positivity))
    exact hpow _ (Nat.pos_of_ne_zero hi) (by omega)
  obtain ⟨⟨g,aux⟩,hg,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,hn⟩ := mem_product.mp (mem_product.mp hg).1
  obtain ⟨h₁,h₂⟩ := mem_product.mp hn
  exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr
    (fun i => step (aux.2.1 i) (g.1 i) (Fintype.mem_piFinset.mp hw i)),
    mem_product.mpr ⟨step aux.2.2.1 g.2.1 h₁,step aux.2.2.2.1 g.2.2 h₂⟩⟩

end Six.Training
#print axioms Six.Training.header_bound
