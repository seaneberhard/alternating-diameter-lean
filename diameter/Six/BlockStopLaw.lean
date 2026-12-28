import Six.Promotion

/-! Projection at the large promotion level, paper.tex 2682–2691 and
3235–3240. Both costs are unchanged by this projection. -/

namespace Six.BlockStopLaw
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open OnAlt CostSaving RouteExitKernel WalkState Training

variable {n j : ℕ} {z : OnAlt.Vector n j} {ord : Ordinary (A n)}
  {q : CostSaving.State}

def Conjugators (z : OnAlt.Vector n j) (ord : Ordinary (A n)) (X : ℝ)
    (p : ℕ) (μ : Law (A n)) : Prop :=
  (∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * X^2) ∧ Energy z μ ≤ X^2 ∧
    (RouteExitTuple.asMean μ).Mixes (Tuples n p) (n:ℝ)⁻¹

theorem fits (hn : Room n) {p : ℕ} (hp : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ)) :
    p+2 ≤ n := by
  have ht := hn.power (x := (0.0105:ℝ)) (y := 1) (by norm_num)
  rw [rpow_one] at ht
  have hl : 3 ≤ log (n:ℝ)^10 :=
    (show 3 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have h1 := one_le_rpow hn.one.le (show (0:ℝ) ≤ 0.0105 by norm_num)
  have h : (p:ℝ)+2 ≤ n := by
    linarith only [hp,ht,h1,mul_le_mul_of_nonneg_right hl (zero_le_one.trans h1)]
  exact_mod_cast h

theorem project_at (hn : Room n) (good : Good z ord q)
    {p : ℕ} (high : (p:ℝ) ≤ q.k) (hp : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ)) :
    ∃ μ : Law (A n), Conjugators z ord (M₀ * q.r) p μ := by
  obtain ⟨t,base,tn,eq,μ,_,short,cost,mix⟩ := good.law
  have ht : p ≤ t := Nat.cast_le.mp (high.trans_eq eq)
  have hr : q.r ≤ M₀ * q.r := le_mul_of_one_le_left q.hr.le (by norm_num [M₀])
  have h0 : 0 < q.r := q.hr
  have e : (n:ℝ)^(-0.105*(t:ℝ)) ≤ (n:ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have h10 : 10 ≤ (t:ℝ) := by
      have := hn.start_low
      exact_mod_cast (show 10 ≤ t by omega)
    linarith only [h10]
  refine ⟨μ, fun b hb => (short b hb).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0.le hr 2) ord.pos.le),
    cost.trans (pow_le_pow_left₀ (by positivity) (by linarith only [h0,hr]) 2), ?_⟩
  have : Nonempty (Tuples n t) := ⟨Fin.castLEEmb tn⟩
  have tr : MulAction.IsPretransitive (A n) (Tuples n p) := transitive (fits hn hp)
  let f := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb ht)
  exact (@Babai.Law.Mixes.quotient (A n) (Tuples n p) (Tuples n t)
    _ _ _ _ _ _ _ _ _ _ tr mix f f.map_smul).weaken e

end
end Six.BlockStopLaw
