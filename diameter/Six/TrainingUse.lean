import Six.TrainingRecords

/-! Convert a retained sample and its successful tests to all the
harmonic estimates of one training row. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving CyclePredict PromoHistories PromoMass PromoRetention
open PromoCert PromoMoment PromoKernel PromoSplit PromoPrefix MomentTraining
open scoped Classical

variable {n d : ℕ} {u : A n} {v : CostTrain.Column} {b : CostTrainRow.Row}
variable {j t : ℕ} {z : OnAlt.Vector n j} {S : Finset (A n)}
  {q : State} {V μ ν : Law (A n)}

theorem use_trial (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (good : Good z (ordinary hn gen) q) (small : q.U < (n:ℝ)^(0.0158:ℝ)) (ku : q.k ≤ q.U)
    (free : ¬ Fixed z (ordinary hn gen) q.r) (selected : CostTrain.Selected n q v)
    (ng : ¬ Gain z (ordinary hn gen) q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z (ordinary hn gen) (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν)
    (orig : Accurate z (ordinary hn gen) q.r t μ) (best : Peak u.val d)
    [NeZero n] [Nonempty (colour u.val d)]
    (y : Trial u d v b (WalkBuild.ball z (ordinary hn gen) q.r) (CostTrain.xi v b*q.U)) :
    MomentForecast.Available z (ordinary hn gen) q.r μ ν t
      (b.c/1000) (b.s/100) (b.p/10000) (b.out/100) := by
  let _ := y.fin
  let M := WalkState.metric z (ordinary hn gen)
  let W := WalkStabiliser.ball M q.r
  let R := MomentMask.radius (b.p/10000) (b.s/100)
  let B := WalkStabiliser.ball M ((R+3.01)*q.r)
  let C := (univ : Finset (Fin y.D)) ×ˢ B.image Subtype.val
  let U := CostTrain.xi v b*q.U
  obtain ⟨size,list,reclaim,vol⟩ :=
    peak_limits hn gen seed cap good small ku free selected ng paid ht lo mask orig best
  have hW : W.Nonempty := ⟨1,WalkStabiliser.ball_one _ q.hr.le⟩
  have same : q.U = log (W.card:ℝ) := good.vol
  have budget : log (B.card:ℝ) ≤ (1 + CostTrain.theta v b)*log W.card := by
    change log (B.card:ℝ) - q.U ≤ CostTrain.theta v b * q.U at vol
    rw [←same]
    linarith only [vol]
  have hC : (C.card:ℝ) ≤ y.D * (B.card:ℝ) := by
    unfold C
    rw [card_product,card_univ,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (by positivity)
  have big : log n - log (colour u.val d).card ≤ 0.500001*log n := by
    have h := log_le_log (rpow_pos_of_pos hn.pos _) size
    rw [log_rpow hn.pos] at h
    linarith only [h]
  have wcard : y.P.B.card = W.card := by
    rw [y.ball,card_image_of_injective _ Subtype.val_injective]
  have charge := hroom y.P hn paid (show U = CostTrain.xi v b * log W.card by rw [←same])
    ((start_sq n).trans (Nat.cast_le.mpr lo)) reclaim y.level y.initial y.wide y.len
    y.total y.fee y.overhead y.last hW wcard hC budget big y.size y.portion
  have inv : ∀ g ∈ y.P.B, g.symm ∈ y.P.B := by
    rw [y.ball]
    intro g hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    refine mem_image.mpr ⟨a⁻¹,?_,rfl⟩
    change a⁻¹ ∈ W
    rw [WalkStabiliser.mem_ball M, WalkStabiliser.len,
      TraceQuotients.ell_inv _ _ _ M.inv]
    exact (WalkStabiliser.mem_ball M).mp ha
  refine ⟨_,size,⟨PromoCert.forecast y.P y.G y.len paid.tail.index y.mass inv C (U:=U)
    y.β y.δ y.K y.J y.keep ?_ ?_ charge y.first y.second
    (by unfold MomentTraining.width; positivity) y.ready y.success⟩⟩
  · intro Y _ short x hx w hw
    have cost := WalkTrainPower.powers hn gen seed selected
    rw [← y.shift] at cost
    exact header_bound y.P q.hr.le y.steps cost y.ball short hx (y.sub hw)
  · intro i _ x
    rw [y.letters,y.ball]
    change log ((peak (colour u.val d) W x).card:ℝ) ≤ U
    by_cases p : (peak (colour u.val d) W x).Nonempty
    · exact (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr p))).mpr (list x)
    rw [not_nonempty_iff_eq_empty.mp p,card_empty,Nat.cast_zero,log_zero]
    exact mul_nonneg paid.xi_pos.le q.hU.le

end Six.Training
#print axioms Six.Training.use_trial
