import Six.WalkTrain
import Six.MomentForecast

/-! The actual list and mask bounds at a peak of the seed. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving CyclePredict
variable {n d : ℕ} {u : A n}

theorem many (hn : Room n) (h : Peak u.val d) :
    (n:ℝ)^(499999/1000000:ℝ) ≤ (colour u.val d).card := by
  have H := h.multiples (show 0 < 1 by decide)
  simp only [one_dvd,filter_true,card_univ,Fintype.card_fin,Nat.cast_one,one_mul] at H
  have l : 1+log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have l : 2 ≤ log (n:ℝ) := by linarith only [hn.long]
    nlinarith only [l,pow_le_pow_right₀ (by linarith only [l] : 1 ≤ log (n:ℝ))
      (by decide : (2:ℕ) ≤ 10)]
  by_contra! small
  have hsq := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    ((Nat.cast_le.mpr h.length).trans small.le) small (Nat.cast_nonneg _)
    (rpow_pos_of_pos hn.pos _)
  rw [← rpow_add hn.pos] at hsq
  have bad := H.trans_lt (mul_lt_mul_of_pos_right hsq (by linarith only [hn.plus]))
  rw [mul_comm] at bad
  have ok := (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤
    (n:ℝ)^(499999/1000000+499999/1000000:ℝ))).trans (hn.power (y:=1) (by norm_num))
  rw [rpow_one] at ok
  exact bad.not_ge ok

variable {j t : ℕ} {z : OnAlt.Vector n j} {S : Finset (A n)}
  {q : State} {v : CostTrain.Column} {b : CostTrainRow.Row} {V μ ν : Law (A n)}

theorem peak_limits (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (good : Good z (ordinary hn gen) q) (small : q.U < (n:ℝ)^(0.0158:ℝ)) (ku : q.k ≤ q.U)
    (free : ¬ Fixed z (ordinary hn gen) q.r) (selected : CostTrain.Selected n q v)
    (ng : ¬ Gain z (ordinary hn gen) q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z (ordinary hn gen) (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν)
    (orig : Accurate z (ordinary hn gen) q.r t μ) (best : Peak u.val d) :
    let F := colour u.val d
    let W := WalkBuild.ball z (ordinary hn gen) q.r
    (n:ℝ)^(499999/1000000:ℝ) ≤ F.card ∧
    (∀ {m : ℕ} (x : Fin m → Fin n), ((peak F W x).card:ℝ) ≤ exp (CostTrain.xi v b*q.U)) ∧
    0.498*(t:ℝ)*log n ≤ CostTrain.xi v b*q.U ∧
    E z (ordinary hn gen)
      ((MomentMask.radius (b.p/10000) (b.s/100) + 3.01)*q.r) - q.U ≤
        CostTrain.theta v b * q.U := by
  intro F W
  have size := many hn best
  have count {m : ℕ} (x : Fin m → Fin n) :
      ((peak F W x).card:ℝ) ≤ exp (CostTrain.xi v b*q.U) := by
    by_cases h : (peak F W x).Nonempty
    · obtain ⟨g,err,vol⟩ := WalkTrain.growth hn gen seed cap good free selected paid
        d best.positive x h
      apply (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h))).mp
      exact listBound hn good small ku ng paid ht lo mask g err (fun i _ _ => (vol i).le)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  refine ⟨size,count,?_,maskEnvelope hn good small ku ng paid ht lo mask μ orig⟩
  have mass : 0.001 ≤ ∑ g ∈ W, μ.mass g :=
    (PromotionVolume.ball_mass good.size μ orig.2.1 orig.2.2.1).trans_eq (μ.pr_mem W)
  exact reclaim hn (by have := hn.start_low; omega) (ht ▸ ku.trans small.le)
    size mass orig.2.2.2 count

end Six.Training
#print axioms Six.Training.peak_limits
