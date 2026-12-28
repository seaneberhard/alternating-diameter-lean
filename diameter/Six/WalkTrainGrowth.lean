import Six.WalkTrainRead
import Six.WalkTrainStab
import Six.WalkTrainRadius
import Six.TrainingTelescope

/-! The finite list-growth inequalities for the final training table.
Use maximum cosets throughout, with two independent masks, the peak
power and its multiples. See paper.tex 1460–1498 and 3102–3110. -/
noncomputable section
namespace Six.WalkTrainGrowth

open Real Finset Babai.Alt Diameter250 GroupDiameter OnAlt WalkState WalkAverage
open WalkTrainSource WalkTrainRadius RouteCoset CostSaving

variable {n k a b m D d t : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {q : CostSaving.State} {v : CostTrain.Column}
  {row : CostTrainRow.Row}

theorem loss (hn : Room n) (hU : 10^9 * Real.log n ^ 2 ≤ q.U) :
    (log 1000 + log (10000 * (WalkLift.multiplicity n:ℝ))) + WalkBuild.loss n ≤
      0.000002*q.U := by
  have hM := WalkBuild.mult_pos hn
  rw [log_mul (by norm_num) (by positivity),WalkBuild.loss,
    log_div (by norm_num) (by norm_num),log_one]
  have h1 := log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num)
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 20000 by norm_num)
  have h4 : 100 ≤ log n := by linarith only [hn.long]
  linarith only [WalkLift.log_bound hn,hU,h1,h2,h3,h4,
    le_self_pow₀ (by linarith only [h4] : 1 ≤ log n) (show (2:ℕ) ≠ 0 by decide)]

theorem scale_le (q : CostSaving.State) {i : ℕ} (hi : i ≤ 224) :
    K i * q.r ≤ 10^40 * q.r := mul_le_mul_of_nonneg_right (K_high hi) q.hr.le


theorem train (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (good : Training.Good z (ordinary hn gen) q) (hU : 10^9 * Real.log n ^ 2 ≤ q.U)
    (free : ¬ Training.Fixed z (ordinary hn gen) q.r)
    (paid : CostTrain.Valid v row)
    (big : 10^90 ≤ q.r) (hu : WalkTrainRead.Short z (ordinary hn gen) u q.r D)
    (prep : Filtered u D a b m) (hd : 0 < d) (hd' : d ≤ D) (x : Fin t → Fin n)
    {T : Finset (Fin t → Fin n)} (hT : T ⊆ WalkStabiliser.orbit (metric z (ordinary hn gen)) x q.r)
    (hne : T.Nonempty) (hfix : ∀ y ∈ T, u^d • y = y) :
    ∃ g : TrainingTelescope.Growth row.N 10 20 q.U (log (T.card:ℝ)),
      g.A+g.B ≤ 0.000002*q.U ∧
      ∀ i, g.E i = Training.E z (ordinary hn gen) ((4.86*1.434^i-2.445)*q.r) := by
  have hN := paid.row.N_high
  have hp (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 10000) :
      WalkStabiliser.len (metric z (ordinary hn gen)) (u ^ (j*d)) ≤ 0.001 * q.r :=
    (hu _ (Nat.mul_pos hj hd) (Nat.mul_le_mul hj' hd')).trans (by linarith only [q.hr])
  obtain ⟨H,O,init,fin,stab⟩ := WalkTrainStab.stabiliser (N := row.N)
    (metric z (ordinary hn gen)) x u (u^b) q.hr hT hne d hfix hp (WalkBuild.mult_pos hn)
    (fun i hi j hj hj' => WalkTrainRead.lift hn prep free q.hr hu
      (scale_le q (i := i) (by omega)) (Nat.mul_pos hj hd) (Nat.mul_le_mul hj' hd'))
  let E := fun i => Training.E z (ordinary hn gen) (K i * q.r)
  let cos := fun i => C (u^b) (WalkBuild.ball z (ordinary hn gen) (K i * q.r))
  have hr (i : ℕ) : q.r ≤ K i * q.r := le_mul_of_one_le_left q.hr.le (K_low i)
  have mono : Monotone E := fun i j hij => Training.increasing (pos i q.hr).le
    (mul_le_mul_of_nonneg_right (K_mono hij) q.hr.le)
  refine ⟨⟨E,H,cos,_,WalkBuild.loss n,O,paid.row.N_low,good.vol.le.trans init,fin,stab,?_,?_,mono⟩,
    loss hn hU,fun _ => rfl⟩
  · intro i hi
    have hst := mul_le_mul_of_nonneg_right (K_mono (Nat.le_add_right i 10)) q.hr.le
    have h := WalkTrainRead.read hn gen seed cap prep free big hu (hr i) hst
      (scale_le q (by omega)) (.inr ⟨ratio i q.hr,rfl⟩) (pos _ q.hr) (shift i q.hr)
    rw [add_sub_assoc]
    exact h
  · intro i _ hi
    have h := WalkTrainRead.read hn gen seed cap prep free big hu (hr i) le_rfl
      (scale_le q (by omega)) (.inl rfl) (pos _ q.hr) (direct i q.hr)
    change 2 * cos i ≤ cos i + (E (i+5) - E i) + WalkBuild.loss n at h
    linarith only [h]

end Six.WalkTrainGrowth
