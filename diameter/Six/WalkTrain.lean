import Six.WalkTrainGrowth
import Six.WalkTrainLower

/-! Growth of each nonempty list of tuple images in a period class of
the large-order word. No distinctness assumption on the input letters
is needed. Paper.tex 1460–1498, 2193–2231 and 3102–3110. -/
noncomputable section
namespace Six.WalkTrain
open Real Finset Babai.Alt Diameter250 GroupDiameter OnAlt WalkState

variable {n k t : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {q : CostSaving.State} {v : CostTrain.Column}
  {row : CostTrainRow.Row}

theorem growth (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (good : Training.Good z (ordinary hn gen) q)
    (free : ¬ Training.Fixed z (ordinary hn gen) q.r)
    (selected : CostTrain.Selected n q v) (paid : CostTrain.Valid v row)
    (d : ℕ) (hd : (CyclePredict.colour u.val d).Nonempty) (x : Fin t → Fin n)
    (hne : (Training.peak (CyclePredict.colour u.val d)
      (WalkBuild.ball z (ordinary hn gen) q.r) x).Nonempty) :
    ∃ g : TrainingTelescope.Growth row.N 10 20 q.U
      (log ((Training.peak (CyclePredict.colour u.val d)
        (WalkBuild.ball z (ordinary hn gen) q.r) x).card:ℝ)),
      g.A+g.B ≤ 0.000002*q.U ∧
      ∀ i, g.E i = Training.E z (ordinary hn gen) ((4.86*1.434^i-2.445)*q.r) := by
  obtain ⟨lo,top⟩ := WalkTrainPower.delta hn selected
  obtain ⟨a,b,m,prep⟩ := WalkTrainSource.filtered hn seed cap lo top
  obtain ⟨y,hy⟩ := hd
  have he : period u y = d := (WalkTrainImage.period_eq u y).symm.trans
    (CyclePredict.mem_colour.mp hy)
  have hd0 : 0 < d := (period_pos u y).trans_eq he
  have hd' : d ≤ ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊ := by
    rw [← he]
    exact (Nat.cast_le (α := ℝ)).mp ((WalkTrainImage.period_cap hn seed cap y).trans
      ((Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans lo))
  rw [Training.peak,WalkBuild.ball,WalkTrainImage.image] at hne ⊢
  refine WalkTrainGrowth.train hn gen seed cap good (WalkTrainLower.lower hn good) free paid
    (WalkTrainPower.big hn selected) (WalkTrainPower.powers hn gen seed selected)
    prep hd0 hd' x (filter_subset _ _) hne ?_
  exact fun y hy => WalkTrainImage.fixes u d y (mem_filter.mp hy).2

end Six.WalkTrain
#print axioms Six.WalkTrain.growth
