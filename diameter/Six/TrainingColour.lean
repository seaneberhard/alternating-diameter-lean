import Six.TrainingUse

/-! Bound the training alphabet using the short powers of the seed and
the absence of a fixed-letter exit. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
variable {n d j : ℕ} {u : A n} {v : CostTrain.Column} {z : OnAlt.Vector n j}
  {S : Finset (A n)} {V : Law (A n)} {q : State}

theorem colour_bound (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (free : ¬ Fixed z (ordinary hn gen) q.r) (selected : CostTrain.Selected n q v)
    (best : CyclePredict.Peak u.val d) :
    ((CyclePredict.colour u.val d).card:ℝ) ≤ (n:ℝ)^(0.524:ℝ) := by
  have sub : CyclePredict.colour u.val d ⊆ fixed (u^d) := by
    intro x hx
    rw [mem_fixed]
    rw [period_dvd,← WalkTrainImage.period_eq,CyclePredict.mem_colour.mp hx]
  have hdn : d ≤ n := best.length.trans (by simpa using
    (CyclePredict.colour u.val d).card_le_univ)
  have ne : u^d ≠ 1 := fun h => seed.order.not_ge
    ((Nat.le_of_dvd best.pos (orderOf_dvd_of_pow_eq_one h)).trans
      (hdn.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)))
  have hd : d ≤ ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊ := by
    obtain ⟨y,hy⟩ := best.positive
    have he : period u y = d := (WalkTrainImage.period_eq u y).symm.trans
      (CyclePredict.mem_colour.mp hy)
    rw [← he]
    exact (Nat.cast_le (α:=ℝ)).mp ((WalkTrainImage.period_cap hn seed cap y).trans
      ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
        (WalkTrainPower.delta hn selected).1))
  have h := WalkTrainPower.powers hn gen seed selected d best.pos (by omega)
  refine (Nat.cast_le.mpr (card_le_card sub)).trans (le_of_not_ge fun f =>
    free ⟨_,(WalkStabiliser.mem_ball _).mpr (h.trans ?_),ne,f⟩)
  unfold M₀
  linarith only [q.hr]

end Six.Training
#print axioms Six.Training.colour_bound
