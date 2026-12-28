import Six.Amplify

/-! Derive all the promotion steps from the individual harmonic estimates.
The input law for the older level and the mask law may be different. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open CostTrainRow (gamma)
variable {n j : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}

def Estimates (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0158:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed z ord q.r →
    ∀ v, CostTrain.Selected n q v → ¬ Gain z ord q v →
    ∀ b ∈ CostTrain.tests v, CostTrain.Valid v b →
    ∀ t : ℕ, q.k = (t:ℝ) → start n ≤ t →
    ∀ mask, Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ mask →
    ∀ μ, Accurate z ord q.r t μ →
    ∀ hb : (WalkStabiliser.ball (WalkState.metric z ord) q.r).Nonempty,
      Layers μ hb t ⌊((b.c:ℝ)/1000)*t⌋₊ (gamma (b.c/1000) (b.out/100))

theorem rows (hn : Room n) (layers : Estimates z ord) : RowStep z ord := by
  intro q good small ku rad free v selected b hb paid t ht mask acc
  by_cases gain : Gain z ord q v
  · exact Or.inl gain
  right
  obtain ⟨u,lo,_,hu,μ,orig⟩ := good.law
  have ut : u = t := Nat.cast_injective (R := ℝ) (hu.symm.trans ht)
  subst u
  have tpos : 0 < (t:ℝ) := ht ▸ q.hk
  have tp := Nat.cast_pos.mp tpos
  have one : 1 ≤ (b.c:ℝ)/1000 :=
    by linarith only [paid.row.two_p_le,paid.row.p_low,paid.row.b_le_c]
  have two : (b.c:ℝ)/1000 ≤ 2 :=
    by linarith only [paid.row.two_p_le,paid.row.b_le_c,paid.row.c_sub_p]
  have ball := show (WalkStabiliser.ball (WalkState.metric z ord) q.r).Nonempty from
    ⟨1,WalkStabiliser.ball_one _ q.hr.le⟩
  have lev := Nat.floor_le (show 0 ≤ (b.c:ℝ)/1000*t by positivity)
  refine amplify hn tp (Nat.le_floor (le_mul_of_one_le_left tpos.le one)) ?_ lev
    paid.row orig ball (layers q good small ku rad free v selected gain b hb paid t ht lo
      mask acc μ orig ball)
  have hpow := hn.power (x := 0.0158) (y := 1) (by norm_num)
  rw [rpow_one] at hpow
  have lim : 4 ≤ log (n:ℝ)^10 :=
    le_trans (by linarith only [hn.long]) (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have kt : (t:ℝ) ≤ (n:ℝ)^(0.0158:ℝ) := ht ▸ ku.trans small.le
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [lev,mul_le_mul_of_nonneg_right two tpos.le,
    Nat.one_le_cast (α := ℝ) |>.mpr tp,
    (mul_le_mul lim kt tpos.le (by positivity)).trans hpow]

end Six.Training
#print axioms Six.Training.rows
