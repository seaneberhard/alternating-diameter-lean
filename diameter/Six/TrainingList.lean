import Six.TrainingEnvelope

/-! The logarithmic list bound with the five-step terminal sum,
short-conjugates.tex lines 1492–1498, 3101–3149. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open CostTrainRow (Row)
variable {n j t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q : State} {v : CostTrain.Column} {b : Row} {μ : Law (A n)} {D : ℝ}

theorem listBound (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0158:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    (g : TrainingTelescope.Growth b.N 10 20 q.U D)
    (err : g.A+g.B ≤ 0.000002*q.U)
    (size : ∀ i, b.N ≤ i → i ≤ b.N+205 →
      g.E i ≤ E z ord ((4.86*1.434^i-2.445)*q.r)) :
    D ≤ CostTrain.xi v b * q.U := by
  let a (i : ℕ) := CostTrainPower.term 4.86 i ((b.b:ℝ)/1000-0.00001) (v.H/10) (v.G/100)
  have each (i : ℕ) (hi : b.N ≤ i) (top : i ≤ b.N+205) : g.E i - q.U ≤ a i*q.U :=
    (sub_le_sub (size i hi top) le_rfl).trans
      (listEnvelope hn good small ku ng paid ht lo mask i hi top)
  have sum : (∑ i ∈ range 21, (1/2:ℝ)^i * (g.E (b.N+i*10) - q.U)) ≤
      (∑ i ∈ range 21, a (b.N+10*i) / 2^i) * q.U := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have il := mem_range.mp hi
    rw [Nat.mul_comm i 10,div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (each _ (by omega) (by omega)) (by positivity)
  have endterm := mul_le_mul_of_nonneg_left (each (b.N+205) (by omega) le_rfl)
    (by positivity : (0:ℝ) ≤ 11*(1/2:ℝ)^20)
  have total := g.telescope.trans (add_le_add sum endterm)
  push_cast at total
  change D ≤ (0.000002 + ((∑ i ∈ range 21, a (b.N+10*i) / 2^i) +
    11 * a (b.N+205) / 2^20) / ((b.N:ℝ)+10)) * q.U
  rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [total,mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ (b.N:ℝ)+10)]

end Six.Training
#print axioms Six.Training.listBound
