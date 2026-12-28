import Six.SeedBudget
import Six.SeedLength
import Six.SeedTrace
import Six.SeedEnergy
import Six.SeedScale

/-! From either stop volume to the first state. This proof uses the precise
tuple length, including the divisor (log n)², at both starts. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostWalk WalkState RouteExitKernel

variable {n k : ℕ} {S : Finset (A n)} {z : Vector n k} {V : Law (A n)} {g : A n}
  {ord : Ordinary (A n)} {a u σ : ℝ}

theorem seed_of_vol (hn : Room n) (h : SeedData S V g z)
    (hV : ∀ b, V.mass b ≠ 0 → ord.L b ≤ ord.R)
    (ha : 0.0158 ≤ a) (hb : a ≤ 0.04795) (hu : 0 ≤ u) (htop : u ≤ 1.302)
    (slack : a + 2*u + 0.000001 ≤ 2*σ) (vol : Vol z ord u a) : Seed z ord a σ u := by
  let r := (n:ℝ)^u
  have hr : 1 ≤ r := one_le_rpow hn.one.le hu
  let B := WalkStabiliser.ball (metric z ord) r
  have non : B.Nonempty := ⟨1,WalkStabiliser.ball_one _ (zero_le_one.trans hr)⟩
  have pos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr non)
  let p := unifOn B non
  have hp : p.support = B := support_unifOn _ _
  let m := 1 / (B.card:ℝ)
  have hm : m * exp ((n:ℝ)^a) ≤ 1 := by
    rw [show m = 1 / (B.card:ℝ) from rfl,div_mul_eq_mul_div,one_mul]
    exact (div_le_one pos).2 ((exp_le_exp.mpr vol).trans_eq (exp_log pos))
  have hm0 : 0 ≤ m := by unfold m; positivity
  have bound : ∀ b, p.mass b ≤ m := by
    intro b
    unfold p
    rw [mass_unifOn]
    split
    · exact le_rfl
    · exact hm0
  have both (b : A n) (hmem : b ∈ p.support) :
      D z b ≤ r ∧ ord.L b ≤ ord.R * r^2 := by
    rw [hp] at hmem
    have both : max (D z b) (√(ord.L b / ord.R)) ≤ r :=
      (WalkStabiliser.mem_ball (metric z ord)).mp hmem
    obtain ⟨hey, ho⟩ := max_le_iff.mp both
    exact ⟨hey, by rw [mul_comm, ← div_le_iff₀ ord.pos]; exact (sqrt_le_iff.mp ho).2⟩
  have disp := fun b hb => (both b hb).1
  have sep := separates hn h (d := u - 0.00005) (by linarith only [htop]) (W := p.support)
    (by rw [sub_add_cancel]; exact disp)
  obtain ⟨b,η,more,lt,third,matching,price,ratio,minimum,top⟩ :=
    SeedScale.bounds hn ha hb m hm hm0
  have hstart := hn.start_low
  have hsize := hn.size
  have gap := WeightedGap.gap_law (n := n) (b := p) (V := V) (k := start n)
    (by omega) (by omega) (by omega) more lt third matching bound sep price ratio h.law.precise
  let i := index (Block.level (log n) (initial n a))
  obtain ⟨j,time,cost,linear⟩ := budget hn ha slack i top
  have mix := RouteExit.power_mixes (by omega) (by omega) gap time
  let μ := (PowerBase.W₁ p V)^j
  have e : Energy z μ ≤ _ := (SeedEnergy.bound (j := j) z p V hr disp h.energy).trans cost
  rw [Energy,TraceFinal.energy_eq] at e
  refine ⟨minimum,vol,μ.mass,⟨μ.mass_nonneg,μ.sum_mass⟩,e,
    SeedTrace.bound hn (by omega) (by omega) μ mix,?_⟩
  intro y hy
  exact (SeedLength.bound (j := j) ord p V hr (fun b hb => (both b hb).2) hV y hy).trans
    (linear ord.R ord.pos)

theorem prepared_of_stop (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (h : SeedData S V g z) (stop : VolumeStop z (ordinary hn gen)) :
    Prepared z (ordinary hn gen) := by
  have hV : ∀ b, V.mass b ≠ 0 → (ordinary hn gen).L b ≤ (ordinary hn gen).R := by
    intro b hh
    exact (length_iff gen (by positivity : 0 ≤ (n:ℝ)^(1.626:ℝ))).mpr
      (ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (h.law.short b hh))
  rcases stop with one|two
  · exact Or.inl (seed_of_vol hn h hV (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one)
  · exact Or.inr (seed_of_vol hn h hV (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) two)

end Six.OnAlt
#print axioms Six.OnAlt.prepared_of_stop
