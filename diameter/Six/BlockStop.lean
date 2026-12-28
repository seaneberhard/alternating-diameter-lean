import Six.BlockStopStage
import Six.BlockStopWord

/-!
# The two fixed-letter starts

Paper.tex 2469–2473, 2675–2704, 3230–3241. If the promotion level
reaches n^0.0105, project the current law directly. Earlier, reset
on smaller tuple sizes until projection is possible. Both arguments
charge the ordinary length of every factor of the exact routing tree.
-/

namespace Six.BlockStop
noncomputable section
open Real Babai.Alt Diameter250 OnAlt CostSaving WalkState
open RouteLate BlockStopLaw BlockStopPotential

variable {n k m : ℕ} {z : OnAlt.Vector n k} {S : Finset (A n)}
  {V : Law (A n)} {g w : A n} {s X x y : ℝ} {ord : Ordinary (A n)}

theorem outer (hn : Room n) (hm : m = ⌈(n:ℝ)^(0.04795:ℝ)⌉₊)
    (loc : Local z ord) (hs : 1 ≤ s) (hx : 1 ≤ X) (hx' : X ≤ (n:ℝ)^(1.4:ℝ))
    (hw : WalkStabiliser.len (metric z ord) w ≤ X)
    (hf : (n:ℝ)^(0.52398:ℝ) ≤ NestSquare.fixed w.val)
    (hsq : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ))
    {P : Law (A n)} (c : Conjugators z ord X (projectionSize n m 0.217) P)
    (hc : X * log (n:ℝ)^3 ≤ s * (n:ℝ)^x)
    (hL : (n:ℝ)^(2*x) * (m:ℝ) * 2^depth 2.057 m ≤ ((n:ℝ)^y)^2)
    (hD : 2 * ((n:ℝ)^x * (√(kappa n))^depth 2.057 m *
      1.629 * (m:ℝ)^(2.354225171:ℝ)) ≤ (n:ℝ)^y) :
    (n:ℝ)^(0.04795:ℝ) ≤ Training.E z ord (s * (n:ℝ)^y) := by
  have pos := hn.pos
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  obtain ⟨hm2,hlo,_,hnm⟩ := BlockStopSize.size hn hm
  obtain ⟨hk,hd⟩ := BlockStopSize.path hn hm
  have hbase : start n ≤ m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hn.start_le.trans ((pow_le_pow_right₀ hl (by decide : (5:ℕ) ≤ 10)).trans
      (hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num :
        (1:ℝ)/10^12 ≤ 0.04795)).trans hlo)))
  obtain ⟨L,given⟩ := loc w P hx hx' hbase hm.le hnm (BlockStopSize.projection hn hm)
    hw (BlockStopSize.fresh hn hm hf) hsq c
  have hC : 0 ≤ X * log (n:ℝ)^3 := mul_nonneg (zero_le_one.trans hx) (pow_nonneg hn.plus.le _)
  obtain ⟨L',data⟩ := local_data hn hm.le hnm hk (hC.trans hc) (widen given hC hc)
  have bound : ((n:ℝ)/2)^m ≤
      ((WalkStabiliser.ball (metric z ord) (s * (n:ℝ)^y)).card:ℝ) := by
    refine BlockStopVolume.volume hn (by linarith only [hm2]) hnm
      (BlockStopSize.small hn hm) hk hd (BlockStopSize.tree hn hm)
      (hC.trans hc) (by positivity) data ?_ ?_
    · rw [mul_comm (2:ℝ) x, rpow_mul pos.le, rpow_two] at hL
      rw [mul_pow,mul_pow, mul_assoc, mul_assoc, ← mul_assoc (((n:ℝ)^x) ^ (2:ℕ))]
      exact mul_le_mul_of_nonneg_left hL (sq_nonneg _)
    · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hD (zero_le_one.trans hs))
  have hi : exp 1 ≤ (n:ℝ)/2 := by
    have h := log_le_sub_one_of_pos pos
    linarith only [hn.long,h,Real.exp_one_lt_three]
  have hex : exp (m:ℝ) ≤ ((n:ℝ)/2)^m := by
    rw [← one_mul (m:ℝ),mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hi _
  have hv := (exp_le_exp.mpr hlo).trans (hex.trans bound)
  exact (le_log_iff_exp_le ((exp_pos _).trans_le hv)).mpr hv

theorem cover (hn : Room n) (hs : 1 ≤ s) (hX : X ≤ s * (n:ℝ)^x)
    (hxy : x + 1/10^12 ≤ y) : X * log (n:ℝ)^3 ≤ s * (n:ℝ)^y := by
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have hp := hn.pos
  refine (mul_le_mul_of_nonneg_right hX (by positivity)).trans ?_
  rw [mul_assoc, mul_comm ((n:ℝ)^x)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hl (by decide : (3:ℕ) ≤ 10)) (by positivity)).trans (hn.power hxy))
      (zero_le_one.trans hs)

theorem route (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) (hl : 10^9 ≤ log (log (n:ℝ)))
    (loc : Local z (ordinary hn gen)) :
    ∀ q : CostSaving.State, Training.Good z (ordinary hn gen) q →
      q.U < (n:ℝ)^(0.0158:ℝ) → M₀ * q.r ≤ (n:ℝ)^(0.71072:ℝ) →
      Training.Fixed z (ordinary hn gen) q.r →
      ∃ inc : ℝ, (q.k < (n:ℝ)^(0.0105:ℝ) → inc ≤ 0.655) ∧
        ((n:ℝ)^(0.0105:ℝ) ≤ q.k → inc ≤ 0.591) ∧
        (n:ℝ)^(0.04795:ℝ) ≤ Training.E z (ordinary hn gen) (M₀*q.r*(n:ℝ)^inc) := by
  rintro q good _ top ⟨a,ha,ne,fix⟩
  let s := M₀ * q.r
  let m := ⌈(n:ℝ)^(0.04795:ℝ)⌉₊
  let p := projectionSize n m 0.217
  have hp : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ) := BlockStopSize.projection hn rfl
  have hs : 10 ≤ s := (by norm_num [M₀] : 10 ≤ M₀).trans
    (le_mul_of_one_le_right (by norm_num [M₀]) good.size)
  have hs1 : 1 ≤ s := by linarith only [hs]
  have hf : (n:ℝ)^(0.524:ℝ) ≤ NestSquare.fixed a.val := by
    rw [NestWords.fixed_val]
    exact fix
  obtain ⟨w,hw,letters,square⟩ := BlockStopWord.late_fixed hn gen seed hs top
    ((WalkStabiliser.mem_ball _).mp ha) ne hf
  let B := s * (n:ℝ)^(0.47601:ℝ)
  have base : s ≤ B := le_mul_of_one_le_right (zero_le_one.trans hs1)
    (one_le_rpow hn.one.le (by norm_num))
  have one := hs1.trans base
  have raised' : B ≤ B * K n p := le_mul_of_one_le_right (zero_le_one.trans one) (one_le n p)
  rcases lt_or_ge q.k ((n:ℝ)^(0.0105:ℝ)) with low|high
  · obtain ⟨μ,c⟩ := supply hn gen seed hl loc good (X := s) rfl hs1 top hw letters square hp
    have room : B * K n p ≤ s * (n:ℝ)^(0.47601 + 0.064:ℝ) := by
      rw [rpow_add hn.pos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (upper hn hp) (zero_le_one.trans one)
    refine ⟨0.655,fun _ => le_rfl,fun h => (low.not_ge h).elim,?_⟩
    exact outer hn (m := m) rfl loc hs1 (one.trans raised') (raised hn hp top)
      (hw.trans raised') letters square c
      (cover hn hs1 room (by norm_num : (0.47601:ℝ) + 0.064 + 1/10^12 ≤ 0.5419))
      (BlockStopBudget.early_ordinary hn rfl) (BlockStopBudget.early_displacement hn rfl)
  · obtain ⟨μ,c⟩ := project_at hn good (hp.trans high) hp
    refine ⟨0.591,fun _ => by norm_num,fun _ => le_rfl,?_⟩
    exact outer hn (m := m) rfl loc hs1 one (raised'.trans (raised hn hp top))
      hw letters square (relax c (zero_le_one.trans hs1) base)
      (cover hn hs1 (le_refl B) (by norm_num : (0.47601:ℝ) + 1/10^12 ≤ 0.47802))
      (BlockStopBudget.ordinary hn rfl) (BlockStopBudget.displacement hn rfl)

end
end Six.BlockStop
#print axioms Six.BlockStop.route
