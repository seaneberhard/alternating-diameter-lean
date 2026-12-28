import Six.Stopped
import Six.CostTrain

/-! The saving with the actual laws. See lines 1445–1451,
3102–3159 and 3228–3241. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving RouteExitKernel
variable {n j : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q p : State}

def E (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (r : ℝ) : ℝ :=
  log ((WalkStabiliser.ball (WalkState.metric z ord) r).card : ℝ)

theorem increasing {r s : ℝ} (hr : 0 ≤ r) (le : r ≤ s) :
    E z ord r ≤ E z ord s := by
  apply log_le_log _ (Nat.cast_le.mpr (Finset.card_le_card (WalkStabiliser.ball_mono _ le)))
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,WalkStabiliser.ball_one _ hr⟩)

def Accurate (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (r : ℝ)
    (t : ℕ) (μ : Law (A n)) : Prop :=
  (∀ b, μ.mass b⁻¹ = μ.mass b) ∧
  (∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R*r^2) ∧ Energy z μ ≤ (0.999*r)^2 ∧
  (RandomPrefix.asMean μ).Mixes (Tuples n t) ((n:ℝ)^(-0.105*(t:ℝ)))

structure Good (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (q : State) : Prop where
  size : 1 ≤ q.r
  vol : q.U = E z ord q.r
  law : ∃ t : ℕ, start n ≤ t ∧ t ≤ n ∧ q.k = (t:ℝ) ∧ ∃ μ, Accurate z ord q.r t μ

def Fixed (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) (r : ℝ) : Prop :=
  ∃ g ∈ WalkStabiliser.ball (WalkState.metric z ord) (M₀*r), g ≠ 1 ∧
    (n:ℝ)^(0.524:ℝ) ≤ ((fixed g).card:ℝ)

structure Local (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) : Prop where
  route : ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0158:ℝ) →
    M₀ * q.r ≤ (n:ℝ)^(0.71072:ℝ) → Fixed z ord q.r →
    ∃ inc : ℝ, (q.k < (n:ℝ)^(0.0105:ℝ) → inc ≤ 0.655) ∧
      ((n:ℝ)^(0.0105:ℝ) ≤ q.k → inc ≤ 0.591) ∧
      (n:ℝ)^(0.04795:ℝ) ≤ E z ord (M₀*q.r*(n:ℝ)^inc)
  promote : ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0158:ℝ) → q.k ≤ q.U →
    M₀ * q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed z ord q.r →
    ∀ v, CostTrain.Selected n q v → (∀ b ∈ CostTrain.tests v, CostTrain.Valid v b) →
      ∃ t : State, Good z ord t ∧ 3 ≤ t.r/q.r ∧ t.r/q.r ≤ M₀ ∧ q.k ≤ t.k ∧
        t.r/q.r ≤ (t.U/q.U)^((v.G:ℝ)/100) * (t.k/q.k)^((v.H:ℝ)/10)

theorem stop (hn : Room n) (ini : Start (log n) p) (first : Good z ord p)
    (levels : ∀ q, Good z ord q → q.k ≤ q.U)
    (loc : Local z ord) : VolumeStop z ord := by
  have paid {q} (tr : Trajectory n p q) : M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) :=
    (tr.radius hn.one hn.long ini (by norm_num : (0:ℝ) ≤ 0.0158) (.inl le_rfl)).trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [CostOpening.T]))
  by_contra fail
  have long (i : ℕ) : ∃ q, Trajectory n p q ∧ Good z ord q ∧ (i:ℝ) * log 3 ≤ log q.r := by
    induction i with
    | zero => exact ⟨p,.start,first,by rw [ini.radius,log_exp,Nat.cast_zero,zero_mul]; positivity⟩
    | succ i ih =>
      obtain ⟨q,tr,good,hi⟩ := ih
      have r := paid tr
      have small : q.U < (n:ℝ)^(0.0158:ℝ) := by
        by_contra! big
        apply fail
        have le := (le_mul_of_one_le_left q.hr.le (by norm_num [M₀] : 1 ≤ M₀)).trans r
        exact Or.inl (big.trans (good.vol.le.trans (increasing q.hr.le le)))
      have neg : ¬ Fixed z ord q.r := by
        intro hit
        obtain ⟨inc,lo,hi',v⟩ := loc.route q good small r hit
        have hr := tr.fixed hn.one hn.long ini lo hi'
        have pos := q.hr
        have mp : 0 < M₀ := by norm_num [M₀]
        exact fail (Or.inr (v.trans (increasing (by positivity) hr.le)))
      obtain ⟨v,sel,eq,fees⟩ := CostTrain.at_state hn.one ini tr
      have lev := levels q good
      obtain ⟨t,good',lo,up,inc,step⟩ := loc.promote q good small lev r neg v sel fees
      have rad : q.r ≤ t.r := by linarith only [(le_div_iff₀ q.hr).mp lo,q.hr]
      have gain : Move (log n) q t := by
        refine ⟨lo,up,?_,inc,?_⟩
        · rw [good.vol,good'.vol]
          exact increasing q.hr.le rad
        · rw [← eq]
          exact step
      refine ⟨t,.step tr small.le (lev.trans small.le) gain,good',?_⟩
      rw [Nat.cast_succ]
      linarith only [hi,gain.radius.1]
  obtain ⟨i, hi⟩ := exists_nat_gt (0.71072 * log (n:ℝ) / log 3)
  obtain ⟨q,tr,_,low⟩ := long i
  have h := log_le_log q.hr
    ((le_mul_of_one_le_left q.hr.le (by norm_num [M₀] : 1 ≤ M₀)).trans (paid tr))
  rw [log_rpow hn.pos] at h
  rw [div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 3))] at hi
  linarith only [hi,h,low]

end Six.Training
#print axioms Six.Training.stop
