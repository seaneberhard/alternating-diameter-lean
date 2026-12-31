import Formation.Step45
import FromWord.Jump

/-!
# Stopping the training as soon as either test fires

An infinite sequence without either exit would have bounded, increasing radii
with a uniform geometric lower bound on every increase.
The first level receives credit from the observed period counts.
-/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.FromWord
open OnAlt CostSaving RouteExitKernel Training
open WordProgress (Access)
open WordProgress (Chosen Reach Quick nextFast nextSlow column guardOrJump initialColumn)
variable {n j : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q p : State} {ω β : ℝ}

/-- Cost of all powers required by the column at the current radius. -/
def PowerBudget (z : OnAlt.Vector n j) (o : WalkState.Ordinary (A n)) (g : A n) : Prop :=
  ∀ {q : State} {v : CostTrain.Column}, √(log n) ≤ log q.r → Chosen n q v →
    WalkTrainRead.Short z o g q.r ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊

theorem chose {v : CostTrain.Column} (start : √(log n) ≤ log q.r) (sel : Chosen n q v) :
    CostTrain.Selected n q v := ⟨sel.1,(le_log_iff_exp_le q.hr).mp start⟩

theorem noTrajectory (hn : Room n) (ini : Start (log n) p) (first : Good z ord p)
    (levels : ∀ q, Good z ord q → q.k ≤ q.U)
    (samples : Samples n)
    {S : Finset (A n)} {V : Law (A n)} {g : A n}
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (seed : TrainingSeed S V g z)
    (cap : PowerCap g) (eqOrd : ord = ordinary hn gen)
    (access : Access β z ord g ω) (cheap : PowerBudget z ord g)
    (low : ∀ q : State, Good z ord q → WordProgress.Paid β n q → q.U < (n:ℝ)^(0.0241:ℝ))
    (free : ∀ q : State, Good z ord q → WordProgress.Paid β n q → ¬Fixed z ord q.r) : False := by
  have step : RowStep (WalkTrainGrowth.ReadyFor z ord g) z ord := by
    rw [eqOrd]
    exact MomentForecast.rows hn (forecasts hn gen seed cap samples
      (fun d => (access.periods d).trans (rpow_le_rpow_of_exponent_le hn.one.le
        (access.upper.trans (by norm_num)))))
  have ready {q : State} {v : CostTrain.Column} (start : √(log n) ≤ log q.r)
      (sel : Chosen n q v) (guard : WalkTrainGrowth.Guard z ord g q v) :
      WalkTrainGrowth.ReadyFor z ord g q v := ⟨guard,cheap start sel⟩
  have promote := promote_of_rows hn step
  have long (i : ℕ) : ∃ q, Reach β n ω p q ∧ Good z ord q ∧ (i:ℝ) * log 2 ≤ log q.r := by
    induction i with
    | zero => exact ⟨p,WordProgress.first hn ini access.lower access.cash.2.1,first,by rw [ini.radius,log_exp,Nat.cast_zero,zero_mul]; positivity⟩
    | succ i ih =>
      obtain ⟨q,tr,good,hi⟩ := ih
      have r := tr.paid.1
      have small := low q good tr.paid
      have neg := free q good tr.paid
      have lev := levels q good
      have price : M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) :=
        r.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [access.cash.1]))
      rcases tr.phase with ⟨tr',shut⟩|⟨opened,book⟩
      · have sel := initialColumn hn tr
        have easy : WalkTrainGrowth.Guard z ord g q CostTrain.initial :=
          fun h => (h rfl).elim
        obtain ⟨t,good',lo,up,inc,gain⟩ :=
          promote q good small lev price neg _ (chose tr.start sel) (ready tr.start sel easy) (CostTrain.availableFees _ sel.1)
        have rad : q.r ≤ t.r := by linarith only [(le_div_iff₀ q.hr).mp lo,q.hr]
        have credit (hr : (n:ℝ)^(2.735*(2*ω-1)) ≤ q.r) : (n:ℝ)^(2*ω-1-0.000002) ≤ q.U :=
          access.credit.trans (max_le tr.volume
            ((increasing (rpow_pos_of_pos hn.pos _).le hr).trans good.vol.ge))
        have cash : β*log n ≤ 5*log q.U := by
          have amount : (n:ℝ)^(β/5) ≤ q.U :=
            access.cash.2.2.trans (max_le tr.volume ((increasing zero_le_one good.size).trans good.vol.ge))
          have money := log_le_log (rpow_pos_of_pos hn.pos _) amount
          rw [log_rpow hn.pos] at money
          linarith
        have next := nextSlow hn tr credit access.upper cash tr' shut small lev lo up
          (by rw [good.vol,good'.vol];exact increasing q.hr.le rad) inc gain
        refine ⟨t,next,good',?_⟩
        rw [Nat.cast_succ]
        have h := log_le_log (by norm_num : (0:ℝ)<2) lo
        rw [log_div t.hr.ne' q.hr.ne'] at h
        linarith only [hi,h]
      obtain ⟨c,hc,sel,edge⟩ := column hn opened
      have next : ∃ t, Good z ord t ∧ Quick n c q t := by
        rcases guardOrJump hn access good opened.1 neg hc with ok | jump
        · obtain ⟨t,good',lo,up,inc,gain⟩ :=
            promote q good small lev price neg _ (chose tr.start sel) (ready tr.start sel ok) (CostTrain.availableFees _ sel.1)
          have rad : q.r ≤ t.r := by linarith only [(le_div_iff₀ q.hr).mp lo,q.hr]
          refine ⟨t,good',Quick.short hn hc lo up ?_ inc gain⟩
          rw [good.vol,good'.vol]
          exact increasing q.hr.le rad
        exact jump
      obtain ⟨t,good',move⟩ := next
      refine ⟨t,nextFast hn tr hc edge opened book small lev move,good',?_⟩
      rw [Nat.cast_succ]
      have h := log_le_log (by norm_num : (0:ℝ)<2) move.double
      rw [log_div t.hr.ne' q.hr.ne'] at h
      linarith only [hi,h]
  obtain ⟨i, hi⟩ := exists_nat_gt (0.4643 * log (n:ℝ) / log 2)
  obtain ⟨q,tr,_,low⟩ := long i
  have h := log_le_log q.hr
    ((le_mul_of_one_le_left q.hr.le (by norm_num [M₀] : 1 ≤ M₀)).trans tr.paid.1)
  rw [log_rpow hn.pos] at h
  rw [div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))] at hi
  linarith only [hi,h,low,mul_nonneg access.cash.1 (log_pos hn.one).le]


theorem discharge (hn : Room n) (samples : Samples n)
    {S : Finset (A n)} {V : Law (A n)} {g : A n}
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (seed : TrainingSeed S V g z)
    (cap : PowerCap g) (access : Access β z (ordinary hn gen) g ω)
    (cheap : PowerBudget z (ordinary hn gen) g)
    (low : ∀ q : State, Good z (ordinary hn gen) q → WordProgress.Paid β n q → q.U < (n:ℝ)^(0.0241:ℝ))
    (free : ∀ q : State, Good z (ordinary hn gen) q → WordProgress.Paid β n q → ¬Fixed z (ordinary hn gen) q.r) :
    False := by
  obtain ⟨q,ini,good⟩ := first hn gen seed
  exact noTrajectory hn ini good (levels hn) samples gen seed cap rfl access cheap low free

end Six.FromWord
end

#print axioms Six.FromWord.noTrajectory
#print axioms Six.FromWord.discharge

