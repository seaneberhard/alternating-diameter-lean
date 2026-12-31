import Refine.Jump
import FromWord.Progress

/-!
# What happens if a centralizer is too large

We retain the current tuple law, enlarge the radius once and use
the count of new words. The tuple level does not drop.
-/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN Finset
open scoped Classical
namespace Six.WordProgress
open EarlyProgress (activeExponent)
open OnAlt CostSaving Training WalkTrainGrowth
variable {n j : ℕ} {z : OnAlt.Vector n j} {o : WalkState.Ordinary (A n)}
    {q : State} {u : A n}

structure Access (β : ℝ) (z : OnAlt.Vector n j) (o : WalkState.Ordinary (A n)) (u : A n) (ω : ℝ) : Prop where
  cash : 0 ≤ β ∧ β ≤ 0.17 ∧ (n:ℝ)^(β/5) ≤ max 1 (E z o 1)
  lower : 0.5 ≤ ω
  upper : ω ≤ 0.50691
  credit : (n:ℝ)^(2*ω-1-0.000002) ≤ max 1 (E z o ((n:ℝ)^(2.735*(2*ω-1))))
  buy : EarlyProgress.Buy n
  large : 3 ≤ (n:ℝ)^(0.00000065:ℝ)
  periods : ∀ i, (Ten.Periods.count (Fin n) u i:ℝ) ≤ (n:ℝ)^(ω:ℝ)
  fixed : ∀ g : A n, (Babai.Alt.fixed g).card = Ten.Involution.fixedCount (Fin n) g
  mask : ∃ d : Ten.Law.Gauge (A n),
    (∀ a r, 1 ≤ r → (a ∈ WalkBuild.ball z o r ↔ d.dist a ≤ r)) ∧
    EarlyProgress.HasMask (L:=alternatingGroup (Fin n)) d

theorem shifted {c : CostTrain.Price} (hc : c ∈ wordPrices) (hn : Room n) (big : 3 ≤ (n:ℝ)^(0.00000065:ℝ))
    (good : Good z o q)
    (high : (n:ℝ)^(0.0000003:ℝ)*q.U ≤ E z o ((n:ℝ)^(0.00000065:ℝ)*q.r)) :
    ∃ t, Good z o t ∧ Quick n c q t := by
  let s := (n:ℝ)^(0.00000065:ℝ)*q.r
  have longer : q.r ≤ s :=
    le_mul_of_one_le_left q.hr.le (by linarith only [big])
  have larger : q.U ≤ E z o s :=
    good.vol.le.trans (increasing q.hr.le longer)
  let t : State := ⟨s,E z o s,q.k,q.hr.trans_le longer,q.hU.trans_le larger,q.hk⟩
  obtain ⟨a,lo,top,eq,μ,acc⟩ := good.law
  have fine : Good z o t :=
    ⟨good.size.trans longer,rfl,a,lo,top,eq,μ,acc.enlarge q.hr.le longer⟩
  have rad : t.r / q.r = (n:ℝ)^(0.00000065:ℝ) := mul_div_cancel_right₀ _ q.hr.ne'
  have logeq : log t.r - log q.r = 0.00000065*log n := by
    rw [← log_div t.hr.ne' q.hr.ne',rad,log_rpow hn.pos]
  refine ⟨t,fine,(by norm_num : (2:ℝ)≤3).trans (big.trans rad.ge),by linarith only [logeq,log_pos hn.one],larger,le_rfl,?_⟩
  have comp : log ((n:ℝ)^(0.0000003:ℝ)*q.U) ≤ log t.U :=
    log_le_log (mul_pos (rpow_pos_of_pos hn.pos _) q.hU) high
  rw [log_mul (rpow_pos_of_pos hn.pos _).ne' q.hU.ne',log_rpow hn.pos] at comp
  rw [show t.k = q.k from rfl,sub_self]
  have le := mul_le_mul_of_nonneg_right (rateBound hc).2 (show 0 ≤ log t.r - log q.r by linarith only [logeq,log_pos hn.one])
  linarith only [comp,logeq,log_pos hn.one,le]

theorem guardOrJump {ω β : ℝ} {c : CostTrain.Price} (hn : Room n) (h : Access β z o u ω) (good : Good z o q)
    (gate : (n:ℝ)^(2*ω-0.999989) ≤ q.U) (free : ¬Fixed z o q.r) (hc : c ∈ wordPrices) :
    Guard z o u q c.v ∨ ∃ t, Good z o t ∧ Quick n c q t := by
  obtain ⟨d,read,σ,near,lower,pre⟩ := h.mask
  by_cases guard : Guard z o u q c.v
  · exact .inl guard
  right
  unfold Guard at guard
  push Not at guard
  obtain ⟨_,D,a,b,m,prep,s,lo,hi,big⟩ := guard
  obtain ⟨bp,bn⟩ := activeExponent hn prep
  have off (a : A n) (ha : d.dist a ≤ 2*(2*(10^40*q.r))) (ne : a ≠ 1) :
      (Ten.Involution.fixedCount (Fin n) a:ℝ) < (n:ℝ)^(0.85:ℝ) := by
    have hm : 1 ≤ M₀*q.r := one_le_mul_of_one_le_of_one_le (by norm_num [M₀]) good.size
    have mem := (read a _ hm).mpr (ha.trans (by unfold M₀; linarith only [q.hr]))
    rw [← h.fixed a]
    apply lt_of_lt_of_le _ (rpow_le_rpow_of_exponent_le hn.one.le
        (by norm_num : (0.545:ℝ) ≤ 0.85))
    exact lt_of_not_ge fun z' => free ⟨a,mem,ne,z'⟩
  have has : (WalkBuild.ball z o s).Nonempty :=
    ⟨1,WalkStabiliser.ball_one _ (q.hr.le.trans lo)⟩
  have close (a) (ha : a ∈ WalkBuild.ball z o s) :
      d.dist a ≤ 10^40*q.r := ((read a s (good.size.trans lo)).mp ha).trans hi
  obtain ⟨V,sz,vol⟩ := h.buy (L:=alternatingGroup (Fin n)) (d:=d) (σ:=σ)
    (g:=u) (b:=b) (S:=WalkBuild.ball z o s) (U:=q.U) (r:=q.r)
    bp bn h.lower (h.upper.trans (by norm_num)) h.periods gate good.size has close off near lower pre big
  have room := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (n:ℝ)^(0.00000065:ℝ) by linarith only [h.large]) good.size
  apply shifted hc hn h.large good
  apply sz.trans
  have vc : 0 < (V.card:ℝ) := by
    by_contra! neg
    rw [le_antisymm neg (Nat.cast_nonneg _),log_zero] at sz
    exact (not_le_of_gt (mul_pos (rpow_pos_of_pos hn.pos _) q.hU)) sz
  exact log_le_log vc (Nat.cast_le.mpr (card_le_card fun a ha => (read a _ room).mpr (vol a ha)))

end Six.WordProgress
end

#print axioms Six.WordProgress.shifted
#print axioms Six.WordProgress.guardOrJump
