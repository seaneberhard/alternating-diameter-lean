import Six.AmplifyAccuracy
import Six.AmplifyBase

/-! Amplify the row's harmonic estimates to the required accurate law.
The number of copies, target floor and length agree with the fee table. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt RouteExitKernel.RandomPrefix CostTrainRow
variable {n j k t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {r b c s p out : ℝ} {N : ℕ} {μ : Law (A n)}

theorem pairs_count (out : ℝ) : ∃ h : ℕ, m out = 2*h := by
  unfold m
  exact ⟨⌊0.999^2 * out^2 / 4.84⌋₊ - 1,by omega⟩

theorem restore {h : ℕ} (hn : Room n) (hk : 1 ≤ k)
    (ht : (t:ℝ) ≤ c*k) (hm : m out = 2*h) (mp : 0 < m out) :
    2 * (n:ℝ)^((t:ℝ)-k-gamma c out*k*h) ≤ (n:ℝ)^(-0.105*(t:ℝ)) := by
  have ha : gamma c out * (m out:ℝ) = 2.21*c - 1.999 :=
    div_mul_cancel₀ _ (Nat.cast_pos.mpr mp).ne'
  rw [hm,Nat.cast_mul,Nat.cast_ofNat] at ha
  have two : (2:ℝ) ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  refine (mul_le_mul_of_nonneg_right two (by positivity)).trans (hn.power ?_)
  linarith only [congrArg (fun x : ℝ => x * (k:ℝ)) ha,ht,Nat.one_le_cast (α:=ℝ) |>.mpr hk]

theorem amplify (hn : Room n) (hk : 1 ≤ k) (ht : k ≤ t) (space : t + 2 ≤ n)
    (level : (t:ℝ) ≤ c*k) (row : Valid b c s p out N)
    (hμ : Accurate z ord r k μ)
    (hb : (WalkStabiliser.ball (WalkState.metric z ord) r).Nonempty)
    (next : Layers μ hb k t (gamma c out)) :
    ∃ ν, Accurate z ord (out*r) t ν := by
  let C := unifOn _ hb
  obtain ⟨h,hm⟩ := pairs_count out
  obtain ⟨symC,shortC,ec⟩ := ball_info hb
  obtain ⟨symP,shortP,ep,mix⟩ := hμ
  obtain ⟨sym,short⟩ := AmplifyLength.bound ord μ C h symP symC shortP shortC
  have e : OnAlt.Energy z μ ≤ r^2 := by
    nlinarith only [ep,sq_nonneg r]
  have cost := AmplifyEnergy.bound (h:=h) symP symC e ec
  have dp : (asMean (μ*C)).Damps (Tuples n t) (rate n k (gamma c out)) := by
    rw [rate, ← rpow_neg hn.pos.le, ← neg_mul]
    exact layers hn hb ht space row.gamma_high.le mix next
  refine ⟨(μ^2 * C^2)^h * μ^2,sym,?_,?_,?_⟩
  · intro g hg
    apply (short g hg).trans
    have ho := row.ordinary
    rw [hm,Nat.cast_mul,Nat.cast_ofNat] at ho
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right ho.le (mul_nonneg ord.pos.le (sq_nonneg r))]
  · apply cost.trans
    have ho := row.rms
    rw [hm,Nat.cast_mul,Nat.cast_ofNat] at ho
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right ho.le (sq_nonneg r)]
  · rw [AmplifyLength.eq]
    exact (AmplifyAccuracy.bound ht space symP symC mix dp h).weaken
      (restore hn hk level hm row.m_pos)

end Six.Training
#print axioms Six.Training.amplify
