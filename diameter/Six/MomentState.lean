import Six.MomentMask
import Six.PromotionVolume

/-!
# Reduction of the training step to the masked reports

For the true short-word ball, the fixed-point alternative gives separation.
Its volume also absorbs one dummy record. The two input laws yield the
needed accuracy on every new harmonic layer. See paper lines 1504–1515,
1584–1592, 3102–3151 and 3230.
-/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.Training Six.RouteExitKernel.RandomPrefix Six.CostSaving Six.WalkStabiliser
open Six.MomentMask (mask)
open scoped Classical
namespace Six.MomentState

variable {n d k N : ℕ} {x : OnAlt.Vector n d} {ord : WalkState.Ordinary (A n)}
  {μ ν : Law (A n)} {r b c s p out : ℝ}

theorem separation (hr : 1 ≤ r) (free : ¬ Fixed x ord r) :
    ∀ y ∈ ball (WalkState.metric x ord) r, ∀ y' ∈ ball (WalkState.metric x ord) r,
      y ≠ y' → (MomentGram.fixed (y'.val⁻¹ * y.val):ℝ) ≤ (n:ℝ)^(0.524:ℝ) := by
  intro y hy y' hy' diff
  let m := WalkState.metric x ord
  have inv : len m y'⁻¹ = len m y' := TraceQuotients.ell_inv _ _ _ m.inv _
  have reach : y'⁻¹*y ∈ ball m (M₀*r) := by
    rw [mem_ball]
    refine (len_mul m (inv.trans_le ((mem_ball m).mp hy')) ((mem_ball m).mp hy)).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [M₀]) (zero_le_one.trans hr)
  have eq : MomentGram.fixed (y'.val⁻¹ * y.val) = (fixed (y'⁻¹*y)).card := by
    rw [MomentGram.fixed,Fintype.card_subtype]
    congr 1
    ext
    simp only [mem_filter,mem_univ,true_and,mem_fixed]
    rfl
  rw [eq]
  exact le_of_not_gt fun h => free ⟨_,reach,fun he => diff (inv_mul_eq_one.mp he).symm,h.le⟩

theorem card (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (hr : 1 ≤ r) (orig : Accurate x ord r k μ) :
    (n:ℝ)^((k:ℝ)/2) ≤ ((ball (WalkState.metric x ord) r).card:ℝ) := by
  let W := ball (WalkState.metric x ord) r
  obtain ⟨space,cap,huge⟩ := MomentPayment.room hn small
  have bk := MomentPayment.big hn hk
  have fit : k ≤ n := by omega
  obtain ⟨_,short,energy,mix⟩ := orig
  have hmass : 0.001 ≤ ∑ g ∈ W, μ.mass g :=
    (PromotionVolume.ball_mass hr μ short energy).trans_eq (μ.pr_mem W)
  have hcard : 0.001 ≤ (W.card:ℝ) * 2 / (n.descFactorial k:ℝ) := by
    refine hmass.trans ((sum_le_sum fun g _ =>
      PromotionVolume.tuple_mass_bound hn fit μ mix g).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_div_assoc]
  have hN : 0 < (n.descFactorial k:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr fit)
  have size : MomentWideArrow.Scale n 0 k :=
    ⟨by omega,huge,by simp; positivity,by linarith only [cap,Nat.cast_nonneg (α:=ℝ) k]⟩
  have sl : (n:ℝ)^k / 2 ≤ (n.descFactorial k:ℝ) := by
    simpa [slots] using MomentWideArrow.slot_bound size (show k ≤ 4*k by omega)
  have large : 4000*(n:ℝ)^((k:ℝ)/2) ≤ (n:ℝ)^k := by
    rw [← rpow_natCast (n:ℝ) k]
    have a : 4000 ≤ log (n:ℝ)^10 :=
      (by norm_num [MomentTraining.C₁] : 4000 ≤ MomentTraining.C₁).trans (MomentPayment.log_big hn)
    refine (mul_le_mul_of_nonneg_right a (by positivity)).trans (hn.power ?_)
    linarith only [show 200000 ≤ (k:ℝ) by exact_mod_cast bk]
  change _ ≤ (W.card:ℝ)
  linarith only [large,sl,(le_div_iff₀ hN).mp hcard]


/-- The remaining finite objects at a single row. The peak set can
depend on the tested layer, and mask probabilities are unrestricted. -/
def Reports (W : Finset (A n)) (μ ν : Law (A n)) (k : ℕ) (c p out : ℝ) : Prop :=
  ∀ l : ℕ, k < l → l ≤ ⌊c*k⌋₊ →
    let i := ⌊p*k⌋₊
    let q := ⌈CostTrainRow.z c p*k⌉₊
    ∃ F : Finset (Fin n), (n:ℝ)^(499999/1000000:ℝ) ≤ F.card ∧
      MomentPayment.tests W F (mask p μ ν) i (l-i-q) k c p out

theorem layers (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (hr : 1 ≤ r) (free : ¬ Fixed x ord r)
    (row : CostTrainRow.Valid b c s p out N)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν)
    (hb : (ball (WalkState.metric x ord) r).Nonempty)
    (data : Reports (ball (WalkState.metric x ord) r) μ ν k c p out) :
    Layers μ hb k ⌊c*k⌋₊ (CostTrainRow.gamma c out) := by
  intro l lo up
  obtain ⟨F,many,tests⟩ := data l lo up
  exact MomentPayment.layer hn hk small row F many (asMean μ) (mask p μ ν) orig.2.2.2
    (MomentMask.mixes hn hk small row rfl orig prev) hb (fun _ _ _ _ => mem_univ _)
    (separation hr free) (card hn hk small hr orig) lo up rfl rfl rfl tests

/-- The reports for the tested rows, in the precise state and growth
alternative of Training.Estimates. -/
def Batches (x : OnAlt.Vector n d) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good x ord q → q.U < (n:ℝ)^(0.0158:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed x ord q.r →
    ∀ v, CostTrain.Selected n q v → ¬ Gain x ord q v →
    ∀ b ∈ CostTrain.tests v, CostTrain.Valid v b →
    ∀ t : ℕ, q.k = (t:ℝ) → start n ≤ t →
    ∀ ν, Accurate x ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν →
    ∀ μ, Accurate x ord q.r t μ →
      Reports (ball (WalkState.metric x ord) q.r) μ ν t (b.c/1000) (b.p/10000) (b.out/100)

theorem estimates (hn : Room n) (data : Batches x ord) : Estimates x ord := by
  intro q good small ku rad free v sel ng b hb valid t ht hlow ν prev μ orig hw
  have cap : (t:ℝ) ≤ (n:ℝ)^(0.0158:ℝ) := ht ▸ ku.trans small.le
  exact layers hn hlow cap good.size free valid.row orig prev hw
    (data q good small ku rad free v sel ng b hb valid t ht hlow ν prev μ orig)

#print axioms layers
#print axioms estimates
end Six.MomentState
end
