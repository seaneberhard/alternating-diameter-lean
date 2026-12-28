import Six.Obstruction
import Six.CostRounded

/-! The remaining hypotheses are the opening and the one-block alternative. -/
noncomputable section
open Equiv Real GroupDiameter Babai.Alt Vtlean.NonVN Filter Diameter250
namespace Six.OnAlt
open PowerPrice TraceRegular TraceFinal CostWalk CostBounds

variable {n k : ℕ} {p : Law (A n)} {z : Vector n k}

def Early (z : Vector n k) (u d : ℝ) : Prop :=
  ∃ μ : Law (A n), Test (extend μ) u u ∧ (K μ.mass).PosSemidef ∧
    Energy z μ ≤ ((n:ℝ)^(d+0.0001))^2

def Active (z : Vector n k) (x s : ℝ) : Prop :=
  ∃ (μ : Law (A n)) (t : ℕ), x = Block.level (log n) t ∧
    PastThreshold n t ∧ PositiveDefinite (extend μ) ∧ (K μ.mass).PosSemidef ∧
    Mixes (extend μ) t ∧ Energy z μ ≤ s^2

lemma no_early (b : Barrier p z) {u d : ℝ}
    (price : 1.626 + d + CostOpening.P u < 6.218) : ¬ Early z u d := by
  rintro ⟨μ,h,pd,e⟩
  have c := b.test h pd e
  linarith only [price, c]

lemma no_terminal (hn : Room n) (b : Barrier p z) {x s : ℝ}
    (hx : 0.125 ≤ x) (hs : 0 < s) (hc : log s / log n ≤ 2.011 + 0.00002) :
    ¬ Active z x s := by
  rintro ⟨μ,t,rfl,past,pd,kpd,mix,cost⟩
  rw [Block.level,le_div_iff₀ hn.plus] at hx
  have hit : Test (extend μ) 0.125 0 := by
    refine ⟨pd, by norm_num, by norm_num, le_rfl, t, 1, past, ?_, ?_, ?_⟩
    · linarith only [hx, hn.plus]
    · rw [Nat.cast_one]
      exact one_le_rpow hn.one.le (by norm_num)
    · rwa [pow_one]
  have small : s ≤ (n:ℝ) ^ ((2.011:ℝ) + 0.0001) := by
    rw [← log_le_log_iff hs (rpow_pos_of_pos hn.pos _), log_rpow hn.pos]
    linarith only [(div_le_iff₀ hn.plus).mp hc, hn.plus]
  have co := cost.trans (pow_le_pow_left₀ hs.le small 2)
  have c := b.test (d := 2.011) hit kpd co
  linarith only [CostOpening.final_price, c]

/-- An invariant of the tuple walks and the two ways to leave a single block.
Only the lower level, trace and displacement bounds are needed at the end. -/
structure Dynamics (z : Vector n k) (Q : ℝ → ℝ → Prop) : Prop where
  first : Q (Block.level (log n) (initial n 0.0158)) ((n:ℝ)^(0.71865:ℝ)) ∨
    Q (Block.level (log n) (initial n 0.04795)) ((n:ℝ)^(1.326:ℝ))
  active : ∀ {x s}, Q x s → 0.125 ≤ x → Active z x s
  next : ∀ {x s u r e d lam W σ : ℝ}, Q x s → 0 < s → 0.01 ≤ x →
    Limits x 0.125 u r e → CostRoute.Valid e d lam u W →
    0.71865 ≤ σ → σ < 2.011 → log s / log n ≤ σ + 0.00002 →
    displacement σ (fee r) u W < 2.52 →
    Early z u (displacement σ (fee r) u W) ∨
    ∃ y, Block.Advance (index x) (log n) r x y ∧
      Q y (BlockNext.scale (index x) (index y) * s)

theorem incompatible (hn : Room n) (b : Barrier p z) {Q : ℝ → ℝ → Prop}
    (run : Dynamics z Q) : False := by
  have start := start_of_floor hn.one hn.long hn.logs run.first
  have progress : Progress Q (log n) := by
    intro x s u r e d lam W σ hq hs hx hlim valid hlo hhi price motion cheap
    exact (run.next hq hs hx hlim valid hlo hhi price motion).resolve_left (no_early b cheap)
  obtain ⟨x,s,hx,hs,hc,q⟩ := follow Q (by linarith only [hn.long]) progress start
  exact no_terminal hn b hx hs hc (run.active q hx)

/-- What remains to be constructed from short words. The inputs to the
construction contain no return-time or terminal diameter test. -/
def Construction (n : ℕ) (S : Finset (A n)) : Prop :=
  ∃ p : Law (A n), (K p.mass).PosSemidef ∧
    (∀ g, p.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(1.626:ℝ))) ∧
    ∀ {k : ℕ}, 0 < k → k ≤ Fintype.card (A n) →
      ∀ z : Vector n k, Energy z p ≤ 1 → (∃ g : A n, (n:ℝ)^(3.59:ℝ) < D z g) →
        ∃ Q, Dynamics z Q

theorem bound_of_construction :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      Construction n S → diam S ≤ (n:ℝ)^(6.22:ℝ) := by
  filter_upwards [eventually_room, obstruction] with n hn obs
  rintro S gen ⟨w,psd,short,make⟩
  by_contra! bad
  obtain ⟨k,hk,hk',z,b⟩ := obs gen bad w psd short
  obtain ⟨Q,run⟩ := make hk hk' z b.small b.large
  exact incompatible hn b run

/-- Conditional. A common prefactor for the graph and word statements. -/
theorem uniform_of_construction
    (build : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      diam S ≤ (n:ℝ)^(6.21999:ℝ) ∨ Construction n S) :
    Faster.RealBound (6.22:ℝ) := by
  apply Faster.uniform_real (by norm_num)
  filter_upwards [eventually_room, build, bound_of_construction] with n hn first finish
  intro S gen
  rcases first gen with easy|hard
  · exact easy.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  · exact finish gen hard

end Six.OnAlt
#print axioms Six.OnAlt.uniform_of_construction
