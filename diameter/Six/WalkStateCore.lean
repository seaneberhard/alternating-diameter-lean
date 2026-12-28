import Six.BlockSupport
import Six.WalkRun

/-! Walk invariant for the actual alternating action. The earlier blocks
are retained so the volume of the next uniform ball follows from the
history and the two finite readings. See paper.tex 2781–2835, 3236–3246. -/

noncomputable section
namespace Six.WalkState
set_option maxHeartbeats 175000
open Real GroupDiameter Babai.Alt Diameter250 OnAlt CostWalk BlockNext
  WalkCondition WalkOrbit WalkPotential WithLp WalkRun BlockReady

/-- Ordinary word length and its scale in the combined length. -/
structure Ordinary (G : Type*) [Group G] where
  L : G → ℝ
  R : ℝ
  pos : 0 < R
  unit : L 1 = 0
  sub : ∀ g h, L (g*h) ≤ L g + L h
  inv : ∀ g, L g⁻¹ = L g

variable {n k t : ℕ} {x s ρ : ℝ} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {ν : A n → ℝ}

def metric (z : OnAlt.Vector n k) (ord : Ordinary (A n)) :
    WalkStabiliser.Metric (A n) (TraceFinal.Space (A n) k) :=
  ⟨TraceFinal.copies (A n) k, toLp 2 z, ord.L, ord.R, ord.pos, ord.unit, ord.sub, ord.inv⟩

structure State (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (x s : ℝ)
    (t : ℕ) (ν : A n → ℝ) : Prop where
  ready : Ready z x s t ν
  length : LengthBound ord.L (gram ν) (ord.R * (s^2 / d (index x)))
  support : ∀ m, m ≤ M (index x) → LengthBound (TraceFinal.D z)
    (power (gram ν) m) (s * (n : ℝ) ^ (0.002 : ℝ))
  path : ∃ i r N, Nonempty (Opening n (metric z ord) r N) ∧
    Run n (metric z ord) i r N (index x) s t

theorem inv_sub (ord : Ordinary (A n)) (g h : A n) :
    ord.L (g⁻¹ * h) ≤ ord.L g + ord.L h :=
  (ord.sub g⁻¹ h).trans_eq (by rw [ord.inv])


abbrev W (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (x s : ℝ) :=
  uniformSet (metric z ord) (index x) s

theorem W_bounds (g : A n) (hg : g ∈ W z ord x s) :
    TraceFinal.D z g ^ 2 ≤ s^2 / (D (index x)^2 * d (index x)) ∧
    ord.L g ≤ ord.R * (s^2 / (D (index x)^2 * d (index x))) := by
  have hb : max (TraceFinal.D z g) (√(ord.L g / ord.R)) ≤
      s / (D (index x) * √(d (index x) : ℝ)) := (WalkStabiliser.mem_ball (metric z ord) (r := s / (D (index x) * √(d (index x) : ℝ)))).mp hg
  have h := pow_le_pow_left₀ (le_max_of_le_left (show 0 ≤ TraceFinal.D z g from norm_nonneg _)) hb 2
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h
  refine ⟨(pow_le_pow_left₀ (show 0 ≤ TraceFinal.D z g from norm_nonneg _) (le_max_left _ (√(ord.L g / ord.R))) 2).trans h, ?_⟩
  rw [mul_comm, ← div_le_iff₀ ord.pos]
  have hr := (Real.sqrt_le_iff.mp (max_le_iff.mp hb).2).2
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hr
  exact hr

theorem ball_of_volume (hs : 0 < s)
    (hv : exp ((nu (index x)+0.0001) * (t * log (n:ℝ))) ≤ ((W z ord x s).card : ℝ)) :
    Ball z x s t (W z ord x s) := by
  have hd := d_pos (index x)
  have hD := D_pos (index x)
  refine ⟨⟨1,WalkStabiliser.ball_one (metric z ord) (by positivity)⟩,?_,hv,fun g hg => (W_bounds g hg).1⟩
  intro g hg
  apply (WalkStabiliser.mem_ball (metric z ord)).mpr
  rw [WalkStabiliser.len, TraceQuotients.ell_inv _ _ _ (metric z ord).inv]
  exact (WalkStabiliser.mem_ball (metric z ord)).mp hg

end Six.WalkState
