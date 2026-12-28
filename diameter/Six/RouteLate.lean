import Six.RouteLateCost
import Six.NestSeed
import Six.WalkStateCore

/-!
# Late fixed-letter volume exit on the alternating group

We use the tuple lengths and the four weighted routes of paper.tex
2375–2463, 2634–2673 and 3244–3278. All parameters are uniform over the
certified rows. The hypothesis on the actual random routes is separate
from both the fixed-set reduction and the count of distinct words.
-/

noncomputable section
namespace Six.RouteLate

open Real Finset Diameter250 CostBounds Babai.Alt OnAlt RouteSplit

variable {n m k t : ℕ} {x s u r e d q W σ : ℝ} {z : OnAlt.Vector n k}

def projectionSize (n m : ℕ) (e : ℝ) :=
   ⌈100000 * (2:ℝ)^turns e m * log (n:ℝ)⌉₊

/-- Actual laws for a single source tuple. The target alphabet has density
at least 3/4. The two recursions use the same target and root distribution. -/
def Routed (z : OnAlt.Vector n k) (s r e d q : ℝ) (m : ℕ) : Prop :=
  ∃ (U : Finset (Fin n)) (src : Fin m ↪ Fin n), 3*n ≤ 4*U.card ∧
    ∀ y : Fin m ↪ U, ∃ (P : RouteLaw.Law (A n)) (T H S A' : ℝ) (c : RouteWeights.Costs),
      RouteLoss.Recurrence (tariff n) (depth d m) (turns e m) m T H S A' ∧
      RouteWeights.Recurrence (kappa n) (leaf n s r)
        (CostRoute.aStar e q) (CostRoute.bStar e q) (depth d m) (turns e m) 0 c ∧
      P.mean (fun w => (mistakes (fun j => w.val (src j)) (fun j => (y j).val) : ℝ)) ≤ T ∧
      0 ≤ c.T ∧ P.mean (fun w => TraceFinal.D z w ^ 2) ≤ c.T ^ 2

namespace Row
variable (h : Row x s u r e d q W σ n)
include h

theorem many (hm : m = ⌈(n:ℝ)^u⌉₊) (route : Routed z s r e d q m) :
    Many z u (displacement σ (fee r) u W) := by
  classical
  obtain ⟨U,src,card,law⟩ := route
  obtain ⟨hm2, hlo, _, hmn⟩ := h.size hm
  have hm1 : 1 ≤ (m:ℝ) := by linarith only [hm2]
  have hn := h.hn
  have hn0 := hn.pos
  have hi := hn.size
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hk := h.path hm
  have hκ : 0 < kappa n := zero_lt_one.trans_le hk.1
  have hC : 0 < leaf n s r :=
    mul_pos (zero_lt_one.trans_le h.hs) (rpow_pos_of_pos hn0 _)
  have hq := zero_lt_one.trans h.valid.weights.lam_one
  let R := leaf n s r * (√(kappa n))^depth d m * q * (m:ℝ)^W
  have hmp : 0 < m := Nat.one_le_cast.mp hm1
  have hR : 0 < R := by unfold R; positivity
  let inc : U ↪ Fin n := Function.Embedding.subtype (· ∈ U)
  let act (w : A n) (j : Fin m) := w.val (src j)
  have hU : Fintype.card (Fin n) ≤ 2 * (Fintype.card U + 1 - m) := by
    rw [Fintype.card_fin, Fintype.card_coe]; omega
  have hs : 144 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let B := univ.filter (fun w => TraceFinal.D z w ≤ 2 * R)
  have hv : exp (m:ℝ) < (B.card:ℝ) := by
    refine RouteSupply.routed_volume inc act (TraceFinal.D z) hR hmp hs hU ?_
    intro y
    obtain ⟨P,T,H,S,A',c,err,disp,he,hc,hd⟩ := law y
    exact ⟨P, he.trans (h.loss_budget hm err), hd.trans
      (pow_le_pow_left₀ hc (RouteWeights.certified_root_bound h.valid hk.1 hC.le hm1 disp) 2)⟩
  exact ⟨B, (exp_le_exp.mpr hlo).trans hv.le,
    fun g hg => (mem_filter.mp hg).2.trans (h.root_budget hm)⟩

end Row

/-- The remaining probabilistic construction. Its input is the reduced
permutation and a walk accurate on the enlarged tuple size. Its output
is a distribution of partial routes with the four local cost and error
inequalities. This makes no assumption about volume or diameter. -/
def Build (z : OnAlt.Vector n k) (s r e d q : ℝ) (m : ℕ) : Prop :=
  ∀ (w : A n) (P : Law (A n)),
    TraceFinal.D z w ≤ s * (n:ℝ)^(0.002 + fee r + 0.00001) →
    (m:ℝ) ≤ (NestSquare.fixed w.val)^2 / (3*n) →
    NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) →
    (RouteExitTuple.asMean P).Mixes (Tuples n (projectionSize n m e)) (n:ℝ)⁻¹ →
    Energy z P ≤ (50000*s)^2 →
    4*m ≤ n → (2:ℝ)^turns e m ≤ 2*(n:ℝ)^(0.0748:ℝ) →
    NestTree.Tree (depth d m) (turns e m) m →
    1 ≤ kappa n → kappa n ^ depth d m ≤ 2 →
    Routed z s r e d q m

/-- The precise marginal needed from the current block. -/
def Accurate (z : OnAlt.Vector n k) (x s : ℝ) : Prop :=
  ∀ j : ℕ, (j:ℝ) ≤ (n:ℝ)^(x - 0.00015) →
    ∃ P : Law (A n), (RouteExitTuple.asMean P).Mixes (Tuples n j) (n:ℝ)⁻¹ ∧
      Energy z P ≤ (50000*s)^2

/-- The fixed-letter exit from one row. -/
theorem late {S : Finset (A n)} {V : Law (A n)} {g a : A n}
    (hn : Room n) (seed : SeedData S V g z) (hs : 1 ≤ s)
    (limits : Limits x 0.125 u r e) (valid : CostRoute.Valid e d q u W)
    (lo : 0.71865 ≤ σ) (hi : σ ≤ 2.011) (rad : log s / log n ≤ σ + 0.00002)
    (cheap : displacement σ (fee r) u W < 2.52)
    (walk : Accurate z x s) (build : Build z s r e d q ⌈(n:ℝ)^u⌉₊)
    (ha : TraceFinal.D z a ≤ s * (n:ℝ)^(0.002:ℝ))
    (hne : a ≠ 1) (hf : (n:ℝ)^r ≤ NestSquare.fixed a.val) :
    Many z u (displacement σ (fee r) u W) := by
  have h : Row x s u r e d q W σ n := ⟨hn,limits,valid,hs,lo,rad,cheap⟩
  obtain ⟨w,hw,hwf,hw2⟩ := NestSeed.late_fixed hn seed hs rad hi limits.rho_low ha hne hf
  obtain ⟨P,hP,hE⟩ := walk (projectionSize n ⌈(n:ℝ)^u⌉₊ e) (h.projection rfl)
  obtain ⟨hk,hd⟩ := h.path rfl
  have hs' := (h.size rfl).2.2.2
  have ht := (h.turn_power rfl).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le limits.error.le)
      (by norm_num))
  exact h.many rfl (build w P hw (h.fresh_count rfl hwf) hw2 hP hE hs' ht (h.tree rfl) hk hd)

end Six.RouteLate

#print axioms Six.RouteLate.late
