import Six.RouteGiven
import Six.OrbitRoots

/-!
# Fresh-letter moments for partial routing

Paper.tex lines 949–966 and 2386–2391. The minimum tuple size is already
enough to absorb the two candidates on the first exposed path. This allows
a logarithmic error tolerance without a fixed lower exponent for the number
of fixed letters.
-/

noncomputable section
namespace Six.RouteFreshMom

open Real Finset Equiv Babai.Alt Diameter250 OrbitFreshPath OrbitRoots OrbitExpose

variable {n : ℕ}

def δ (n : ℕ) : ℝ := 1 / (10000 * log (n:ℝ)^2)

/-- Uniform one- and two-path counts, before passing to the given tuple law. -/
structure Tests (w : A n) (h : ℕ) : Prop where
  first : ∀ i < h, ∀ x, (1-δ n/1000)*OrbitRoots.rate w.val ≤ uniform (root w.val i x) ∧
    uniform (root w.val i x) ≤ (1+δ n/1000)*OrbitRoots.rate w.val
  next : ∀ i < h, ∀ x y, uniform (exterior w.val i x y) ≤
    (1+δ n/1000)*OrbitRoots.rate w.val*uniform (root w.val i x)

theorem margin (hn : Room n) : OrbitMargins.Margin n (δ n) := by
  have hl := hn.plus
  have hp := hn.pos
  have hL : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  unfold δ
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_, ?_⟩
  · linarith only [one_le_pow₀ hL (n := 2)]
  · have h8 : 1000000000 ≤ log (n:ℝ)^8 :=
      (show 1000000000 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ hL (by decide))
    have h10 := hn.power (x := 0) (y := 1) (by norm_num)
    rw [rpow_zero, rpow_one, mul_one] at h10
    rw [← div_eq_mul_inv, div_le_div_iff₀ hp (by positivity)]
    linarith only [h10, mul_le_mul_of_nonneg_right h8 (sq_nonneg (log (n:ℝ)))]

theorem population (hn : Room n) {m : ℕ} {f : ℝ} (hm : start n ≤ m)
    (hf : (m:ℝ) ≤ f^2/(3*n)) :
    100 ≤ δ n * (f^2/n) := by
  have hp := hn.pos
  have hl := hn.plus
  have hstart : (1000 * log (n:ℝ))^2 ≤ (m:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hsize : 3 * (m:ℝ) ≤ f^2/n := by
    rw [le_div_iff₀ hp]
    linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 3*n)).mp hf]
  rw [δ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith only [hsize, hstart, sq_nonneg (log (n:ℝ))]

theorem moments (hn : Room n) {m h T : ℕ} {P : _root_.Law (A n)} {w : A n}
    (htn : T+2 ≤ n)
    (mix : (RouteExitTuple.asMean P).Mixes (Tuples n T) (n:ℝ)⁻¹)
    (hm : start n ≤ m) (hf : (m:ℝ) ≤ (NestSquare.fixed w.val)^2/(3*n))
    (tests : Tests w h) (roomj : ∀ i < h, 4*2^i ≤ T) (i : ℕ) (hi : i < h) :
    let M := NestSquare.fixed w.val ^ 2 / n
    (M - M*δ n/4 ≤ OrbitNear.mean (RouteConj.law P).mass (fun g => Z w.val g i) ∧
      OrbitNear.mean (RouteConj.law P).mass (fun g => Z w.val g i) ≤ 2*M) ∧
      OrbitNear.second (RouteConj.law P).mass (fun g => Z w.val g i) ≤
        M^2 + M^2*δ n/2 := by
  let μ := RouteExitTuple.asMean P
  have mar := margin hn
  have hr : 0 ≤ OrbitRoots.rate w.val := by unfold OrbitRoots.rate; positivity
  have ht : 2*2^i ≤ T := by have := roomj i hi; omega
  refine OrbitNear.concentration (NestDiagram.weights μ) (fun g => Z w.val g i)
    (fun g => used w.val g i) hn.pos (NestCodes.nonneg μ) (fun g x => near w.val g i x)
    (by positivity) mar.pos mar.cap (population hn hm hf) ?_ ?_
  · intro x
    rw [root_eq]
    exact OrbitUniform.first μ htn mix mar hr (exposed w.val i x ht) (tests.first i hi x)
  · intro x y
    rw [outside_eq, root_eq]
    exact OrbitUniform.upper μ htn mix mar hr (exposed_two w.val i x y (roomj i hi))
      (exposed w.val i x ht) (tests.next i hi x y)

end Six.RouteFreshMom
