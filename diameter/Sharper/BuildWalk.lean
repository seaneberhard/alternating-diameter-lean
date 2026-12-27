import BallRows

/-!
Section 4 of towards-five.tex. Apply build to m = law(bv) on the
enlarged ball containing the products. The walk W gives the weights for
CoupledRow and dominates the forward law m term by term. The same walk
in the Babai.Law interface gives w and its non-wait part v. Thus one can
use adjoint and waiting at every tuple length without changing the walk.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.BuildWalk

section Mix
variable {X : Type*}

/-- A fair bit chooses either of two laws. -/
def half (a b : Law X) : Law X :=
  (unif Bool).bind (fun i => if i then b else a)

theorem half_ex (a b : Law X) (f : X → ℝ) :
    (half a b).ex f = (a.ex f + b.ex f)/2 := by
  rw [half, Law.ex_bind, ex_unif_bool]
  rfl

theorem half_mass (a b : Law X) (x : X) :
    (half a b).mass x = (a.mass x + b.mass x)/2 := by
  unfold Law.mass Law.pr
  rw [half_ex]

theorem half_support {a b : Law X} {T : Finset X}
    (ha : a.support ⊆ T) (hb : b.support ⊆ T) :
    (half a b).support ⊆ T := by
  intro x hx
  obtain ⟨i,_,hi⟩ := Law.mem_support_bind.mp hx
  cases i
  · exact ha hi
  · exact hb hi

end Mix

section Walk
variable {G : Type*} [Group G] {S : Finset G} {R : ℝ}

/-- Make one forward draw or its inverse, with equal probabilities. -/
def moving (m : Law G) : Law G := half m (m.map fun h => h⁻¹)

/-- With probability one half the step is the identity. -/
def step (m : Law G) : Law G := half (Law.pure 1) (moving m)

theorem moving_ex (m : Law G) (f : G → ℝ) :
    (moving m).ex f = (m.ex f + m.ex (fun h => f h⁻¹))/2 := by
  rw [moving, half_ex, Law.ex_map]

theorem step_ex (m : Law G) (f : G → ℝ) :
    (step m).ex f = (f 1 + (moving m).ex f)/2 := by
  rw [step, half_ex, Law.ex_pure]

theorem reversible (m : Law G) (f : G → ℝ) :
    (step m).ex (fun h => f h⁻¹) = (step m).ex f := by
  simp only [step_ex, moving_ex, inv_one, inv_inv]
  rw [add_comm (m.ex fun h => f h⁻¹)]

theorem dominates (m : Law G) (h : G) : m.mass h ≤ 4 * (step m).mass h := by
  rw [step, half_mass, moving, half_mass]
  linarith only [(Law.pure (1 : G)).mass_nonneg h, (m.map fun g => g⁻¹).mass_nonneg h]

theorem moving_support {m : Law G} (hm : m.support ⊆ ball S R) :
    (moving m).support ⊆ ball S R := by
  apply half_support hm
  intro h hh
  obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp hh
  exact mem_ball_inv (hm hg)

theorem step_support {m : Law G} (hm : m.support ⊆ ball S R) :
    (step m).support ⊆ ball S R := by
  classical
  refine half_support ?_ (moving_support hm)
  intro h hh
  rw [Law.mem_support, Law.mass_pure] at hh
  by_cases e : 1 = h
  · exact e ▸ one_ball S R
  simp [e] at hh

end Walk

variable {n p : ℕ} {S B : Finset (A n)} {R : ℝ}

/-- No extra word length is needed for inversion or a wait. -/
theorem build (m : Law (A n)) (_hR : 0 ≤ R) (hm : m.support ⊆ ball S R) :
    ∃ W : Law (A n), ∃ w v : Babai.Law (ball S R),
      (∀ f, W.ex f = w.mean f) ∧
      (∀ f, W.ex (fun h => f h⁻¹) = W.ex f) ∧
      (∀ h, m.mass h ≤ 4 * W.mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = (m.ex f + m.ex (fun h => f h⁻¹))/2) :=
  ⟨step m, (RandomPrefix.asMean (step m)).enlarge (step_support hm),
    (RandomPrefix.asMean (moving m)).enlarge (moving_support hm),
    fun _ => rfl, reversible m, dominates m, step_ex m, moving_ex m⟩

section Action

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X]
  {T : Finset G} {w : Babai.Law T} {W : Law G}

/-- The correlation of f and the pullback of g by h. -/
def corr (f g : X → ℝ) (h : G) := ∑ x, f x * g (h • x)

theorem pairing_as_ex (same : ∀ f, W.ex f = w.mean f) (f g : X → ℝ) :
    Babai.pairing f (w.act g) = W.ex (corr f g) := by
  unfold corr
  rw [W.ex_sum univ (fun x h => f x * g (h • x))]
  unfold Babai.pairing
  refine sum_congr rfl fun x _ => ?_
  rw [W.ex_const_mul, same]
  rfl

theorem corr_inv (f g : X → ℝ) (h : G) : corr f g h⁻¹ = corr g f h := by
  unfold corr
  rw [← Equiv.sum_comp (MulAction.toPerm h : Equiv.Perm X) (fun x => f x * g (h⁻¹ • x))]
  refine sum_congr rfl fun x _ => ?_
  change f (h • x) * g (h⁻¹ • h • x) = g x * f (h • x)
  rw [inv_smul_smul, mul_comm]

/-- Reversibility is needed here, and no spectral information is used. -/
theorem self_adjoint (same : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f : G → ℝ, W.ex (fun h => f h⁻¹) = W.ex f)
    (f g : X → ℝ) :
    Babai.pairing f (w.act g) = Babai.pairing (w.act f) g := by
  rw [pairing_as_ex same, ← rev (corr f g)]
  have e : W.ex (fun h => corr f g h⁻¹) = W.ex (corr g f) :=
    W.ex_congr (corr_inv f g)
  rw [e, ← pairing_as_ex same]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Action

theorem adjoint {w : Babai.Law B} {W : Law (A n)}
    (same : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (p : ℕ) (f g : Tuples n p → ℝ) :
    Babai.pairing f (w.act g) = Babai.pairing (w.act f) g :=
  self_adjoint same rev f g

theorem waiting {w v : Babai.Law B}
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (p : ℕ) (f : Tuples n p → ℝ) (x : Tuples n p) :
    w.act f x = (f x + v.act f x)/2 := by
  unfold Babai.Law.act
  rw [wait, one_smul]


end Diameter250.Faster.Independent.BuildWalk
end
