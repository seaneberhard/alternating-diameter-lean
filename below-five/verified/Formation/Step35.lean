import Formation.Step34

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/RouteExitKernel.lean -/
/-!
# Weighted tuple gap and power damping

Extracts from Sharper at af8021f for the fixed-letter exits. These use the
upstream arguments under Six.RouteExitKernel, avoiding unrelated imports
of the full diameter theorem. The EntryMix extract spells out Babai.Law
to distinguish the two law types in scope. An asterisk denotes all non-import lines.
-/

open Diameter250 Diameter250.Faster
/- Sharper/BuildWalk.lean at af8021f, lines 11-68,86-88,102-n. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Six.RouteExitKernel.BuildWalk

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

end Walk

variable {n p : ℕ} {S B : Finset (A n)} {R : ℝ}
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


end Six.RouteExitKernel.BuildWalk
end

/- Sharper/TupleSpectrum.lean at af8021f, lines *. -/
/-!
# An attained gap on each tuple action

In Section 4 take X to be the ordered injective j-tuples, and W the
symmetric lazy walk. The Rayleigh maximum on the centred unit sphere
simultaneously gives a test for all centred functions at degree j and
a nonzero eigenfunction to split into rows. No laziness or strict gap
is assumed here. The variational proof uses the counting norm throughout.
-/

noncomputable section
open Real Finset Babai Babai.Alt
namespace Six.RouteExitKernel.TupleSpectrum

section Variational

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B : Finset G} {W : Babai.Law B}

private theorem sphere_nonempty (size : 2 ≤ Fintype.card X) :
    {f : X → ℝ | centered f ∧ energy f = 1}.Nonempty := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp size
  let u := fun x : X => (if x = a then (1:ℝ) else 0) - (if x = b then 1 else 0)
  have hu : centered u := by simp [centered, u, sum_sub_distrib]
  have he : 0 < energy u := by
    apply lt_of_lt_of_le _ (coord_sq u a)
    simp [u, hab]
  exact ⟨_, Babai.Law.normalize u hu he⟩

/-- Homogeneity extends the extremal bound to every centred vector. -/
private theorem homogeneous_bound {r : ℝ}
    (upper : ∀ g : X → ℝ, centered g → energy g = 1 → pairing g (W.act g) ≤ r)
    (g : X → ℝ) (hg : centered g) : pairing g (W.act g) ≤ r * energy g := by
  rcases (energy_nonneg g).eq_or_lt with e | e
  · have hz := energy_zero e.symm
    rw [hz]
    simp [pairing, energy]
  obtain ⟨ha, hb⟩ := Babai.Law.normalize g hg e
  have bound := upper _ ha hb
  have scale (a : ℝ) :
      pairing (fun x => a * g x) (W.act (fun x => a * g x)) =
        a ^ 2 * pairing g (W.act g) := by
    have step : W.act (fun x => a * g x) = fun x => a * W.act g x :=
      funext fun x => W.scale a (fun h => g (h • x))
    rw [step, pairing, pairing, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [scale, inv_pow, sq_sqrt e.le, inv_mul_le_iff₀ e, mul_comm] at bound
  exact bound

/-- At equality, perturb by an arbitrary centred direction. The linear
coefficient vanishes, so the centred residual is orthogonal to itself. -/
theorem eigen_of_equality {r : ℝ} {f : X → ℝ}
    (adj : ∀ u v : X → ℝ, pairing u (W.act v) = pairing (W.act u) v)
    (upper : ∀ g : X → ℝ, centered g → pairing g (W.act g) ≤ r * energy g)
    (hf : centered f) (tight : pairing f (W.act f) = r * energy f) :
    W.act f = r • f := by
  have polar (g : X → ℝ) (hg : centered g) : pairing (W.act f) g = r * pairing f g := by
    apply sub_eq_zero.mp
    apply linear_term (sub_nonneg.mpr (upper g hg))
    intro t
    have h := upper _ (hf.add_multiple hg t)
    rw [W.act_linear, energy_sum] at h
    have expand :
        pairing (fun x => f x + t * g x) (fun x => W.act f x + t * W.act g x) =
          pairing f (W.act f) + t * pairing f (W.act g) +
            t * pairing (W.act f) g + t ^ 2 * pairing g (W.act g) := by
      simp only [pairing, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [expand, tight, adj f g] at h
    linarith only [h]
  let z := fun x => W.act f x + (-r) * f x
  have hz : centered z := (W.act_centered hf).add_multiple hf (-r)
  have vanish : energy z = 0 := by
    have eq : pairing z z = pairing (W.act f) z - r * pairing f z := by
      simp only [z, pairing, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [← pairing_self, eq, polar z hz, sub_self]
  ext x
  have h := congrFun (energy_zero vanish) x
  change W.act f x + (-r) * f x = 0 at h
  change W.act f x = r * f x
  linarith only [h]

end Variational

variable {n : ℕ} {B : Finset (A n)}

/-- The optimal centred Rayleigh gap, attained by a nonzero eigenfunction.
Its sign and size can then be treated by the row induction in BallRows. -/
theorem exists_gap {X : Type} [Fintype X] [MulAction (A n) X] {W : Babai.Law B}
    (adj : ∀ f g : X → ℝ, Babai.pairing f (W.act g) = Babai.pairing (W.act f) g)
    (size : 2 ≤ Fintype.card X) :
    ∃ d : ℝ, (∀ f : X → ℝ, Babai.centered f →
        Babai.pairing f (W.act f) ≤ (1-d) * Babai.energy f) ∧
      ∃ f : X → ℝ, Babai.centered f ∧ f ≠ 0 ∧ W.act f = (1-d) • f := by
  have cont : Continuous (fun f : X → ℝ => pairing f (W.act f)) :=
    continuous_finsetSum _ fun x _ =>
      (continuous_apply x).mul ((continuous_apply x).comp W.act_continuous)
  obtain ⟨f, hf, hm⟩ :=
    compact_centered.exists_isMaxOn (sphere_nonempty size) cont.continuousOn
  have upper : ∀ g : X → ℝ, centered g → pairing g (W.act g) ≤
      pairing f (W.act f) * energy g :=
    homogeneous_bound fun g hg he => hm (show g ∈ {u : X → ℝ | centered u ∧ energy u = 1}
      from ⟨hg, he⟩)
  have nz : f ≠ 0 := by
    intro hz
    have e := hf.2
    simp [hz, energy] at e
  refine ⟨1 - pairing f (W.act f), ?_⟩
  rw [sub_sub_cancel]
  exact ⟨upper, f, hf.1, nz, eigen_of_equality adj upper hf.1 (by rw [hf.2, mul_one])⟩


end Six.RouteExitKernel.TupleSpectrum
end

/- Sharper/JointWords.lean at af8021f, lines 15-27,103-n. -/
noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN
namespace Six.RouteExitKernel.JointWords

variable {n : ℕ} {S B : Finset (A n)} {u : ℕ} {P : Finset (Fin n)}

/-- Express the auxiliary word law in the finite probability interface. -/
def words (μ : Babai.Law B) : Law (A n) :=
  Law.ofFinset B μ.weight (fun v _ => μ.weight_nonneg v) μ.sum_weight

lemma words_ex (μ : Babai.Law B) (f : A n → ℝ) : (words μ).ex f = μ.mean f :=
  (μ.weighted f).symm

end Six.RouteExitKernel.JointWords
end

/- Sharper/Opening.lean at af8021f, lines 6-11,26-46,67-n. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Six.RouteExitKernel.Opening
open JointWords

variable {n k : ℕ} {S B : Finset (A n)} {r H : ℝ}
def Maximal (w : Babai.Law B) (k : ℕ) (d : ℝ) : Prop :=
  (∀ f : Tuples n k → ℝ, Babai.centered f →
    Babai.pairing f (w.act f) ≤ (1-d)*Babai.energy f) ∧
  ∃ f : Tuples n k → ℝ, Babai.centered f ∧ f ≠ 0 ∧ w.act f = (1-d) • f

theorem spectrum {w : Babai.Law B} {W : Law (A n)}
    (same : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f) :
    ∃ gap : ℕ → ℝ, ∀ k, 1 ≤ k → k < n → Maximal w k (gap k) := by
  have each : ∀ k : ℕ, ∃ d : ℝ, 1 ≤ k → k < n → Maximal w k d := by
    intro p
    by_cases good : 1 ≤ p ∧ p < n
    · have size : 2 ≤ Fintype.card (Tuples n p) := by
        rw [tuple_card]
        apply le_trans _ (Nat.pow_sub_le_descFactorial n p)
        exact (show 2 ≤ n+1-p by omega).trans (Nat.le_self_pow (by omega : p ≠ 0) _)
      obtain ⟨d,h⟩ := TupleSpectrum.exists_gap (BuildWalk.adjoint same rev p) size
      exact ⟨d, fun _ _ => h⟩
    · exact ⟨0,fun lo hi => (good ⟨lo,hi⟩).elim⟩
  exact Classical.axiomOfChoice each

end Six.RouteExitKernel.Opening
end

/- Sharper/OpenGap.lean at af8021f, lines 12-117,149-n. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
open Babai (pairing energy centered pairing_self pairing_sq energy_nonneg)
namespace Six.RouteExitKernel.OpenGap

section Actions
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B C : Finset G} {μ : Babai.Law B} {w v : Babai.Law C} {m β : Law G}

private def correlation (f g : X → ℝ) (h : G) : ℝ :=
  ∑ x, f x * g (h • x)

private lemma mean_correlation (μ : Babai.Law B) (f g : X → ℝ) :
    pairing f (μ.act g) = μ.mean (correlation f g) := by
  unfold correlation pairing
  rw [μ.linear_sum univ (fun x h => f x * g (h • x))]
  exact sum_congr rfl fun x _ => (μ.scale (f x) (fun h => g (h • x))).symm

private lemma correlation_inv (f g : X → ℝ) (h : G) :
    correlation f g h⁻¹ = correlation g f h := by
  refine Fintype.sum_equiv (MulAction.toPerm h⁻¹ : Equiv.Perm X) _ _ fun x => ?_
  change f x * g (h⁻¹ • x) = g (h⁻¹ • x) * f (h • h⁻¹ • x)
  rw [smul_inv_smul,mul_comm]

private lemma lazy_formula
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f g : X → ℝ) :
    pairing f (w.act g) =
      (pairing f g + (m.ex (correlation f g) + m.ex (correlation g f))/2)/2 := by
  have iden : correlation f g (1:G) = pairing f g := by
    simp only [correlation,pairing,one_smul]
  have rev : (fun h : G => correlation f g h⁻¹) = correlation g f :=
    funext (correlation_inv f g)
  rw [mean_correlation,hw,hv,iden,rev]

omit [Fintype X] in
/-- This identity holds on every tuple action for the same lazy law. -/
theorem wait
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (f : X → ℝ) (x : X) :
    w.act f x = (f x + v.act f x)/2 := by
  rw [Babai.Law.act,hw,one_smul]
  rfl

/-- Self-adjointness needed both for the tuple spectrum and for the last
conversion from a Rayleigh bound to contraction. -/
theorem adjoint
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f g : X → ℝ) : pairing f (w.act g) = pairing (w.act f) g := by
  have comm (s t : X → ℝ) : pairing s t = pairing t s :=
    sum_congr rfl fun x _ => mul_comm (s x) (t x)
  rw [comm (w.act f) g,lazy_formula hw hv,lazy_formula hw hv,comm g f,
    add_comm (m.ex (correlation g f))]

/-- Left multiplication by a fixed b acts on the test before μ acts.
It preserves the mean and the counting energy exactly. -/
private theorem left_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : μ.Damps X (ρ^2))
    (f : X → ℝ) (hf : centered f) (b : G) :
    μ.mean (fun a => correlation f f (b*a)) ≤ ρ * energy f := by
  let g := fun x => f (b • x)
  have hg : centered g := (Equiv.sum_comp (MulAction.toPerm b) f).trans hf
  have eg : energy g = energy f :=
    Equiv.sum_comp (MulAction.toPerm b) (fun x => f x ^ 2)
  have eq : (fun a => correlation f f (b*a)) = correlation f g := by
    funext a
    simp only [correlation,g,mul_smul]
  rw [eq,← mean_correlation]
  apply le_of_sq_le_sq _ (mul_nonneg hρ (energy_nonneg _))
  apply (pairing_sq f (μ.act g)).trans
  apply (mul_le_mul_of_nonneg_left (hd g hg) (energy_nonneg f)).trans
  rw [eg]
  exact le_of_eq (by ring)

/-- A centred singular norm at most ρ gives lazy Rayleigh gap (1-ρ)/2.
Any law β for the independent left multiplier is allowed. -/
theorem opening_of_damps {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : μ.Damps X (ρ^2))
    (hm : ∀ φ : G → ℝ, m.ex φ = β.ex (fun b => μ.mean fun a => φ (b*a)))
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f : X → ℝ) (hf : centered f) :
    pairing f (w.act f) ≤ (1-(1-ρ)/2) * energy f := by
  have bound : m.ex (correlation f f) ≤ ρ * energy f := by
    rw [hm]
    exact β.ex_le_const (left_bound hρ hd f hf)
  rw [lazy_formula hw hv,pairing_self]
  linarith only [bound]

/-- Apply to the second component of Opening.Maximal to compare the
attained gap with any lower bound proved by a Rayleigh inequality. -/
theorem le_gap {δ d : ℝ}
    (bound : ∀ f : X → ℝ, centered f → pairing f (w.act f) ≤ (1-δ) * energy f)
    (attained : ∃ f : X → ℝ, centered f ∧ f ≠ 0 ∧ w.act f = (1-d) • f) :
    δ ≤ d := by
  obtain ⟨f,hf,nz,eig⟩ := attained
  have pos : 0 < energy f :=
    lt_of_le_of_ne (energy_nonneg f) fun hz => nz (Babai.energy_zero hz.symm)
  have eq : pairing f ((1-d) • f) = (1-d) * energy f := by
    rw [pairing,energy,mul_sum]
    exact sum_congr rfl fun x _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
  have h := bound f hf
  rw [eig,eq] at h
  linarith only [(mul_le_mul_iff_left₀ pos).mp h]

end Actions
end Six.RouteExitKernel.OpenGap
end

/- Sharper/PowerBase.lean at af8021f, lines 4-34,45-n. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Six.RouteExitKernel.PowerBase
open BuildWalk

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

def conv (μ ν : Law G) : Law G :=
  μ.bind fun g => ν.map fun h => g * h

def walk (μ : Law G) : ℕ → Law G
  | 0 => Law.pure 1
  | j+1 => conv μ (walk μ j)

def Symm (μ : Law G) : Prop :=
  ∀ f : G → ℝ, μ.ex (fun g => f g⁻¹) = μ.ex f

def D (μ : Law G) (f : X → ℝ) : ℝ :=
  Babai.energy f - μ.ex (corr f f)

def Gap (μ : Law G) (X : Type*) [Fintype X] [MulAction G X] (d : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, f x) = 0 → d * Babai.energy f ≤ D μ f

def M (ζ τ : Law G) : Law G := half (Law.pure 1) (half ζ τ)
def W₀ (b V : Law G) : Law G := step (half b V)
def W₁ (b V : Law G) : Law G := step (conv b V)

theorem conv_ex (μ ν : Law G) (f : G → ℝ) :
    (conv μ ν).ex f = μ.ex (fun g => ν.ex (fun h => f (g * h))) := by
  simp only [conv, Law.ex_bind, Law.ex_map]

end Six.RouteExitKernel.PowerBase
end

/- Sharper/WeightedBase.lean at af8021f, lines *. -/
/-!
The kernel used in the weighted row argument. The first law is arbitrary.
Keeping the auxiliary draw outermost makes the prefix coupling explicit.
-/
noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical

namespace Six.RouteExitKernel.WeightedBase
open RandomPrefix Exceptional

variable {n : ℕ} {B : Finset (A n)}

def forward (b : Law (A n)) (μ : Babai.Law B) : Law (A n) :=
  (JointWords.words μ).bind fun v => b.map fun g => g * v

def trans (b : Law (A n)) (μ : Babai.Law B) (u : ℕ) : Kernel n :=
  NestedTest.actual
    (fun U => Resample.joint b (Resample.restrict (fun g : A n => g.val) U))
    (fun a => (relative a).val) μ u

def bad (b : Law (A n)) (μ : Babai.Law B) (u p : ℕ) : Finset (Tuples n p) :=
  univ.filter fun z => fails (trans b μ u) (underlying z)

/-- Data for a consecutive pair of maximal gaps. The eigenvector either
has a nonzero prefix projection or yields centred rows with a common coupling. -/
def Rows (b : Law (A n)) (μ : Babai.Law B) (u p : ℕ) (d e : ℝ) : Prop :=
  d ≤ e ∨ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (W : Law (A n)) (σ : A n → Equiv.Perm (Tuples n p))
    (U : A n → E →ₗᵢ[ℝ] E) (x : Tuples n p → E),
    RowGap.Eigen W.mass σ U x (1-e) ∧ (∃ i, x i ≠ 0) ∧ RowGap.Poincare W.mass σ d ∧
    ∀ z, x z ≠ 0 → BallRows.CoupledRow (trans b μ u) (underlying z) W
      (RowGap.angular W.mass σ U x z)


end Six.RouteExitKernel.WeightedBase
end

/- Sharper/WeightedDiagonal.lean at af8021f, lines *. -/
/-!
# Diagonal mass under weighted resampling

Each occupied fibre contributes at most the largest atom of the source law.
-/

noncomputable section

open Finset
namespace Six.RouteExitKernel.WeightedDiagonal

variable {W V : Type*}

theorem diagonal_support (μ : Law W) (f : W → V) (m : ℝ) (bound : ∀ w, μ.mass w ≤ m) :
    (Resample.joint μ f).pr (fun z => z.1 = z.2) ≤ (μ.map f).support.card * m := by
  rw [Resample.diagonal]
  calc
    _ ≤ (μ.map f).ex (fun v => m / (μ.map f).mass v) := by
      rw [Law.ex_map]
      exact μ.ex_mono fun w =>
        div_le_div_of_nonneg_right (bound w) ((μ.map f).mass_nonneg (f w))
    _ = ∑ _v ∈ (μ.map f).support, m := by
      rw [Law.ex_eq_sum_support]
      exact sum_congr rfl fun v hv => mul_div_cancel₀ _ (Law.mem_support.mp hv)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem diagonal (μ : Law W) (f : W → V) [Fintype V] (m : ℝ) (bound : ∀ w, μ.mass w ≤ m) :
    (Resample.joint μ f).pr (fun z => z.1 = z.2) ≤ Fintype.card V * m := by
  obtain ⟨w, _⟩ := μ.support_nonempty
  exact (diagonal_support μ f m bound).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      ((μ.mass_nonneg w).trans (bound w)))


end Six.RouteExitKernel.WeightedDiagonal
end

/- Sharper/WeightedLetters.lean at af8021f, lines *. -/
/-!
# Resampling a weighted permutation law on specified letters

The restriction of an alternating permutation to U is an injection.
A bound on the mass of each permutation therefore controls the collision
probability by the number of injections times that bound.
-/

noncomputable section

open Babai.Alt
namespace Six.RouteExitKernel.WeightedLetters

variable {n : ℕ}

def sample (b : Law (A n)) (U : Finset (Fin n)) : Law (A n × A n) :=
  Resample.joint b (Resample.restrict (fun g : A n => g.val) U)

theorem coupling (b : Law (A n)) (U : Finset (Fin n)) :
    (sample b U).IsCoupling b b :=
  Resample.coupling b (Resample.restrict (fun g : A n => g.val) U)

theorem support (b : Law (A n)) (U : Finset (Fin n)) :
    ∀ z ∈ (sample b U).support, z.1 ∈ b.support ∧ z.2 ∈ b.support ∧
      ∀ i ∈ U, z.1.val i = z.2.val i := by
  rintro ⟨x,y⟩ hz
  unfold sample at hz
  obtain ⟨hx,hy,he⟩ := Resample.mem_joint.mp hz
  exact ⟨hx,hy,fun i hi => DFunLike.congr_fun he ⟨i,hi⟩⟩

theorem on_letters (b : Law (A n)) (m : ℝ) (bound : ∀ g, b.mass g ≤ m)
    (U : Finset (Fin n)) :
    let π := sample b U
    π.IsCoupling b b ∧
    (∀ z ∈ π.support, z.1 ∈ b.support ∧ z.2 ∈ b.support ∧ ∀ i ∈ U, z.1.val i = z.2.val i) ∧
    π.pr (fun z => z.1 = z.2) ≤ (n.descFactorial U.card : ℝ) * m ∧
    π.pr (fun z => z.1 = z.2) ≤ (n : ℝ) ^ U.card * m := by
  have h := WeightedDiagonal.diagonal b (Resample.restrict (fun g : A n => g.val) U) m bound
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] at h
  refine ⟨coupling b U, support b U, h, h.trans ?_⟩
  rw [← Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _))
    ((b.mass_nonneg 1).trans (bound 1))


end Six.RouteExitKernel.WeightedLetters
end

/- Sharper/WeightedLower.lean at af8021f, lines *. -/
/-!
The weighted Haar estimate for the prefix argument in Section 4.
The diagonal probability is averaged over all u-sets, before the
prefix is specified. An upper bound on the atom masses yields one
sufficient estimate for this average.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Six.RouteExitKernel.WeightedLower
open RandomPrefix WeightedLetters

variable {n u : ℕ} {m : ℝ}

theorem lower_of_diagonal (b : Law (A n)) (hu : u ≤ n)
    (diag : avg (layer (Fin n) u) (fun U => (sample b U).pr (fun p => p.1 = p.2)) ≤ 1/6)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample b) (fun a => (relative a).val) u P x y := by
  refine resampled_lower (L := sample b) (Nest.above_ready hp hu) ?_ ?_ diag hx hy ne
  · exact fun U _ a ha => (WeightedLetters.support b U a ha).2.2
  · intro U _ a ha diff
    obtain ⟨h₁,h₂,_⟩ := WeightedLetters.support b U a ha
    have hm := moving a.1 h₁ a.2 h₂ diff
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5), mul_comm] at hm
    change n ≤ 5 * (a.2⁻¹ * a.1).val.support.card
    exact_mod_cast hm

theorem lower (b : Law (A n)) (hu : u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample b) (fun a => (relative a).val) u P x y := by
  refine lower_of_diagonal b hu ?_ moving P hp x hx y hy ne
  rw [as_law (Nest.layer_ready hu)]
  apply Babai.Law.cap
  intro U hU
  have h := (WeightedLetters.on_letters b m bound U).2.2.2
  rw [layer_mem.mp hU] at h
  exact h.trans matching

end Six.RouteExitKernel.WeightedLower
end

/- Sharper/WeightedCouple.lean at af8021f, lines *. -/
/-!
Weighted resampling for the prefix step of smaller-balls.
The pair is drawn on the restriction to vD. Both products with the
same auxiliary word v have law bV₁ and agree on the prescribed prefix.
Neither a bound on the largest atom of b nor symmetry is needed here.
-/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN
namespace Six.RouteExitKernel.WeightedCouple
open JointWords (words words_ex)

variable {n u : ℕ} {B : Finset (A n)} {P : Finset (Fin n)}

/-- The outer set may have any law for the marginal identities. -/
def draw (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n))) :
    Law (Finset (Fin n) × A n × A n × A n) :=
  ν.bind fun D => (words μ).bind fun v =>
    (WeightedLetters.sample b (Nest.rename v.val D)).map fun t => (D,v,t)

lemma draw_map (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (q : A n × A n → A n)
    (hq : ∀ U, (WeightedLetters.sample b U).map q = b) :
    (draw b μ ν).map (fun o => q o.2.2 * o.2.1) = WeightedBase.forward b μ := by
  rw [draw, Law.bind_map]
  refine Eq.trans ?_ (ν.bind_const (WeightedBase.forward b μ))
  apply ν.bind_congr
  intro D
  rw [Law.bind_map]
  apply (words μ).bind_congr
  intro v
  exact congrArg (fun ρ : Law (A n) => ρ.map (fun g => g * v)) (hq (Nest.rename v.val D))

lemma draw_agrees (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (hν : ∀ D ∈ ν.support, P ⊆ D) :
    ∀ o ∈ (draw b μ ν).support, ∀ i ∈ P,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i := by
  intro o ho
  obtain ⟨D,hD,hv⟩ := Law.mem_support_bind.mp ho
  obtain ⟨v,_,ht⟩ := Law.mem_support_bind.mp hv
  obtain ⟨t,hs,rfl⟩ := Law.mem_support_map.mp ht
  intro i hi
  exact (WeightedLetters.support b (Nest.rename v.val D) t hs).2.2 (v.val i)
    ((Nest.renamed_mem _ _ _).mpr (hν D hD hi))

lemma draw_trans (b : Law (A n)) (μ : Babai.Law B) (h : (above u P).Nonempty)
    (i j : Fin n) :
    WeightedBase.trans b μ u P i j = (draw b μ (unifOn (above u P) h)).pr
      (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  rw [WeightedBase.trans, NestedTest.actual, avg, draw, Law.pr_bind, ex_unifOn, ← inv_mul_eq_div]
  apply congrArg ((↑(above u P).card : ℝ)⁻¹ * ·)
  apply sum_congr rfl
  intro D _
  rw [Law.pr_bind, words_ex]
  apply μ.congr
  intro v _
  exact NestedTest.resample_eq (WeightedLetters.sample b) i j (Nest.rename v.val D) v.val

/-- One joint law realizes the common marginal and every entry of the prefix kernel. -/
theorem couple (b : Law (A n)) (μ : Babai.Law B) (hp : P.card ≤ u) (hu : u ≤ n) :
    ∃ J : Law (Finset (Fin n) × A n × A n × A n),
      J.map (fun o => o.2.2.1 * o.2.1) = WeightedBase.forward b μ ∧
      J.map (fun o => o.2.2.2 * o.2.1) = WeightedBase.forward b μ ∧
      (∀ o ∈ J.support, ∀ i ∈ P, (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i) ∧
      ∀ i j : Fin n, WeightedBase.trans b μ u P i j =
        J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  have h := Nest.above_ready hp hu
  let ν := unifOn (above u P) h
  refine ⟨draw b μ ν, draw_map b μ ν Prod.fst (fun U => (WeightedLetters.coupling b U).1),
    draw_map b μ ν Prod.snd (fun U => (WeightedLetters.coupling b U).2),
    draw_agrees b μ ν ?_, draw_trans b μ h⟩
  intro D hD
  rw [support_unifOn] at hD
  exact (above_mem.mp hD).2

end Six.RouteExitKernel.WeightedCouple
end

/- Sharper/WeightedRows.lean at af8021f, lines *. -/
/-!
The row construction of §4 for a weighted first factor. Its distribution
enters only through domination of the forward law and the coupled draws.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN

namespace Six.RouteExitKernel.WeightedRows
open Opening (Maximal)
open IdentifyRow

variable {n p u : ℕ} {B C : Finset (A n)}

theorem make_rows {b : Law (A n)} {μ : Babai.Law B} {W : Law (A n)} {w : Babai.Law C}
    (agree : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (dom : ∀ h, (WeightedBase.forward b μ).mass h ≤ 4 * W.mass h)
    (hp : p ≤ u) (hu : u < n) {d e : ℝ}
    (prev : Maximal w p d) (curr : Maximal w (p+1) e) :
    WeightedBase.Rows b μ u p d e := by
  obtain ⟨f,hf,ne,he⟩ := curr.2
  rcases SplitEigen.split W w agree rev prev.1 f hf ne he (by omega) with h |
    ⟨row,nonzero,off,center,coord⟩
  · exact Or.inl h
  let x : Tuples n p → E n := fun z => WithLp.toLp 2 (row z)
  right
  refine ⟨E n, inferInstance, inferInstance, W, act, rot, x, ?_, ?_,
    PrefixVariance.poincare agree prev.1 (by omega) (fun _ _ => rfl), ?_⟩
  · intro z
    ext i
    let ev : E n →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) i
    change ev (∑ h, W.mass h • rot h (x ((act h).symm z))) = ev ((1-e) • x z)
    rw [map_sum,map_smul]
    simp only [map_smul,smul_eq_mul]
    have h := coord z i
    rw [Law.ex_eq_sum_mass] at h
    exact h
  · obtain ⟨z,i,h⟩ := nonzero
    exact ⟨z,fun q => h (congrArg (fun y : E n => y i) q)⟩
  · intro z nz
    obtain ⟨J,left,right,same,kernel⟩ := WeightedCouple.couple (P:=Exceptional.underlying z) b μ
      (by rw [Exceptional.underlying_card]; exact hp) hu.le
    exact identify (T:=WeightedBase.trans b μ u) (x:=x) off center nz J _ W
      left right same kernel dom


end Six.RouteExitKernel.WeightedRows
end

/- Sharper/WeightedStep.lean at af8021f, lines *. -/
/-!
Weighted resampling in the variable-exponent row argument.
The atom bound and the separation of distinct supporting words enter
only through the Haar lower bound. The nested-set comparison and the
exceptional-row estimate have the same constants as in FlexRows.
-/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Six.RouteExitKernel.WeightedStep
open RandomPrefix Exceptional WeightedBase

variable {n k p u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {b : Law (A n)} {m η a : ℝ}

/-- The number of exceptional ordered prefixes for a weighted source law. -/
theorem few_power (hn : 16 ≤ n) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η)) :
    ((bad b μ u p).card : ℝ) ≤ 84 * (n:ℝ)^(3-a) * Fintype.card (Tuples n p) := by
  have np : 0 < n := by omega
  have range : Nest.Range n k p u (k-1) := ⟨hn, kn, hp, pu, by omega, by omega⟩
  have rate := NestedTest.rate_bound np hk ratio low (by rwa [mul_comm η])
  have comp := fun x y => (NestedTest.comparison (WeightedLetters.sample b)
    (fun c => (relative c).val) range mix x y).trans rate
  have haar := fun P (hP : P ∈ layer (Fin n) p) =>
    WeightedLower.lower b (by omega) matching bound moving P ((layer_mem.mp hP).le.trans pu.le)
  have base := exceptional_count np (show p ≤ n by omega) comp haar
  have eq : 42 * (n:ℝ)^3 * (2*(n:ℝ)^(-a)) = 84 * (n:ℝ)^(3-a) := by
    rw [sub_eq_add_neg, rpow_add (Nat.cast_pos.mpr np), rpow_ofNat]
    ring
  rw [eq] at base
  exact base

/-- Pass from any exceptional-prefix count to the gap estimate. -/
theorem of_count {D d e : ℝ} (hn : 0 < n) (half : 2*p ≤ n) (hD : 0 ≤ D)
    (count : ((bad b μ u p).card : ℝ) ≤ D * Fintype.card (Tuples n p))
    (hd : 0 ≤ d) (rows : Rows b μ u p d e) :
    min (1/448) ((1-4*D)*d) ≤ e := by
  apply GapChain.either_row hd hD
  rcases rows with h | ⟨E,hE,iE,W,σ,U,x,eig,ne,prev,ang⟩
  · exact Or.inl h
  right
  have r := RowGap.exceptional_step (bad b μ u p) W.mass_nonneg W.sum_mass
    eig ne hd prev (fun z hz nz => BallRows.defect hn
      (by rw [underlying_card]; exact half)
      (fun fail => hz (mem_filter.mpr ⟨mem_univ _,fail⟩)) (ang z nz)) count
  rwa [sub_sub_cancel] at r

/-- The cost is summable over all levels below n when a > 4. -/
theorem step_power (hn : 16 ≤ n) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η))
    {d e : ℝ} (hd : 0 ≤ d) (rows : Rows b μ u p d e) :
    min (1/448) ((1-4*(84 * (n:ℝ)^(3-a)))*d) ≤ e :=
  of_count (by omega) (by omega) (by positivity)
    (few_power hn third matching bound moving hk kn mix hp pu low price ratio) hd rows

end Six.RouteExitKernel.WeightedStep
end

/- Sharper/WeightedWalk.lean at af8021f, lines *. -/
/-! Present the same weighted walk as a finite distribution and as a linear mean.
The ambient set for the mean is the whole alternating group. All information
about word length stays with the support of the original distribution. -/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Six.RouteExitKernel.WeightedWalk
open BuildWalk (step moving reversible dominates step_ex moving_ex pairing_as_ex)

variable {n t : ℕ} {d : ℝ}

/-- Symmetrise and insert a half wait without changing the chosen walk. -/
theorem build (ν : Law (A n)) :
    ∃ w v : Babai.Law (univ : Finset (A n)),
      (∀ f, (step ν).ex f = w.mean f) ∧
      (∀ f, (step ν).ex (fun h => f h⁻¹) = (step ν).ex f) ∧
      (∀ h, ν.mass h ≤ 4 * (step ν).mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = (ν.ex f + ν.ex (fun h => f h⁻¹))/2) :=
  ⟨(RandomPrefix.asMean (step ν)).enlarge (subset_univ _),
    (RandomPrefix.asMean (moving ν)).enlarge (subset_univ _),
    fun _ => rfl, reversible ν, dominates ν, step_ex ν, moving_ex ν⟩

/-- The upper Rayleigh bound alone gives the same Dirichlet gap. -/
theorem gap {W : Law (A n)} {B : Finset (A n)} {w : Babai.Law B}
    (same : ∀ f, W.ex f = w.mean f) (best : Opening.Maximal w t d) :
    PowerBase.Gap W (Tuples n t) d := by
  intro f hf
  rw [PowerBase.D, ← pairing_as_ex same f f]
  linarith only [best.1 f hf]

/-- All tuple lengths use one fixed walk, including the waiting step. -/
theorem buildW₁ (b V : Law (A n)) :
    ∃ w v : Babai.Law (univ : Finset (A n)),
      (∀ f, (PowerBase.W₁ b V).ex f = w.mean f) ∧
      PowerBase.Symm (PowerBase.W₁ b V) ∧
      (∀ h, (PowerBase.conv b V).mass h ≤ 4 * (PowerBase.W₁ b V).mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = ((PowerBase.conv b V).ex f +
        (PowerBase.conv b V).ex (fun h => f h⁻¹))/2) ∧
      ∀ t d, Opening.Maximal w t d → PowerBase.Gap (PowerBase.W₁ b V) (Tuples n t) d := by
  obtain ⟨w,v,same,rev,dom,wait,move⟩ := build (PowerBase.conv b V)
  exact ⟨w,v,same,rev,dom,wait,move,fun _ _ best => gap same best⟩


end Six.RouteExitKernel.WeightedWalk
end

/- Sharper/WeightedForward.lean at af8021f, lines *. -/
/-! The forward law for independent words, with arbitrary first marginal. -/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN

namespace Six.RouteExitKernel.WeightedForward
open JointWords (words words_ex)

variable {n : ℕ} {B : Finset (A n)}

/-- Sample the auxiliary word first so that the same draw can be used in both rows. -/
def forward (b : Law (A n)) (μ : Babai.Law B) : Law (A n) :=
  (words μ).bind fun v => b.map fun g => g * v

theorem forward_eq (b : Law (A n)) (μ : Babai.Law B) :
    forward b μ = PowerBase.conv b (words μ) := by
  apply Law.ext'
  intro f
  simp only [forward, Law.ex_bind, Law.ex_map, PowerBase.conv_ex]
  exact Law.ex_comm (words μ) b (fun v g => f (g * v))

lemma forward_ex (b : Law (A n)) (μ : Babai.Law B) (f : A n → ℝ) :
    (forward b μ).ex f = b.ex (fun g => μ.mean fun v => f (g * v)) := by
  rw [forward_eq, PowerBase.conv_ex]
  exact Law.ex_congr b fun g => words_ex μ (fun v => f (g * v))

end Six.RouteExitKernel.WeightedForward
end

/- Sharper/WeightedGap.lean at af8021f, lines *. -/
/-!
The growing-degree step of §3 of Smaller balls. The atom bound is used
only for the probability of resampling the original word. The same
weighted walk W₁ acts at every level. The comparison with the short
walk can therefore be made after this induction.
-/
noncomputable section
open Real Finset Babai.Alt Vtlean.NonVN
namespace Six.RouteExitKernel.WeightedGap
open PowerBase

variable {n k t u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {b V : Law (A n)} {m η : ℝ}


theorem gap_power {a : ℝ} (hn : 100 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n)
    (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (low : a+4 ≤ 9*(k:ℝ)) (price : 2*(a+5) ≤ ((k:ℝ)-1)*η)
    (cost : 8*((t:ℝ)-k)*(84*(n:ℝ)^(3-a)) ≤ 1)
    (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : μ.Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b (JointWords.words μ)) (Tuples n t) (1/896) := by
  have product : WeightedBase.forward b μ = conv b (JointWords.words μ) :=
    WeightedForward.forward_eq b μ
  rw [W₁, ← product]
  obtain ⟨w,v,same,rev,dom,wait,movingPart⟩ := WeightedWalk.build (WeightedBase.forward b μ)
  obtain ⟨gap,best⟩ := Opening.spectrum same rev
  have first : 1/8 ≤ gap k := by
    have ep : precision n k ≤ 3/4 :=
      (precision_small (by omega) (by omega)).trans (by norm_num)
    rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
    exact OpenGap.le_gap
      (OpenGap.opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4) (mix.weaken ep).damps
        (WeightedForward.forward_ex b μ) wait movingPart) (best k (by omega) (by omega)).2
  have rows (p : ℕ) (kp : k ≤ p) (pt : p < t) (hd : 0 ≤ gap p) :
      min (1/448) ((1-4*(84*(n:ℝ)^(3-a)))*gap p) ≤ gap (p+1) := by
    have rat : (p:ℝ)/u ≤ (n:ℝ)^(-η) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr pt.le) (Nat.cast_nonneg u)).trans ratio
    exact WeightedStep.step_power (by omega) third matching bound moving hk kn mix (by omega)
      (pt.trans tu) low price rat hd (WeightedRows.make_rows same rev dom (by omega) (by omega)
        (best p (by omega) (by omega)) (best (p+1) (by omega) (by omega)))
  have chain := GapChain.uniform_budget (by norm_num : (0:ℝ) ≤ 1/448)
    (by norm_num : (0:ℝ) ≤ 1/8) kt.le first (by positivity) cost rows
  have lower : 1/896 ≤ gap t :=
    (show (1:ℝ)/896 ≤ min (1/8) (1/448)/2 by norm_num).trans chain
  intro f hf
  exact (mul_le_mul_of_nonneg_right lower (Babai.energy_nonneg f)).trans
    (WeightedWalk.gap same (best t (by omega) (by omega)) f hf)

/-- At a = 5 the exceptional proportion is at most 84/n².
This is enough for all t ≤ n as soon as n ≥ 672. -/
theorem gap (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : μ.Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b (JointWords.words μ)) (Tuples n t) (1/896) := by
  have two : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  refine gap_power (a:=5) (by omega) hk kn kt tu third matching bound moving
    (by linarith only [two]) (by linarith only [price]) ?_ ratio mix
  have big : 672 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith only [big]
  have upper : (t:ℝ)-k ≤ (n:ℝ) :=
    (sub_le_self _ (Nat.cast_nonneg k)).trans (Nat.cast_le.mpr (by omega))
  rw [show (3:ℝ)-5 = -2 by norm_num, rpow_neg pos.le, rpow_ofNat, ← div_eq_mul_inv,
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [upper, mul_le_mul_of_nonneg_right big pos.le]

/-- The same statement with both factors given directly as finite laws. -/
theorem gap_law (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b V) (Tuples n t) (1/896) := by
  have eq : JointWords.words (RandomPrefix.asMean V) = V :=
    Law.ext' fun f => JointWords.words_ex (RandomPrefix.asMean V) f
  have h := gap hn hk kn kt tu third matching bound moving price ratio mix
  rwa [eq] at h

/-- The identical walk works at every smaller degree, including the opening block. -/
theorem through (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k)) :
    ∀ j ≤ t, Gap (W₁ b V) (Tuples n j) (1/896) := by
  intro j hj
  rcases le_or_gt j k with small | large
  · obtain ⟨w,v,same,_,_,wait,move⟩ := WeightedWalk.build (conv b V)
    have ep : precision n k ≤ 3/4 :=
      (precision_small (by omega) (by omega)).trans (by norm_num)
    have ex : ∀ f, (conv b V).ex f = b.ex
        (fun g => (RandomPrefix.asMean V).mean fun h => f (g*h)) := conv_ex b V
    intro f hf
    have r := OpenGap.opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4)
      ((marginal mix kn small).weaken ep).damps ex wait move f hf
    rw [BuildWalk.pairing_as_ex same] at r
    rw [D, W₁]
    linarith only [r, Babai.energy_nonneg f]
  · exact gap_law hn hk kn large (hj.trans_lt tu) third matching bound moving price
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg u)).trans ratio) mix

end Six.RouteExitKernel.WeightedGap
end

/- Sharper/EntryMix.lean at af8021f, lines 12-63,82-93,243-n. -/
noncomputable section
open Real Finset Babai Babai.Alt Vtlean.NonVN
namespace Six.RouteExitKernel.EntryMix

section Quadratic
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {B C : Finset G} {μ : Babai.Law B} {ν : Babai.Law C} {ρ : ℝ}

private lemma quadratic (μ : Babai.Law B) (f g : X → ℝ) (t : ℝ) :
    pairing (fun x => f x + t*g x) (μ.act (fun x => f x + t*g x)) =
      pairing f (μ.act f) + t * pairing g (μ.act f) + t * pairing f (μ.act g)
        + t^2 * pairing g (μ.act g) := by
  rw [μ.act_linear]
  simp only [pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A half wait makes the real quadratic form nonnegative. -/
theorem positive_of_wait
    (wait : ∀ (f : X → ℝ) x, μ.act f x = (f x + ν.act f x)/2)
    (f : X → ℝ) : 0 ≤ pairing f (μ.act f) := by
  have h : pairing f (μ.act f) = (energy f + pairing f (ν.act f))/2 := by
    simp only [pairing, energy, wait, ← sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have p := energy_nonneg (fun x => f x + 1*ν.act f x)
  rw [energy_sum] at p
  rw [h]
  linarith only [p, ν.act_energy f]

/-- Use positivity on Pf - ρf to recover the full squared contraction
from the Rayleigh inequality. No diagonalization is needed. -/
theorem damps_of_rayleigh (hr : 0 ≤ ρ)
    (symm : ∀ f g : X → ℝ, pairing f (μ.act g) = pairing (μ.act f) g)
    (pos : ∀ f : X → ℝ, 0 ≤ pairing f (μ.act f))
    (gap : ∀ f : X → ℝ, centered f → pairing f (μ.act f) ≤ ρ * energy f) :
    μ.Damps X (ρ^2) := by
  intro f hf
  have hg := μ.act_centered hf
  have cross : pairing f (μ.act (μ.act f)) = energy (μ.act f) :=
    (symm _ _).trans (pairing_self _)
  rcases hr.eq_or_lt with eq | h
  · subst ρ
    have z := gap _ (hg.add_multiple hf 1)
    rw [quadratic, cross, pairing_self] at z
    linarith only [z, pos f, pos (μ.act f)]
  have z := pos (fun x => μ.act f x + (-ρ)*f x)
  rw [quadratic, cross, pairing_self] at z
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [z, gap _ hg, mul_le_mul_of_nonneg_left (gap f hf) (sq_nonneg ρ)]

end Quadratic

variable {n k m : ℕ} {S : Finset (A n)} {R ρ δ : ℝ}
/-- Factor exp(-δ) costs at most one round. -/
lemma rounds (hn : 1 ≤ n) (hδ' : δ ≤ 1)
    (budget : (k:ℝ)*log (n:ℝ) ≤ m*δ) :
    (1-δ)^m ≤ ((n:ℝ)^k)⁻¹ := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have a : 1-δ ≤ exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hδ') a m).trans ?_
  rw [← exp_nat_mul, mul_neg, Real.exp_neg]
  apply inv_anti₀ (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp]
  exact budget

end Six.RouteExitKernel.EntryMix
end

/- Sharper/PowerMix.lean at af8021f, lines 4-13,38-n. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Six.RouteExitKernel.PowerMix
open BuildWalk PowerBase

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

private theorem corr_one (f : X → ℝ) : corr f f (1 : G) = Babai.energy f := by
  simp only [corr, one_smul, Babai.energy, sq]

theorem M_symm {ζ τ : Law G} (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ) :
    PowerBase.Symm (M ζ τ) := by
  intro f
  simp only [M, half_ex, Law.ex_pure, inv_one, hζ f, hτ f]

theorem M_pos (ζ τ : Law G) (f : X → ℝ) :
    0 ≤ (M ζ τ).ex (corr f f) := by
  rw [M, half_ex, Law.ex_pure, corr_one]
  apply div_nonneg _ (by norm_num)
  have lower (g : G) : 0 ≤ Babai.energy f + corr f f g := by
    have norm : ∑ x, f (g • x)^2 = Babai.energy f :=
      Equiv.sum_comp (MulAction.toPerm g) (fun x => f x ^ 2)
    have h : 0 ≤ ∑ x, ((f (g • x))^2 + (f x)^2 + 2 * (f x * f (g • x))) := by
      apply sum_nonneg
      intro x _
      nlinarith only [sq_nonneg (f x + f (g • x))]
    rw [sum_add_distrib, sum_add_distrib, norm, ← mul_sum] at h
    unfold Babai.energy corr
    unfold Babai.energy at h
    linarith only [h]
  have h := (half ζ τ).ex_nonneg (fun g => Babai.energy f + corr f f g) lower
  rw [Law.ex_add, Law.ex_const] at h
  exact h

end Six.RouteExitKernel.PowerMix
end

/- Sharper/PowerBridge.lean at af8021f, lines 9-50,81-n. -/
noncomputable section
namespace Six.RouteExitKernel.PowerBridge
open PowerBase BuildWalk RandomPrefix

variable {G : Type*} [Group G] {T : Finset G} {μ : Law G} {w : Babai.Law T}

theorem gap_iff_pairing_of_same (same : ∀ f, μ.ex f = w.mean f)
    (X : Type*) [Fintype X] [MulAction G X] (δ : ℝ) :
    Gap μ X δ ↔ ∀ f : X → ℝ, Babai.centered f →
      Babai.pairing f (w.act f) ≤ (1 - δ) * Babai.energy f := by
  constructor
  · intro h f hf
    have h' := h f hf
    unfold D at h'
    rw [pairing_as_ex same]
    linarith only [h']
  · intro h f hf
    have h' := h f hf
    rw [pairing_as_ex same] at h'
    unfold D
    linarith only [h']

theorem gap_iff_pairing (μ : Law G) (X : Type*) [Fintype X] [MulAction G X] (δ : ℝ) :
    Gap μ X δ ↔ ∀ f : X → ℝ, Babai.centered f →
      Babai.pairing f ((asMean μ).act f) ≤ (1 - δ) * Babai.energy f :=
  gap_iff_pairing_of_same (μ := μ) (w := asMean μ) (fun _ => rfl) X δ

variable {X : Type*} [Fintype X] [MulAction G X] {δ : ℝ}

theorem damps_of_same (same : ∀ f, μ.ex f = w.mean f)
    (hμ : PowerBase.Symm μ) (hp : ∀ f : X → ℝ, 0 ≤ μ.ex (corr f f))
    (hd : δ ≤ 1) (h : Gap μ X δ) : w.Damps X ((1 - δ)^2) := by
  refine EntryMix.damps_of_rayleigh (sub_nonneg.mpr hd) (self_adjoint same hμ) ?_
    ((gap_iff_pairing_of_same same X δ).mp h)
  intro f
  rw [pairing_as_ex same]
  exact hp f

theorem damps (hμ : PowerBase.Symm μ) (hp : ∀ f : X → ℝ, 0 ≤ μ.ex (corr f f))
    (hd : δ ≤ 1) (h : Gap μ X δ) : (asMean μ).Damps X ((1 - δ)^2) :=
  damps_of_same (w := asMean μ) (fun _ => rfl) hμ hp hd h

end Six.RouteExitKernel.PowerBridge
end

/- Sharper/PowerRepeat.lean at af8021f, lines *. -/
/-! Repeating the specified law gives the tuple estimate for that same walk. -/
noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Six.RouteExitKernel.PowerRepeat
open PowerBase RandomPrefix

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

/-- Squared contraction factors multiply under independent repetition.
No symmetry of the one-step law is required. -/
theorem repeat_damps {μ : Law G} {a : ℝ} (ha : 0 ≤ a)
    (h : (asMean μ).Damps X a) (j : ℕ) :
    (asMean (walk μ j)).Damps X (a^j) := by
  induction j with
  | zero =>
    intro f _
    rw [pow_zero, one_mul]
    exact (asMean (walk μ 0)).act_energy f
  | succ j ih =>
    intro f hf
    have step : (asMean (walk μ (j+1))).act f =
        (asMean (walk μ j)).act ((asMean μ).act f) := by
      funext x
      change (conv μ (walk μ j)).ex (fun g => f (g • x)) =
        (walk μ j).ex (fun g => μ.ex (fun b => f (b • g • x)))
      simp only [conv_ex, mul_smul]
      exact μ.ex_comm (walk μ j) (fun b g => f (b • g • x))
    rw [step, pow_succ, mul_assoc]
    exact (ih _ ((asMean μ).act_centered hf)).trans
      (mul_le_mul_of_nonneg_left (h f hf) (pow_nonneg ha j))

variable {n : ℕ}

/-- The relative error is at most n^(-10k) after the indicated number
of rounds, including the cardinality cost for pointwise comparison. -/
theorem repeat_mixes {μ : Law (A n)} {k j : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hδ : δ ≤ 1)
    (h : (asMean μ).Damps (Tuples n k) ((1-δ)^2))
    (budget : 11*(k:ℝ)*Real.log n ≤ j*δ) :
    (asMean (walk μ j)).Mixes (Tuples n k) (precision n k) := by
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb hk⟩
  have hp : (0:ℝ) < Fintype.card (Tuples n k) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Fintype.card (Tuples n k):ℝ) ≤ (n:ℝ)^k := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 ≤ 1-δ := sub_nonneg.mpr hδ
  have rate := EntryMix.rounds (k:=k+10*k) (m:=j) hn hδ
    (by push_cast; linarith only [budget])
  have d := repeat_damps (sq_nonneg _) h j
  refine d.mixes (by positivity) (by unfold precision; positivity) ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (pow_nonneg hr j)
  rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  apply (mul_le_mul hc rate (pow_nonneg hr j) (by positivity)).trans
  rw [precision, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end Six.RouteExitKernel.PowerRepeat
end

/- Sharper/PowerDamp.lean at af8021f, lines 7-21,50-n. -/
noncomputable section
open Real Babai.Alt GroupDiameter
namespace Six.RouteExitKernel.PowerDamp
open PowerBase

variable {n k j : ℕ} {a δ : ℝ}

theorem mixes {ζ τ : Law (A n)}
    (hn : 1 ≤ n) (hk : k ≤ n) (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hδ : δ ≤ 1) (h : Gap (M ζ τ) (Tuples n k) δ)
    (budget : 11*(k:ℝ)*Real.log n ≤ j*δ) :
    (RandomPrefix.asMean (walk (M ζ τ) j)).Mixes (Tuples n k) (precision n k) :=
  PowerRepeat.repeat_mixes hn hk hδ
    (PowerBridge.damps (PowerMix.M_symm hζ hτ) (PowerMix.M_pos ζ τ) hδ h) budget

end Six.RouteExitKernel.PowerDamp
end
end
