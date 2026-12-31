import Subset.Step11

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/PowerBridge.lean -/
/-!
The same finite distribution can be used on its exact support or on a larger
word ball. A Dirichlet gap gives squared damping for a reversible positive
operator. In the reverse direction Cauchy–Schwarz alone suffices.
-/
noncomputable section
namespace Diameter250.Faster.Independent.PowerBridge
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

/-- In particular the law giving the norm estimate may be asymmetric. -/
theorem gap_of_damps_of_same (same : ∀ f, μ.ex f = w.mean f)
    (hd : δ ≤ 1) (h : w.Damps X ((1 - δ)^2)) : Gap μ X δ := by
  apply (gap_iff_pairing_of_same same X δ).mpr
  intro f hf
  have ef := Babai.energy_nonneg f
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr hd) ef))
  calc
    _ ≤ Babai.energy f * Babai.energy (w.act f) := Babai.pairing_sq _ _
    _ ≤ Babai.energy f * ((1 - δ)^2 * Babai.energy f) :=
      mul_le_mul_of_nonneg_left (h f hf) ef
    _ = ((1 - δ) * Babai.energy f)^2 := by ring

theorem gap_of_damps (hd : δ ≤ 1) (h : (asMean μ).Damps X ((1 - δ)^2)) :
    Gap μ X δ :=
  gap_of_damps_of_same (w := asMean μ) (fun _ => rfl) hd h

theorem gap_iff_damps (hμ : PowerBase.Symm μ)
    (hp : ∀ f : X → ℝ, 0 ≤ μ.ex (corr f f)) (hd : δ ≤ 1) :
    Gap μ X δ ↔ (asMean μ).Damps X ((1 - δ)^2) :=
  ⟨damps hμ hp hd, gap_of_damps hd⟩

/-- The relative pointwise estimate can also be read back as a gap. -/
theorem gap_of_mixes_of_same (same : ∀ f, μ.ex f = w.mean f)
    {ε : ℝ} (he : 0 ≤ ε) (h : w.Mixes X ε) : Gap μ X (1 - ε) := by
  apply gap_of_damps_of_same same (sub_le_self _ he)
  rw [sub_sub_cancel]
  exact h.damps


end Diameter250.Faster.Independent.PowerBridge
end

/- Sharper/PowerMix.lean -/
/-! Dirichlet forms and positivity for the three short walks. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerMix
open BuildWalk PowerBase

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

private theorem corr_one (f : X → ℝ) : corr f f (1 : G) = Babai.energy f := by
  simp only [corr, one_smul, Babai.energy, sq]

private theorem D_step (μ : Law G) (f : X → ℝ) : D (step μ) f = D μ f / 2 := by
  have invcorr : (μ.ex fun g => corr f f g⁻¹) = μ.ex (corr f f) :=
    μ.ex_congr (corr_inv f f)
  unfold D
  rw [step_ex, moving_ex, corr_one, invcorr]
  ring

theorem D_M (ζ τ : Law G) (f : X → ℝ) :
    D (M ζ τ) f = (D ζ f + D τ f) / 4 := by
  unfold D M
  rw [half_ex, Law.ex_pure, corr_one, half_ex]
  ring

theorem D_W₀ (b V : Law G) (f : X → ℝ) :
    D (W₀ b V) f = (D b f + D V f) / 4 := by
  rw [W₀, D_step]
  unfold D
  rw [half_ex]
  ring

theorem D_W₁ (b V : Law G) (f : X → ℝ) :
    D (W₁ b V) f = D (conv b V) f / 2 :=
  D_step (conv b V) f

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

end Diameter250.Faster.Independent.PowerMix
end

/- Sharper/OpenFlatStart.lean -/
/-! Base case for the lazy walk of Section 1 of smaller-balls.tex. -/
noncomputable section
open Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.OpenFlatStart
variable {cfg : ShortTest.Settings}

/-- Pair mixing alone supplies the starting gap, regardless of the first law. -/
theorem start {n : ℕ} {b V : Law (A n)} (hn : 100 ≤ n) (h : ShortTest.Inputs cfg b V) :
    PowerBase.Gap (PowerBase.W₀ b V) (Tuples n 2) (1/8) := by
  have hp : precision n 2 ≤ 1/2 := (precision_small hn (by decide : 1 ≤ 2)).trans (by norm_num)
  have hv := PowerBridge.gap_of_mixes_of_same (μ := V) (w := RandomPrefix.asMean V)
    (fun _ => rfl) (by norm_num : (0:ℝ) ≤ 1/2) (h.2.2.weaken hp)
  intro f hf
  rw [PowerMix.D_W₀]
  linarith only [hv f hf, PowerBase.D_nonneg b f]

end Diameter250.Faster.Independent.OpenFlatStart
end

/- Sharper/LazyPrevious.lean -/
/-!
The walk for the induction from p to p+1 first chooses a uniform ball
word or an auxiliary word with equal probabilities. Use `previous` with
the wait and step identities from `BuildWalk.build`. Its first conclusion
controls the previous tuple level. The second supplies the auxiliary pair
law for the tensor estimates without a further walk or increase in radius.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
open Babai (energy pairing centered)
namespace Diameter250.Faster.Independent.LazyPrevious
open Core
variable {n p : ℕ} {S B C : Finset (A n)} {R r : ℝ}

/-- The other half of the mixture is arbitrary. Convexity of the squared
norm suffices because the auxiliary law can damp by a factor of 1/8. -/
theorem half_damps {X : Type*} [Fintype X] [MulAction (A n) X]
    (β : Law (A n)) {μ : Babai.Law C} (hd : μ.Damps X (1/8)) :
    (RandomPrefix.asMean (BuildWalk.half β (JointWords.words μ))).Damps X ((3/4)^2) := by
  intro f hf
  let b := RandomPrefix.asMean β
  have h₀ := b.act_energy f
  have h₁ := hd f hf
  refine le_trans (b := (energy (b.act f) + energy (μ.act f))/2) ?_ ?_
  · unfold energy
    rw [← sum_add_distrib, Finset.sum_div]
    refine sum_le_sum fun x _ => ?_
    change ((BuildWalk.half β (JointWords.words μ)).ex (fun g => f (g • x))) ^ 2 ≤ _
    rw [BuildWalk.half_ex, JointWords.words_ex]
    change ((b.act f x + μ.act f x)/2)^2 ≤ ((b.act f x)^2 + (μ.act f x)^2)/2
    linarith only [sq_nonneg (b.act f x - μ.act f x)]
  · linarith only [h₀, h₁]

/-- Only the pair conclusion uses the pointwise precision at level p.
The Rayleigh estimate holds under the weaker hypothesis of `half_damps`. -/
theorem previous {μ : Babai.Law (ball S r)} {w v : Babai.Law B}
    (hn : Room n) (hp : 2 ≤ p) (hpn : p+2 ≤ n)
    (mix : μ.Mixes (Tuples n p) (precision n p))
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f =
      ((BuildWalk.half (Core.words S R) (JointWords.words μ)).ex f +
       (BuildWalk.half (Core.words S R) (JointWords.words μ)).ex (fun h => f h⁻¹))/2) :
    (∀ f : Tuples n p → ℝ, centered f →
      pairing f (w.act f) ≤ (1-1/8)*energy f) ∧
    μ.Mixes (Tuples n 2) (precision n 2) := by
  refine ⟨?_, (marginal mix hpn hp).weaken (precision_le (by omega) hp)⟩
  have small := precision_small (by have := hn.size; omega : 100 ≤ n) (by omega : 1 ≤ p)
  have hd : μ.Damps (Tuples n p) (1/8) :=
    (mix.weaken small).damps.mono (by norm_num)
  rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
  refine OpenGap.opening_of_damps (β := Law.pure (1 : A n))
    (by norm_num : (0:ℝ) ≤ 3/4) (half_damps (Core.words S R) hd) ?_ wait step
  intro φ
  rw [Law.ex_pure]
  simp only [one_mul]
  rfl

end Diameter250.Faster.Independent.LazyPrevious
end

/- Sharper/LazyStep.lean -/
/-!
Fixed-degree induction in towards-five.tex. Use the previous tuple law for μ
and the uniform word ball at radius R for the other half of the moving step.
The grid argument supplies exclude. It is applied only to a counting-unit
vector with zero last-coordinate marginal. The law used here may be
asymmetric, since waiting and symmetrisation are part of the construction.
-/
noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.LazyStep
open Core

variable {n p : ℕ} {B S : Finset (A n)} {R r d e δ : ℝ}

/-- Normalise the top eigenfunction before applying the prefix test.
The resulting quadratic defect in the lazy law is exactly e. -/
theorem witness {w : Babai.Law B}
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (best : Opening.Maximal w (p+1) e) (improve : e < d) :
    ∃ f : Tuples n (p+1) → ℝ, Babai.energy f = 1 ∧
      Babai.marginal (Coord.face none) f = 0 ∧
      Babai.pairing f (w.act f) = 1-e := by
  obtain ⟨u,hu,ne,he⟩ := best.2
  have positive : 0 < Babai.energy u :=
    lt_of_le_of_ne' (Babai.energy_nonneg u) (fun h => ne (Babai.energy_zero h))
  let a := (√(Babai.energy u))⁻¹
  let f := fun x => a * u x
  obtain ⟨hf,unit⟩ : Babai.centered f ∧ Babai.energy f = 1 :=
    Babai.Law.normalize u hu positive
  have eig : w.act f = (1-e) • f := by
    have scale : w.act f = fun x => a * w.act u x :=
      funext fun x => w.scale a (fun g => u (g • x))
    rw [scale,he]
    funext x
    exact mul_left_comm a (1-e) (u x)
  refine ⟨f, unit, SplitEigen.vanish hf eig (Coord.face none)
    (fun _ _ => rfl) prev improve, ?_⟩
  calc
    Babai.pairing f (w.act f) = (1-e) * Babai.energy f := by
      rw [eig, ← Babai.pairing_self]
      simp only [Babai.pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 1-e := by rw [unit,mul_one]

/-- A one-degree step at the sum of the original radii, with all waiting
and inverse steps absorbed at that same radius. -/
theorem step {μ : Babai.Law (ball S r)}
    (hn : Room n) (hp : 2 ≤ p) (hpn : p+3 ≤ n)
    (hR : 0 ≤ R) (hr : 0 ≤ r)
    (mix : μ.Mixes (Tuples n p) (precision n p))
    (_hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (exclude : ∀ f : Tuples n (p+1) → ℝ, Babai.energy f = 1 →
      Babai.marginal (Coord.face none) f = 0 →
      (Core.words S R).ex (Coord.dev f) + μ.mean (Coord.dev f) ≤ 8*δ → False) :
    ∃ w : Babai.Law (ball S (R+r)), w.Damps (Tuples n (p+1)) ((1-δ)^2) := by
  have supp := LazyDefect.support (S:=S) (μ:=μ) hR hr
  obtain ⟨W,w,v,same,rev,_,wait,move⟩ := BuildWalk.build _ (add_nonneg hR hr) supp
  obtain ⟨gap,best⟩ := Opening.spectrum same rev
  have top := best (p+1) (by omega) (by omega)
  have lower : δ ≤ gap (p+1) := by
    by_contra! small
    have prev := (LazyPrevious.previous (S:=S) (R:=R) (μ:=μ) (w:=w) (v:=v)
      hn hp (by omega) mix wait move).1
    obtain ⟨f,unit,zero,corr⟩ := witness prev top (small.trans_le hδ')
    apply exclude f unit zero
    have h := LazyDefect.defect (S:=S) (R:=R) (μ:=μ) (w:=w) (v:=v) wait move f
    rw [unit,corr] at h
    linarith only [small,h]
  refine ⟨w, EntryMix.damps_of_rayleigh (by linarith only [hδ'])
    (BuildWalk.adjoint same rev (p+1))
    (EntryMix.positive_of_wait (BuildWalk.waiting wait (p+1))) ?_⟩
  intro g hg
  exact (top.1 g hg).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left lower 1) (Babai.energy_nonneg g))

/-- To continue the fixed-degree induction, repeat the lazy law just
constructed. This is the full word radius, including the auxiliary law. -/
theorem next_level {μ : Babai.Law (ball S r)}
    (hn : Room n) (hp : 2 ≤ p) (hpn : p+3 ≤ n)
    (hR : 0 ≤ R) (hr : 0 ≤ r)
    (mix : μ.Mixes (Tuples n p) (precision n p))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (exclude : ∀ f : Tuples n (p+1) → ℝ, Babai.energy f = 1 →
      Babai.marginal (Coord.face none) f = 0 →
      (Core.words S R).ex (Coord.dev f) + μ.mean (Coord.dev f) ≤ 8*δ → False) :
    Level S ((⌈11*(↑(p+1:ℕ):ℝ)*log (n:ℝ)/δ⌉₊:ℝ)*(R+r)) (p+1) := by
  obtain ⟨w,hd⟩ := step hn hp hpn hR hr mix hδ hδ' exclude
  exact EntryMix.level_of_damps (by omega) (add_nonneg hR hr) hδ
    (by linarith only [hδ']) hd


end Diameter250.Faster.Independent.LazyStep
end

/- Sharper/OpenFlatSpec.lean -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.OpenFlatSpec
open PowerBase

/-- If the same lazy walk loses its gap when the degree increases, the
extremal vector at the higher degree has zero last-coordinate marginal. -/
theorem witness {n p : ℕ} {b V : Law (A n)} {d δ : ℝ}
    (hn : p+1 < n) (hd : δ ≤ d)
    (prev : Gap (W₀ b V) (Tuples n p) d)
    (bad : ¬ Gap (W₀ b V) (Tuples n (p+1)) δ) :
    ∃ f : Tuples n (p+1) → ℝ, Babai.energy f = 1 ∧
      Babai.marginal (Coord.face none) f = 0 ∧
      Babai.energy f - Babai.pairing f ((RandomPrefix.asMean (W₀ b V)).act f) < δ := by
  obtain ⟨gap,best⟩ := Opening.spectrum (W := W₀ b V) (w := RandomPrefix.asMean (W₀ b V))
    (fun _ => rfl) (BuildWalk.reversible (BuildWalk.half b V))
  have top := best (p+1) (by omega) hn
  have small : gap (p+1) < δ := by
    apply lt_of_not_ge
    intro ge
    apply bad
    apply (PowerBridge.gap_iff_pairing _ _ _).mpr
    intro g hg
    exact (top.1 g hg).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ge 1) (Babai.energy_nonneg g))
  have lower := (PowerBridge.gap_iff_pairing _ _ _).mp prev
  obtain ⟨f,unit,zero,corr⟩ := LazyStep.witness lower top (small.trans_le hd)
  refine ⟨f,unit,zero,?_⟩
  rw [unit,corr,sub_sub_cancel]
  exact small

end Diameter250.Faster.Independent.OpenFlatSpec
end
