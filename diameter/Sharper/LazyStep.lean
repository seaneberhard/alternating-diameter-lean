import Coordinates
import LazyPrevious
import LazyDefect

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
