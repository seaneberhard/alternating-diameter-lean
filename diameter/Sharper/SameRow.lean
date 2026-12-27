import TensorFaces

/-!
In the opening gap argument apply `face w f c` at each deleted coordinate.
The squared norm on a face is exactly its marginal of squared entries.
The same law acts on both tuple levels, since every word transports each
fibre bijectively. No symmetry, independence or lower bound on a row is used.
-/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN Real
namespace Diameter250.Faster.Independent.SameRow
open Core

section General
variable {X Y G : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem total (q : X → Y) (f : X → ℝ) :
    Babai.energy (fun y => √(FixedMass.marginal q f y)) = Babai.energy f := by
  have nn (y : Y) : 0 ≤ FixedMass.marginal q f y := by
    apply sum_nonneg
    intro x _
    split <;> positivity
  calc
    _ = ∑ y, FixedMass.marginal q f y := sum_congr rfl fun y _ => Real.sq_sqrt (nn y)
    _ = _ := by
      unfold FixedMass.marginal Babai.energy
      rw [sum_comm]
      simp

variable [Group G] [MulAction G X] [MulAction G Y] {T : Finset G}

/-- One word, before averaging. Cauchy--Schwarz applies on the original fibre. -/
theorem along (q : X → Y) (a : G) (hq : ∀ x, q (a • x) = a • q x) (f : X → ℝ) :
    (∑ x, f x * f (a • x)) ≤
      ∑ y, √(FixedMass.marginal q f y) * √(FixedMass.marginal q f (a • y)) := by
  have moved (y : Y) : FixedMass.marginal q f (a • y) =
      ∑ x ∈ univ.filter (fun x => q x = y), f (a • x)^2 := by
    rw [FixedMass.marginal, sum_filter]
    symm
    refine Fintype.sum_equiv (MulAction.toPerm a : Equiv.Perm X) _ _ ?_
    intro x
    change (if q x = y then f (a • x)^2 else 0) =
      (if q (a • x) = a • y then f (a • x)^2 else 0)
    have e : a • q x = a • y ↔ q x = y :=
      (MulAction.toPerm a : Equiv.Perm Y).injective.eq_iff
    simp only [hq, e]
  calc
    _ = ∑ y, ∑ x ∈ univ.filter (fun x => q x = y), f x * f (a • x) := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      have base : FixedMass.marginal q f y =
          ∑ x ∈ univ.filter (fun x => q x = y), f x^2 := by
        rw [FixedMass.marginal, sum_filter]
      rw [moved y, base]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ f (fun x => f (a • x))

private theorem corr_mean (w : Babai.Law T) (f : X → ℝ) :
    Babai.pairing f (w.act f) = w.mean (fun g => ∑ x, f x * f (g • x)) := by
  rw [w.linear_sum univ (fun x g => f x * f (g • x))]
  exact sum_congr rfl fun x _ => (w.scale (f x) (fun g => f (g • x))).symm

theorem compare (w : Babai.Law T) (q : X → Y)
    (hq : ∀ a : G, ∀ x, q (a • x) = a • q x) (f : X → ℝ) :
    Babai.pairing f (w.act f) ≤ Babai.pairing
      (fun y => √(FixedMass.marginal q f y)) (w.act (fun y => √(FixedMass.marginal q f y))) := by
  rw [corr_mean, corr_mean]
  exact w.mono fun a _ => along q a (hq a) f

end General

variable {n p : ℕ} {B : Finset (A n)}

theorem energy (c : Option (Fin p)) (f : Tuples n (p+1) → ℝ) :
    Babai.energy (fun y => √(FixedMass.marginal (Coord.face c) f y)) = Babai.energy f :=
  total (Coord.face c) f

theorem pairing (w : Babai.Law B) (c : Option (Fin p)) (f : Tuples n (p+1) → ℝ) :
    Babai.pairing f (w.act f) ≤ Babai.pairing
      (fun y => √(FixedMass.marginal (Coord.face c) f y))
      (w.act (fun y => √(FixedMass.marginal (Coord.face c) f y))) :=
  compare w (Coord.face c) (TensorFaces.face_smul c) f

theorem face (w : Babai.Law B) (f : Tuples n (p+1) → ℝ) (c : Option (Fin p)) :
    let g := fun y => √(FixedMass.marginal (Coord.face c) f y)
    Babai.energy g - Babai.pairing g (w.act g) ≤ Babai.energy f - Babai.pairing f (w.act f) :=
  sub_le_sub (energy c f).le (pairing w c f)

end Diameter250.Faster.Independent.SameRow
end
