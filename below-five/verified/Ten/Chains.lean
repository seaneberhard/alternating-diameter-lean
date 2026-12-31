import Ten.ShiftAverage
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Closing chains of slots

Cut the cycles of p into paths. The successive positions of paths of equal
length form rows. Our subgroup fixes the final rows pointwise, and its
elements act within each other row. For each h acting on these rows we
produce a permutation k acting on the final rows only so p h k is conjugate
to p. The closing edges of p may join arbitrary paths.
-/
open Equiv
noncomputable section
namespace Ten.Twist

variable {X A : Type*} {p : Perm X}

structure Chains (p : Perm X) (A : Type*) where
  row : X → A
  depth : A → ℕ
  active : A → Prop
  previous : ∀ y, 0 < depth (row y) → active (row (p⁻¹ y))
  step : ∀ x, active (row x) → depth (row (p x)) = depth (row x) + 1
  same : ∀ x y, active (row x) → row x = row y → row (p x) = row (p y)

namespace Chains

lemma cancel1 (f : Perm X) (x : X) : f⁻¹ (f x) = x := f.symm_apply_apply x
lemma cancel2 (f : Perm X) (x : X) : f (f⁻¹ x) = x := f.apply_symm_apply x

variable (T : Chains p A)

def allowed (h : Perm X) : Prop :=
  (∀ x, T.row (h x) = T.row x) ∧ (∀ x, ¬T.active (T.row x) → h x = x)

def march (h : Perm X) (j : ℕ) : Perm X := (p*h)^j * (p⁻¹)^j

def closeMap (h : Perm X) (x : X) :=
  march (p:=p) h (T.depth (T.row x)) x

theorem follow {h : Perm X} (x : X) (hx : T.active (T.row x)) :
    T.closeMap h (p x) = p (h (T.closeMap h x)) := by
  rw [closeMap, T.step x hx, march, pow_succ', pow_succ]
  simp only [Perm.mul_apply, cancel1, closeMap, march]

theorem row_close {h : Perm X} (hh : T.allowed h) (x : X) :
    T.row (T.closeMap h x) = T.row x := by
  generalize e : T.depth (T.row x) = j
  induction j generalizing x with
  | zero => simp [closeMap,e,march]
  | succ j ih =>
    have ha := T.previous x (by omega)
    have hc := T.step _ ha
    rw [cancel2, e] at hc
    have hv := ih (p⁻¹ x) (by omega)
    have hf := T.follow (h:=h) _ ha
    rw [cancel2] at hf
    rw [hf]
    symm
    have hx := T.same (p⁻¹ x) (h (T.closeMap h (p⁻¹ x))) ha
      (by rw [hh.1, hv])
    rwa [cancel2] at hx

theorem injective {h : Perm X} (hh : T.allowed h) : Function.Injective (T.closeMap h) := by
  intro x y e
  have he : T.row x = T.row y := by rw [← T.row_close hh x, e, T.row_close hh y]
  unfold closeMap at e
  rw [he] at e
  exact (march (p:=p) h _).injective e

variable [Fintype X]

def closing {h : Perm X} (hh : T.allowed h) : Perm X :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨T.injective hh, rfl⟩)

theorem closed {h : Perm X} (hh : T.allowed h) :
    ∃ k : Perm X, (∀ x, T.active (T.row x) → k x = x) ∧
      ∃ a : Perm X, p * (h * k) = a*p*a⁻¹ := by
  let a := T.closing hh
  let k := h⁻¹ * p⁻¹ * a * p * a⁻¹
  refine ⟨k, ?_, a, by dsimp [k]; group⟩
  intro x hx
  let y := a⁻¹ x
  have hy : a y = x := cancel2 a x
  have ht : T.active (T.row y) := by
    have hr : T.row (a y) = T.row y := T.row_close hh y
    rwa [← hr, hy]
  have hf : a (p y) = p (h (a y)) := T.follow (h:=h) y ht
  change h⁻¹ (p⁻¹ (a (p y))) = x
  rw [hf, cancel1, cancel1, hy]

omit [Fintype X] in
theorem disjoint_commute {h k : Perm X} (hh : T.allowed h)
    (hk : ∀ x, T.active (T.row x) → k x = x) : h * k = k * h := by
  ext x
  change h (k x) = k (h x)
  by_cases hs : T.active (T.row x)
  · rw [hk x hs, hk (h x) (by rwa [hh.1])]
  · have hs' : ¬T.active (T.row (k x)) := by
      intro ht
      have e := k.injective (hk _ ht)
      exact hs (by rwa [e] at ht)
    rw [hh.2 _ hs', hh.2 _ hs]

end Chains
end Ten.Twist

#print axioms Ten.Twist.Chains.closed
#print axioms Ten.Twist.Chains.disjoint_commute
