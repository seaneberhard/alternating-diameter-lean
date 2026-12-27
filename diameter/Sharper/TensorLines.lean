import Coordinates
import TensorFaces

/-!
For the repeated-grid argument in §5, use `tensor_lines` with the function
remaining after all the heavy faces have been deleted, at threshold 2 / n^p.
A line meets the distinct tuples on at most one face. If there is no
intersection at all, its squared norm is zero. Thus extension by zero
across repeated coordinates causes no loss, and the tensor has line bound 2.
-/
noncomputable section

open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.TensorLines
open Core Coord TensorFaces

variable {n p : ℕ}

/-- Zero extension through an injection commutes with squaring. -/
private lemma square_extension {T W : Type*} [Fintype T] [DecidableEq W]
    {e : T → W} (he : Function.Injective e) (f : T → ℝ) (w : W) :
    (∑ t, if e t = w then f t else 0)^2 =
      ∑ t, if e t = w then f t ^ 2 else 0 := by
  by_cases h : ∃ t, e t = w
  · obtain ⟨t,rfl⟩ := h
    have eval (g : T → ℝ) : (∑ u, if e u = e t then g u else 0) = g t := by
      rw [sum_eq_single_of_mem t (mem_univ _)]
      · rw [ite_eq_left rfl]
      · intro u _ hu
        exact ite_eq_right (he.ne hu)
    rw [eval f, eval (fun u => f u ^ 2)]
  · push Not at h
    simp [h]

/-- Restricting to any injective list of entries meeting at most one face
costs at most the mass of that face. The face itself need not be prescribed. -/
private lemma face_bound {T W Y I : Type*} [Fintype T] [Fintype Y] [Fintype I]
    [DecidableEq W] [DecidableEq Y] (e : T → W) (L : I → W)
    (hL : Function.Injective L) (F : T → Y) (f : T → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hm : ∀ y, FixedMass.marginal F f y ≤ τ)
    (hc : ∀ t u a b, e t = L a → e u = L b → F t = F u) :
    (∑ a, ∑ t, if e t = L a then f t ^ 2 else 0) ≤ τ := by
  rw [sum_comm]
  by_cases h : ∃ u b, e u = L b
  · obtain ⟨u,b,hu⟩ := h
    apply le_trans _ (hm (F u))
    unfold FixedMass.marginal
    refine sum_le_sum fun t _ => ?_
    by_cases ht : ∃ a, e t = L a
    · obtain ⟨a,ha⟩ := ht
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · rw [ite_eq_left ha, ite_eq_left (hc t u a b ha hu)]
      · intro d _ hd
        exact ite_eq_right (fun h => hd (hL (h.symm.trans ha)))
    · push Not at ht
      simp only [ht, ite_false, sum_const_zero]
      split
      · exact sq_nonneg _
      · exact le_rfl
  · push Not at h
    simpa only [h, ite_false, sum_const_zero] using hτ

private lemma along (f : Tuples n (p+1) → ℝ) (c : Option (Fin p))
    {τ : ℝ} (hτ : 0 ≤ τ) (hm : ∀ y, FixedMass.marginal (face c) f y ≤ τ)
    (L : Fin n → Input (Fin p) n × Fin n) (hL : Function.Injective L)
    (hc : ∀ t u a b, flat t = L a → flat u = L b → face c t = face c u) :
    (∑ a, Coord.tensor f (L a).1 (L a).2 ^ 2) ≤ (n:ℝ)^p * τ := by
  have sq (a : Fin n) : raw f (L a).1 (L a).2 ^ 2 =
      ∑ t, if flat t = L a then f t ^ 2 else 0 :=
    square_extension TensorFaces.flat_injective f (L a)
  have hn : 0 ≤ (n:ℝ)^p := by positivity
  simp only [Coord.tensor, mul_pow, Real.sq_sqrt hn, sq, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (face_bound flat L hL (face c) f hτ hm hc) hn

/-- Every output line and every input line satisfies the same bound, even
when some of the prescribed coordinates coincide. -/
theorem tensor_lines [NeZero n] (f : Tuples n (p+1) → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hm : ∀ c : Option (Fin p), ∀ y, FixedMass.marginal (face c) f y ≤ τ) :
    lines (Coord.tensor f) ((n:ℝ)^p * τ) := by
  constructor
  · intro z
    refine along f none hτ (hm none) (fun a => (z,a)) ?_ ?_
    · exact fun _ _ h => (Prod.mk.inj h).2
    · intro t u a b ht hu
      apply face_none_eq
      exact (congrArg Prod.fst ht).trans (congrArg Prod.fst hu).symm
  · intro z c i
    refine along f (some c) hτ (hm (some c))
      (fun a => (Function.update z c a, i)) ?_ ?_
    · intro a b hab
      have h := congrArg (fun v : Input (Fin p) n × Fin n => v.1 c) hab
      simpa only [Function.update_self] using h
    · intro t u a b ht hu
      exact face_some_eq ht hu


end Diameter250.Faster.Independent.TensorLines
end
