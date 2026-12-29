import Ten.DiagonalTrace
import Ten.ActionSpectra
import Ten.PowerCost

/-!
# The power estimate for commuting actions of a product group

This is the trace step of Lemma 3.2 before restricting to shorter tuples.
The whole simultaneous decomposition is constructed here. The result
requires no external data about irreducibles or their multiplicities.
-/
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Twist

variable {H E : Type*} [Group H] [Fintype H] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Action H E} {L : Module.End ℝ E} (P : Positive R L)

def size (R : Action H E) (L : Module.End ℝ E) (c : Option H → ℝ) : ℝ :=
  finrank ℝ (space R L c)

namespace Positive
include P

theorem real_type {c : Option H → ℝ} (h : space R L c ≠ ⊥) :
    Spherical (fun g => c (some g)) ∧ degree (fun g => c (some g)) ≤ size R L c := by
  let _ : Nontrivial (space R L c) := Submodule.nontrivial_iff_ne_bot.mpr h
  have hs := ScalarAverages.spherical _ (P.scalar c) R.inverse
  exact ⟨hs,ScalarAverages.lower _ (P.scalar c) hs⟩

theorem expand :
    ∃ s : Finset (Option H → ℝ), (∀ c ∈ s, space R L c ≠ ⊥) ∧
      ∀ (m : ℕ) (g : H), LinearMap.trace ℝ E (L^m * R.act g) =
        ∑ c : s, c.val none ^ m * size R L c.val * c.val (some g) := by
  have top : (⨆ c, space R L c) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute P.psym (fun g h _ => P.commute g h)
  obtain ⟨s,hn,hs⟩ := finite_span (space R L) top
  refine ⟨s,hn,fun m g => ?_⟩
  let W := fun c : s => space R L c.val
  let F : ∀ c, Module.End ℝ (W c) := fun c => c.val none ^ m • P.rep c.val g
  have orth (a b : s) (h : a ≠ b) (x : E) (hx : x ∈ W a) (y : E) (hy : y ∈ W b) :
      ⟪x,y⟫ = 0 := P.distinct (fun e => h (Subtype.ext e)) hx hy
  have action (c : s) (x : W c) : (L^m * R.act g) x.val = (F c x).val :=
    iterate m (P.stable x.property g)
  rw [split_trace W hs orth _ F action]
  refine sum_congr rfl fun c _ => ?_
  dsimp only [F]
  rw [map_smul,smul_eq_mul]
  change _ * (P.rep c.val).character g = _
  rw [ScalarAverages.trace _ (P.scalar c.val),← mul_assoc]
  rfl

end Positive

variable {B J : Type*} [DecidableEq B] [Fintype B] [Fintype J]

theorem advance {A : Action (B → H) E} (pos : Positive A L)
    {m : ℕ} (hm : 0 < m) (hb : Fintype.card B = m+1)
    (f : J → H) (hall : ∀ h, ∃ b g, g * f b * g⁻¹ = h) :
    LinearMap.trace ℝ E (L^(m+1)) ≤
      ∑ i : B, ((Fintype.card J : ℝ) +
       (∑ h : H, (LinearMap.trace ℝ E (L^m * A.act (slot i h)))^2) /
         (Fintype.card H : ℝ)) := by
  obtain ⟨s,hn,expansion⟩ := pos.expand
  have hc (x : s) := pos.real_type (hn x.val x.property)
  have hs (x : s) := pos.sign (hn x.val x.property)
  have h := expansion (m+1) 1
  rw [map_one,mul_one] at h
  have h1 (x : s) : x.val (some 1) = 1 := (hc x).1.at_one
  simp only [h1,mul_one] at h
  simp only [h,expansion]
  exact power_cost hm hb f hall (fun x : s => size A L x.val)
    (fun x => x.val none) (fun x g => x.val (some g)) (fun x => (hc x).1)
    (fun x => (hc x).2) hs

end Ten.Twist

#print axioms Ten.Twist.Positive.expand
#print axioms Ten.Twist.advance
