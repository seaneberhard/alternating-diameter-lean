import Ten.ClassKernel
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Normalized class functions on a product

A spherical function on a product factors over the coordinates.
This proof needs only the averaging identity and conjugacy invariance.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {B H : Type*} [DecidableEq B] [Group H]

abbrev slot (i : B) : H →* (B → H) := MonoidHom.mulSingle (fun _ : B => H) i

theorem slot_eq (i : B) (x : H) : slot i x i = x := Pi.mulSingle_eq_same _ _
theorem slot_ne {i j : B} (hne : j ≠ i) (x : H) : slot i x j = 1 :=
  Pi.mulSingle_eq_of_ne hne _

theorem slot_conj (a : B → H) (i : B) (x : H) :
    a * slot i x * a⁻¹ = slot i (a i * x * (a i)⁻¹) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Pi.mul_apply,Pi.inv_apply,slot_eq]
  · simp only [Pi.mul_apply,Pi.inv_apply,slot_ne h,mul_one,mul_inv_cancel]

variable [Fintype B] [Fintype H]

theorem sum_coordinate (f : H → ℝ) (i : B) :
    (Fintype.card H : ℝ) * (∑ a : B → H, f (a i)) = Fintype.card (B → H) * ∑ h, f h := by
  calc
    _ = ∑ _ : H, ∑ a : B → H, f (a i) := by simp
    _ = ∑ h : H, ∑ a : B → H, f (a i * h) := by
      refine sum_congr rfl fun h _ => ?_
      symm
      exact Fintype.sum_equiv (Equiv.mulRight (slot i h)) _ _
        fun a => by simp only [Equiv.coe_mulRight,Pi.mul_apply,slot_eq]
    _ = ∑ _a : B → H, ∑ h, f h := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.mulLeft (a i)) _ _ fun _ => rfl
    _ = _ := by simp

variable {c : (B → H) → ℝ} (hc : Spherical c)

include hc

theorem Spherical.at_slot (i : B) : Spherical (fun x => c (slot i x)) := by
  refine ⟨by rw [map_one,hc.at_one],fun x => by rw [map_inv,hc.inv],
    fun x y => by rw [map_mul,map_mul,map_inv,hc.conj],?_⟩
  intro x y
  have e := sum_coordinate (fun a => c (slot i (x*a*y*a⁻¹))) i
  have step (a : B → H) :
      c (slot i (x * a i * y * (a i)⁻¹)) = c (slot i x * a * slot i y * a⁻¹) := by
    simp only [mul_assoc]
    rw [map_mul,← mul_assoc a,slot_conj,← mul_assoc (a i)]
  simp only [step, hc.product] at e
  apply mul_left_cancel₀ (card_pos (B → H)).ne'
  exact e.symm.trans (by ring)

theorem Spherical.one_more (i : B) (x : B → H) (hx : x i = 1) (y : H) :
    c (x * slot i y) = c x * c (slot i y) := by
  have equal (a : B → H) : c (x * a * slot i y * a⁻¹) = c (x * slot i y) := by
    let b := slot i (a i)
    have e : x * a * slot i y * a⁻¹ = b * (x * slot i y) * b⁻¹ := by
      rw [mul_assoc x a, mul_assoc x,slot_conj]
      funext j
      by_cases h : j = i
      · subst j
        simp [b,Pi.mul_apply,Pi.inv_apply,hx]
      · simp only [b,Pi.mul_apply,Pi.inv_apply,slot_ne h,mul_one,one_mul,inv_one]
    rw [e,hc.conj]
  have e := hc.product x (slot i y)
  simp only [equal,sum_const,card_univ,nsmul_eq_mul] at e
  exact mul_left_cancel₀ (card_pos _).ne' e

theorem Spherical.factors (x : B → H) : c x = ∏ i, c (slot i (x i)) := by
  let part (S : Finset B) := fun i => if i ∈ S then x i else 1
  have e (S : Finset B) : c (part S) = ∏ i ∈ S, c (slot i (x i)) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show part ∅ = 1 by funext i; simp [part],hc.at_one,prod_empty]
    | @insert i S hi ih =>
      have he : part (insert i S) = part S * slot i (x i) := by
        funext j
        by_cases h : j = i
        · subst j; simp [part,hi]
        · simp [part,h]
      rw [he,hc.one_more i _ (by simp [part,hi]),ih,prod_insert hi,mul_comm]
  simpa [part] using e univ

theorem Spherical.mass_factors : mass c = ∏ i : B, mass (fun a : H => c (slot i a)) := by
  unfold mass
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => by rw [hc.factors x,prod_pow]

end Ten.Twist

#print axioms Ten.Twist.Spherical.mass_factors
#print axioms Ten.Twist.Spherical.at_slot
