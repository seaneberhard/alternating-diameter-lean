import Ten.TypeLowest
import Ten.ClassCollect
import Ten.TraceBlocks

/-!
# Recovering the mean squared twisted trace

Normalize each spherical function to norm one. Collecting the weights
associated to equal functions then gives exactly the mean square on a
single block. Only the number of conjugacy classes is lost.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {H J A C : Type*} [Group H] [Fintype H] [Fintype C] [Fintype A]
    [Fintype J] (f : J → H) (hall : ∀ h, ∃ b g, g * f b * g⁻¹ = h)

theorem scaled_parseval {c : A → H → ℝ} (hc : ∀ a, Spherical (c a))
    (hinj : Function.Injective c) (w : A → ℝ) :
    ∑ h, (∑ a, w a * degree (c a) * c a h)^2 =
      Fintype.card H * ∑ a, (w a)^2 := by
  rw [parseval hc hinj (fun a => w a * degree (c a)),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_pow,← (hc a).degree_sq]
  ring

theorem group_weights [DecidableEq A] (w : C → ℝ) (l : C → A) (c : A → H → ℝ)
    (hc : ∀ a, Spherical (c a)) (h : H) :
    ∑ a, TraceBlocks.coeff (fun x => w x / degree (c (l x))) l a * degree (c a) * c a h =
      ∑ x, w x * c (l x) h := by
  unfold TraceBlocks.coeff
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [div_mul_cancel₀ _ (hc (l x)).degree_pos.ne']

include hall in
theorem one_block (c : C → H → ℝ) (hc : ∀ x, Spherical (c x))
    (w : C → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, (w x / degree (c x)) * max 1 (w x / degree (c x)) ≤
      Fintype.card J + (∑ h, (∑ x, w x * c x h)^2) / (Fintype.card H : ℝ) := by
  let Y := Set.range c
  let l : C → Y := fun x => ⟨c x,x,rfl⟩
  let e : Y → H → ℝ := Subtype.val
  have pos (y : Y) : Spherical (e y) := by
    obtain ⟨x,hx⟩ := y.property
    change Spherical y.val
    rw [← hx];exact hc x
  have inj : Function.Injective e := Subtype.val_injective
  let v := fun x => w x / degree (c x)
  have hv (x : C) : 0 ≤ v x := div_nonneg (hw x) (hc x).degree_pos.le
  have bound := TraceBlocks.collect v hv l
  have cnt := class_count pos inj f hall
  have eq := scaled_parseval pos inj (TraceBlocks.coeff v l)
  have val (h : H) : ∑ a, TraceBlocks.coeff v l a * degree (e a) * e a h =
      ∑ x, w x * c x h := group_weights w l e pos h
  simp only [val] at eq
  rw [eq,mul_div_cancel_left₀ _ (card_pos H).ne']
  refine bound.trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact add_le_add_left (Nat.cast_le.mpr cnt) _

end Ten.Twist

#print axioms Ten.Twist.one_block
