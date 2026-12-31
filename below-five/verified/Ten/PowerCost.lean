import Ten.TypeCollect

/-!
# Summing the contributions of all joint components

Each rank k is at least the product of the normalized degrees. Charge
the (m+1)-st power to any of the m+1 factors with minimum degree.
The right side involves only the number of classes and the mean-square
twisted traces at power m.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {B C H J : Type*} [Fintype B] [DecidableEq B] [Fintype C]
    [Group H] [Fintype H] [Fintype J]

theorem power_cost {m : ℕ} (hm : 0 < m) (hb : Fintype.card B = m+1)
    (f : J → H) (hall : ∀ h, ∃ b g, g * f b * g⁻¹ = h)
    (k z : C → ℝ) (c : C → (B → H) → ℝ) (hc : ∀ x, Spherical (c x))
    (hk : ∀ x, degree (c x) ≤ k x) (hz : ∀ x, 0 ≤ z x) :
    ∑ x, z x^(m+1) * k x ≤ ∑ i : B, ((Fintype.card J : ℝ) +
       (∑ h : H, (∑ x, z x^m * k x * c x (slot i h))^2) / (Fintype.card H : ℝ)) := by
  let w := fun x => z x^m * k x
  let a := fun i x h => c x (slot i h)
  let d := fun x i => degree (a i x)
  let v := fun x i => w x / d x i
  have hw (x : C) : 0 ≤ w x :=
    mul_nonneg (pow_nonneg (hz x) _) (((hc x).degree_pos.le).trans (hk x))
  have hs (i : B) (x : C) : Spherical (a i x) := (hc x).at_slot i
  have hd (x : C) (i : B) : 0 < d x i := (hs i x).degree_pos
  have hv (x : C) (i : B) : 0 ≤ v x i := div_nonneg (hw x) (hd x i).le
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  calc
    _ ≤ ∑ x, ∑ i, v x i * max 1 (v x i) := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨i,_,hi⟩ := exists_min_image univ (d x) univ_nonempty
      have h : ∏ j, d x j ≤ k x := ((hc x).degree_factors).symm.trans_le (hk x)
      refine (least hm hb _ (hd x) h (hz x) i (fun j => hi j (mem_univ _))).trans ?_
      exact single_le_sum (f:=fun j => v x j * max 1 (v x j))
        (fun j _ => mul_nonneg (hv x j) ((hv x j).trans (le_max_right _ _))) (mem_univ i)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => one_block f hall (a i) (hs i) w hw

end Ten.Twist

#print axioms Ten.Twist.power_cost
