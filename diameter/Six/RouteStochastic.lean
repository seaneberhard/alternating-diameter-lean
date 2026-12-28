import Six.RouteLeaf
import Six.NestLoss

/-!
The retained rows and ordered-pair rows in paper.tex, lines 1894–1914
and 2382–2397. Dropping the success flags gives an average of permutation
matrices, so neither the rows nor the columns can have excess mass.
-/

namespace Six.RouteStochastic
open Finset NestLoss RouteLeaf

variable {I : Type} [Fintype I] {n : ℕ} (v : Walk I n)

theorem nn (x t : Fin n) : 0 ≤ v.row x t :=
  sum_nonneg fun j _ => v.slice_nn x t j

theorem row_le (x t : Fin n) :
    v.row x t ≤ NestLoss.row v.p.mass (fun j => (v.w j).val) x t := by
  unfold Walk.row Walk.slice NestLoss.row NestLoss.slice
  exact sum_le_sum fun j _ => by split_ifs <;> first | exact le_rfl | exact v.p.nn j | grind

theorem rows (x : Fin n) : ∑ t, v.row x t ≤ 1 := by
  refine (sum_le_sum fun t _ => row_le v x t).trans_eq ?_
  rw [NestLoss.row_total, v.p.total]

theorem cols (t : Fin n) : ∑ x, v.row x t ≤ 1 := by
  refine (sum_le_sum fun x _ => row_le v x t).trans_eq ?_
  unfold NestLoss.row NestLoss.slice
  rw [sum_comm]
  simp [← Equiv.eq_symm_apply, v.p.total]

theorem nn₂ (x t : Pair (Fin n)) :
    0 ≤ v.joint x.val.1 x.val.2 t.val.1 t.val.2 := by
  unfold Walk.joint
  exact sum_nonneg fun j _ => by split <;> [exact v.slice_nn _ _ j; exact le_rfl]

theorem joint_le (x t : Pair (Fin n)) :
    v.joint x.val.1 x.val.2 t.val.1 t.val.2 ≤
      pairLaw v.p.mass (fun j => (v.w j).val) x t := by
  rw [pairLaw_joint]
  unfold Walk.joint Walk.slice NestLoss.joint NestLoss.row NestLoss.slice
  refine sum_le_sum fun j _ => ?_
  split_ifs <;> first | exact le_rfl | exact v.p.nn j | grind

theorem rows₂ (x : Pair (Fin n)) :
    ∑ t : Pair (Fin n), v.joint x.val.1 x.val.2 t.val.1 t.val.2 ≤ 1 := by
  refine (sum_le_sum fun t _ => joint_le v x t).trans_eq ?_
  unfold pairLaw
  rw [sum_comm]
  simp [v.p.total]

private lemma pair_eq (g : Equiv.Perm (Fin n)) (x t : Pair (Fin n)) :
    actPair g x = t ↔ x = actPair g.symm t := by
  simp only [Subtype.ext_iff, Prod.ext_iff, actPair, ← Equiv.eq_symm_apply]

theorem cols₂ (t : Pair (Fin n)) :
    ∑ x : Pair (Fin n), v.joint x.val.1 x.val.2 t.val.1 t.val.2 ≤ 1 := by
  refine (sum_le_sum fun x _ => joint_le v x t).trans_eq ?_
  unfold pairLaw
  rw [sum_comm]
  simp [pair_eq, v.p.total]

end Six.RouteStochastic
