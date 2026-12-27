import PowerBase

/-! Products of independent steps. Inversion reverses the order of the
two factors, so symmetry of a power uses the right-step identity. -/
noncomputable section
namespace Diameter250.Faster.Independent.PowerConv
open PowerBase

variable {G : Type*} [Group G]

theorem conv_assoc (μ ν τ : Law G) :
    conv (conv μ ν) τ = conv μ (conv ν τ) := by
  refine Law.ext' fun f => ?_
  simp only [conv_ex, mul_assoc]

theorem conv_one_left (μ : Law G) : conv (Law.pure 1) μ = μ := by
  refine Law.ext' fun f => ?_
  simp only [conv_ex, Law.ex_pure, one_mul]

theorem conv_one_right (μ : Law G) : conv μ (Law.pure 1) = μ := by
  refine Law.ext' fun f => ?_
  simp only [conv_ex, Law.ex_pure, mul_one]

theorem walk_add (μ : Law G) (j k : ℕ) :
    walk μ (j + k) = conv (walk μ j) (walk μ k) := by
  induction j with
  | zero => rw [Nat.zero_add, walk, conv_one_left]
  | succ j ih => rw [Nat.succ_add, walk, ih, ← conv_assoc, walk]

theorem walk_one (μ : Law G) : walk μ 1 = μ := by
  rw [walk, walk, conv_one_right]

theorem walk_succ_right (μ : Law G) (j : ℕ) :
    walk μ (j + 1) = conv (walk μ j) μ := by
  rw [walk_add, walk_one]

theorem conv_inv_ex {μ ν : Law G} (hμ : PowerBase.Symm μ) (hν : PowerBase.Symm ν)
    (f : G → ℝ) : (conv μ ν).ex (fun g => f g⁻¹) = (conv ν μ).ex f := by
  simp only [conv_ex, mul_inv_rev]
  refine Eq.trans (μ.ex_congr fun g => hν (fun h => f (h * g⁻¹))) ?_
  refine Eq.trans (hμ (fun g => ν.ex fun h => f (h * g))) ?_
  exact Law.ex_comm μ ν (fun g h => f (h * g))

theorem walk_symm {μ : Law G} (hμ : PowerBase.Symm μ) (j : ℕ) :
    PowerBase.Symm (walk μ j) := by
  induction j with
  | zero =>
    intro f
    simp only [walk, Law.ex_pure, inv_one]
  | succ j ih =>
    intro f
    calc
      _ = (conv (walk μ j) μ).ex f := conv_inv_ex hμ ih f
      _ = (walk μ (j + 1)).ex f := by rw [walk_succ_right]

end Diameter250.Faster.Independent.PowerConv
