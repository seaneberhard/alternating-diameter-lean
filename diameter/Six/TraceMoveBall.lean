import Six.Obstruction

/-! Passing from displacement of generators to displacement on a word ball,
as in paper.tex lines 1397–1405 and 2093–2098. -/

namespace Six.TraceMoveBall

open Babai.Alt Vtlean.NonVN TraceFinal

variable {n k : ℕ} {S : Finset (A n)} {r s : ℝ} {g : A n}

theorem mem_ball_one (hg : g ∈ S) : g ∈ ball S 1 :=
  subset_ball le_rfl hg

theorem D_le_of_mem_ball (z : OnAlt.Vector n k) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hS : ∀ u ∈ S, D z u ≤ s) (hg : g ∈ ball S r) : D z g ≤ r * s := by
  obtain ⟨w, hw, hlen, rfl⟩ := (mem_ball_iff hr).mp hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlen hs)
  clear hlen hg
  induction w with
  | nil => simp [D]
  | cons u w ih =>
    rw [List.forall_mem_cons] at hw
    have hu : D z u ≤ s := by
      rcases hw.1 with h | h
      · exact hS _ h
      · rw [← D_inv]
        exact hS _ h
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (D_mul _ _ _).trans (add_le_add hu (ih hw.2))

end Six.TraceMoveBall
