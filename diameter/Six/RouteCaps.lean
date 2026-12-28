import Six.RouteHS
import Six.RouteStochastic
import Six.RouteBatch
import Six.RouteTriple

/-! Bounds for one group of 400 walks, paper.tex lines 1889–1914 and
2382–2398. The pair estimate is used on distinct ordered pairs. A
permutation gives zero mass to coincident images of distinct letters. -/

namespace Six.RouteCaps
open Diameter250 RouteLeaf RouteStochastic NestLoss

variable {I : Type} [Fintype I] {n : ℕ}

lemma diagonal (v : Walk I n) (x a t : Fin n) (ha : a ≠ x) :
    v.joint x a t t = 0 := by
  unfold Walk.joint Walk.slice
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i h
    exact ite_eq_right (fun he => ha ((v.w j).val.injective (h.2.trans he.2.symm)))
  · rfl

private lemma distinct (hn : Room n) (v : Walk I n)
    (h2 : ∑ x : Pair (Fin n), ∑ t : Pair (Fin n),
      (v.joint x.1.1 x.1.2 t.1.1 t.1.2 - 1/((n:ℝ)*(n-1:ℝ)))^2 ≤ (n:ℝ)^(-0.016:ℝ))
    (x t : Pair (Fin n)) :
    (RouteBatch.batch v 400).joint x.1.1 x.1.2 t.1.1 t.1.2 ≤ 1.1 / (n:ℝ)^2 := by
  have hc : (Fintype.card (Pair (Fin n)) : ℝ) = (n:ℝ) * (n-1:ℝ) :=
    NestLoss.card_pair (by rw [Fintype.card_fin])
  have hp := mul_pos hn.pos (sub_pos.mpr hn.one)
  have hu : (n:ℝ)*(n-1:ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hn.pos.le
  rw [RouteBatch.pair]
  refine (RouteHS.bound hn hc hp hu _ (nn₂ v) (rows₂ v) (cols₂ v) h2 x t).trans ?_
  rw [div_le_div_iff₀ hp (pow_pos hn.pos 2)]
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn.size
  nlinarith only [mul_le_mul_of_nonneg_right hn' hn.pos.le, hn.pos]

/-- Flatten the single-letter and ordered-pair kernels simultaneously,
keeping the total discarded mass under the threshold for the next step. -/
theorem caps (hn : Room n) (v : Walk I n)
    (h1 : ∑ x, ∑ t, (v.row x t - 1/(n:ℝ))^2 ≤ (n:ℝ)^(-0.016:ℝ))
    (h2 : ∑ x : Pair (Fin n), ∑ t : Pair (Fin n),
      (v.joint x.1.1 x.1.2 t.1.1 t.1.2 - 1/((n:ℝ)*(n-1:ℝ)))^2 ≤ (n:ℝ)^(-0.016:ℝ))
    (hbad : ∑ x, v.failure x ≤ 0.0000001*(n:ℝ)) :
    RouteTriple.Caps (RouteBatch.batch v 400) := by
  constructor
  · intro x t
    rw [RouteBatch.row]
    exact RouteHS.bound hn (by rw [Fintype.card_fin]) hn.pos
      (le_self_pow₀ hn.one.le (by decide)) _ (nn v) (rows v) (cols v) h1 x t
  · intro x a ha t r
    by_cases he : t = r
    · rw [he, diagonal _ x a r ha]
      positivity
    exact distinct hn v h2 ⟨(x,a),ha.symm⟩ ⟨(t,r),he⟩
  · refine (RouteBatch.bad v 400).trans ?_
    norm_num
    linarith only [hbad, hn.pos]

end Six.RouteCaps
