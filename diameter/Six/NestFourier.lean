import GroupDiameter.WholeGroup
import Reduction.Laws

/-!
# Tuple entries from small Specht traces

Paper.tex lines 1873–1876 and 2380. Fourier inversion on the symmetric group
followed by summation over a single fibre of the tuple action eliminates
every diagram above the tuple length.
-/

noncomputable section
open Equiv Finset GroupDiameter Matrix UnitaryRep YoungDiagram

namespace Six.NestFourier

variable {n m t : ℕ} {μ : Law (Perm (Fin n))} {Y : YoungDiagram}

/-- No copy in the tuple action implies zero average over every tuple fibre. -/
theorem vanishes (hm : m ≤ n) (hY : Y.card = n) (hi : m < level Y)
    (x y : Tuple n m) :
    (∑ g : Perm (Fin n) with g • x = y, specht n Y g⁻¹) = 0 := by
  have none : multiplicity (specht n Y) (tuples n m) = 0 :=
    Nat.eq_zero_of_not_pos (mt (multiplicity_specht_tuples_pos_iff hY hm).mp hi.not_ge)
  ext i j
  have h : (∑ g, tuples n m g y x * star (specht n Y g j i)) = 0 := by
    rw [sum_apply_mul_star_apply, multiplicity_eq_zero_iff.mp none _
      (sum_mem_intertwiners _ _ _), Matrix.zero_apply]
  rw [Matrix.sum_apply, Matrix.zero_apply, sum_filter]
  simpa only [tuples, ofMulAction_apply, ite_mul, one_mul, zero_mul, apply_inv,
    conjTranspose_apply, eq_comm (a := y)] using h

lemma term_zero (hm : m ≤ n) (hY : Y.card = n) (hi : m < level Y)
    (x y : Tuple n m) :
    (∑ g : Perm (Fin n) with g • x = y, fourierTerm μ g Y) = 0 := by
  unfold fourierTerm
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    vanishes hm hY hi x y]
  simp

lemma term_le (hp : PositiveDefinite μ) (g : Perm (Fin n)) (Y : YoungDiagram) :
    |fourierTerm μ g Y| ≤ Y.numTableaux * tr (specht n Y) μ := by
  rw [fourierTerm, abs_mul, Nat.abs_cast, trace_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Complex.abs_re_le_norm _).trans
    ((norm_trace_mul_le_traceNorm (opNorm_le_one_of_unitary
      (UnitaryRep.mem_unitaryGroup _ _)) _).trans_eq (hp _).traceNorm_eq)

def rem (μ : Law (Perm (Fin n))) (m : ℕ) : ℝ :=
  ∑ Y ∈ ofCard n with 1 ≤ level Y ∧ level Y ≤ m, Y.numTableaux * tr (specht n Y) μ

lemma fibre_bound (hp : PositiveDefinite μ) (hm : m ≤ n) (x y : Tuple n m) :
    let F := (univ.filter fun g : Perm (Fin n) => g • x = y)
    |(n.factorial:ℝ) * (μ.pr fun g => g • x = y) - F.card| ≤ rem μ m * F.card := by
  let F := (univ.filter fun g : Perm (Fin n) => g • x = y)
  let P : YoungDiagram → Prop := fun Y => 1 ≤ level Y ∧ level Y ≤ m
  have one : ∑ Y ∈ ofCard n, (if level Y = 0 then (F.card:ℝ) else 0) = F.card := by
    rw [← sum_filter, sum_const, card_level_zero, one_smul]
  have eq : (n.factorial:ℝ) * (μ.pr fun g => g • x = y) - F.card =
      ∑ Y ∈ ofCard n with P Y, ∑ g ∈ F, fourierTerm μ g Y := by
    rw [Law.pr_eq_sum, Finset.mul_sum, sum_filter (p := P), ← one]
    simp_rw [← sum_fourierTerm]
    rw [Finset.sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun Y hY => ?_
    rw [mem_ofCard] at hY
    change (∑ g ∈ F, fourierTerm μ g Y) - (if level Y = 0 then (F.card:ℝ) else 0) =
      if P Y then (∑ g ∈ F, fourierTerm μ g Y) else 0
    by_cases hz : level Y = 0
    · rw [ite_eq_left hz,ite_eq_right (show ¬P Y by unfold P; omega)]
      simp [fourierTerm_row μ _ hY hz]
    by_cases hl : level Y ≤ m
    · rw [ite_eq_right hz, ite_eq_left (show P Y by unfold P; omega),sub_zero]
    · have e : (∑ g ∈ F, fourierTerm μ g Y) = 0 := term_zero hm hY (by omega) x y
      rw [ite_eq_right hz,ite_eq_right (show ¬P Y by unfold P; omega),sub_zero,e]
  change |(n.factorial:ℝ) * (μ.pr fun g => g • x = y) - F.card| ≤ rem μ m * F.card
  rw [eq, rem, Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro Y _
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul,mul_comm (F.card:ℝ)] using
    (sum_le_sum (s := F) fun g _ => term_le hp g Y)

lemma entry (hp : PositiveDefinite μ) (hm : m ≤ n) (x y : Tuple n m) :
    |(μ.pr fun g => g • x = y) - (Fintype.card (Tuple n m) : ℝ)⁻¹| ≤
      rem μ m * (Fintype.card (Tuple n m) : ℝ)⁻¹ := by
  let F := (univ.filter fun g : Perm (Fin n) => g • x = y)
  have : MulAction.IsPretransitive (Perm (Fin n)) (Tuple n m) :=
    ⟨fun x y => (Perm.exists_extending_pair x y x.injective y.injective).imp
      fun _ => Function.Embedding.ext⟩
  have u : (n.factorial:ℝ)⁻¹ * F.card = (Fintype.card (Tuple n m) : ℝ)⁻¹ := by
    simpa [Babai.unif, Fintype.card_perm,F] using
      Babai.unif_orbit (G := Perm (Fin n)) (fun z => if z = y then (1:ℝ) else 0) x
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [← u, ← inv_mul_cancel_left₀ hn.ne' (μ.pr fun g => g • x = y)]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn), mul_left_comm (rem μ m)]
  exact mul_le_mul_of_nonneg_left (fibre_bound hp hm x y) (inv_nonneg.mpr hn.le)

end Six.NestFourier
