import Six.Reduction

/-! The accurate tuple laws used in paper.tex, lines 2380 and 2469, supply
the collision bound in the return test. Compare Sharper/RandomPrefix.lean,
lines 63–69, and Reduction/Laws.lean, lines 173–176 and 213–216. -/

noncomputable section
namespace Six.RouteExitTuple
open GroupDiameter Babai.Alt Six.OnAlt

/-- Present a finite distribution by its linear mean on the support.
This is definitionally the presentation in RandomPrefix. -/
def asMean {I : Type*} (π : Law I) : Babai.Law π.support where
  mean :=
    { toFun := π.ex
      map_add' := fun f g => π.ex_add f g
      map_smul' := fun c f => π.ex_const_mul c f }
  cap _ _ h := π.ex_le_const_support h

def Precise {n : ℕ} (V : Law (A n)) (k : ℕ) : Prop :=
  (asMean V).Mixes (Tuples n k) (precision n k)

variable {n t : ℕ} {V : Law (A n)}

/-- A relative error bound gives a collision bound linear in the error.
In each row of the transition matrix we use the maximum entry to bound
one factor and sum the other factor exactly. -/
theorem collisions_le {ε : ℝ} (ht : t ≤ n)
    (h : (asMean V).Mixes (Tuples n t) ε) :
    collisions t (extend V) ≤ 1 + ε := by
  classical
  let N : ℝ := Fintype.card (Tuple n t)
  have : Nonempty (Tuple n t) := ⟨Fin.castLEEmb ht⟩
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p (x y : Tuple n t) := (extend V).pr fun g => g • x = y
  have hmax (x y : Tuple n t) : p x y ≤ (1 + ε) * N⁻¹ := by
    have hxy := (abs_le.mp (Babai.Law.mixes_iff.mp h x y)).2
    unfold p extend
    rw [Law.pr_map, Law.pr_eq]
    change (asMean V).mean (fun g => if g • x = y then 1 else 0) ≤ _
    rw [add_mul, one_mul, add_comm]
    exact sub_le_iff_le_add.mp hxy
  have hsum (x : Tuple n t) : ∑ y, p x y = 1 :=
    ((extend V).map (fun g => g • x)).sum_pr
  calc
    collisions t (extend V) ≤ ∑ _x : Tuple n t, (1 + ε) * N⁻¹ := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        ∑ y, p x y ^ 2 ≤ ∑ y, (1 + ε) * N⁻¹ * p x y := by
          apply Finset.sum_le_sum
          intro y _
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax x y) ((extend V).pr_nonneg _)
        _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * ((1 + ε) * N⁻¹) = _
      rw [mul_left_comm, mul_inv_cancel₀ hN, mul_one]

theorem mixes (hn : 2 ≤ n) (ht : t ≤ n) (ht2 : 2 ≤ t) (h : Precise V t) :
    GroupDiameter.Mixes (extend V) t := by
  refine ⟨ht, (collisions_le ht h).trans ?_⟩
  linarith only [precision_lt (show 1 ≤ t by omega) hn]

end Six.RouteExitTuple
