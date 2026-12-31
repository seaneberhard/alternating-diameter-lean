import Ten.VolumeTrace
import Ten.TraceComparison

/-!
# Turning a pointwise tuple bound into the initial trace

Even a factor of two on the upper side suffices. There is no
uniformity assumption on individual weights of the walk.
-/

open Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n a t d : ℕ} {G E : Type*} [Fintype G] [Nonempty G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Subgroup (Perm (Fin n))}
    (ρ : Acting L E) (ξ : E) {R W : ℝ}
open Matrix Ten.Twist
theorem column (P : Law L) (y : Fin t ↪ Fin n) :
    ∑ x, P.op t x y = 1 := by
  rw [Law.op,matrix]
  simp only [Matrix.of_apply]
  rw [sum_comm,← P.total]
  refine sum_congr rfl fun g _ => ?_
  have e (x : Fin t ↪ Fin n) :
      (∀ i, x i = g.val (y i)) ↔ x = post (Fin t) (Fin n) g.val y :=
    ⟨fun h => Function.Embedding.ext h,fun h i => congrArg (fun z => z i) h⟩
  simp only [e,sum_ite_eq',mem_univ,ite_true]

theorem entryNN (P : Law L) (x y : Fin t ↪ Fin n) :
    0 ≤ P.op t x y := by
  rw [Law.op,matrix,Matrix.of_apply]
  refine sum_nonneg fun g _ => ?_
  split
  · exact P.nn g
  · exact le_rfl

theorem traceSum (P : Law L) :
    traceAt P.gram.w (fun g : L => g.val) t 1 =
    ∑ y, ∑ x, P.op t x y * P.op t x y := by
  rw [Law.asTrace,pow_one,Law.op_gram,trace]
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,star_trivial]

theorem upperTrace (P : Law L) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ x y, P.op t x y ≤ K/(n.descFactorial t:ℝ)) :
    traceAt P.gram.w (fun g : L => g.val) t 1 ≤ K := by
  rw [traceSum]
  calc
    _ ≤ ∑ _y : Fin t ↪ Fin n, K/(n.descFactorial t:ℝ) := by
      refine sum_le_sum fun y _ => ?_
      calc
        _ ≤ ∑ x, K/(n.descFactorial t:ℝ)*P.op t x y :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hu x y) (entryNN P x y)
        _ = _ := by rw [← mul_sum,column,mul_one]
    _ ≤ K := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin,
        Fintype.card_fin,mul_comm]
      by_cases h : (n.descFactorial t:ℝ) = 0
      · simpa only [h,mul_zero] using hk
      · exact (div_mul_cancel₀ K h).le

theorem startUpper (P : Law L) (hu : ∀ x y, P.op t x y ≤ 2/(n.descFactorial t:ℝ))
    (pay : ρ.rmsSq ξ P ≤ W) : AtTrace ρ ξ t (4*W) :=
  ⟨P,upperTrace P (by norm_num) hu,(rmsGram ρ ξ P).trans
    (mul_le_mul_of_nonneg_left pay (by norm_num))⟩

end Ten.Reload
end

#print axioms Ten.Reload.column
#print axioms Ten.Reload.entryNN
#print axioms Ten.Reload.traceSum
#print axioms Ten.Reload.upperTrace
#print axioms Ten.Reload.startUpper
