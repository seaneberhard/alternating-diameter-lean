import Ten.PowerStep

/-!
# Monotonicity of the tuple trace in time and in tuple length

The weights may have arbitrary sizes. Only their nonnegativity, their
sum, and positivity of the indicated tuple matrix are used.
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {I X : Type*} [Fintype I] [Fintype X] (w : I → ℝ) (g : I → Perm X)

theorem word_sum (norm : ∑ i, w i = 1) (k : ℕ) :
    ∑ v, wordWeight w k v = 1 := by
  induction k with
  | zero => simp [wordWeight]
  | succ k ih =>
    let e : I × (Fin k → I) ≃ (Fin (k+1) → I) := Fin.consEquiv (fun _ => I)
    have h (i : I) (v : Fin k → I) :
        wordWeight w (k+1) (e (i,v)) = w i * wordWeight w k v := by
      simp [wordWeight,Fin.prod_univ_succ,e,Fin.consEquiv_apply]
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [h,← mul_sum,ih,mul_one,norm]

theorem rotated_trace {Y : Type*} [Fintype Y] [DecidableEq Y] (K : Matrix Y Y ℝ)
    (hp : K.PosSemidef) (p : Perm Y) :
    (K * p.permMatrix ℝ).trace ≤ K.trace := by
  change ∑ x, (K x ᵥ* p.permMatrix ℝ) x ≤ ∑ x, K x x
  simp only [vecMul_permMatrix,Function.comp_apply]
  have h := sum_le_sum (s:=univ) (fun x _ => diagonal K hp x (p.symm x))
  rw [← mul_sum,sum_add_distrib,Equiv.sum_comp p.symm (fun x => K x x)] at h
  linarith

theorem trace_time {t : ℕ} (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1)
    (pos : (matrix (Fin t) w g).PosSemidef) : Antitone (traceAt w g t) := by
  apply antitone_nat_of_succ_le
  intro k
  let A := matrix (Fin t) w g
  change (A^(k+1)).trace ≤ (A^k).trace
  have h : A = ∑ i, w i • matRep (Fin t) X (g i) := matrix_sum _ _ _
  rw [pow_succ]
  calc
    _ = ∑ i, w i * (A^k * matRep (Fin t) X (g i)).trace := by
      conv_lhs => arg 1; arg 2; rw [h]
      simp only [Finset.mul_sum,mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
    _ ≤ ∑ i, w i * (A^k).trace := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      exact rotated_trace _ (pos.pow k) (post (Fin t) X (g i))⁻¹
    _ = _ := by rw [← sum_mul,norm,one_mul]

theorem trace_length {s t : ℕ} (hst : s ≤ t) (ht : t ≤ Fintype.card X)
    (pos : (matrix (Fin t) w g).PosSemidef) (k : ℕ) :
    traceAt w g s k ≤ traceAt w g t k := by
  have p := pos.pow k
  rw [word_power] at p
  have h := monotone _ _ p (by simpa using ht) s (by simpa using hst)
  rw [word_mom,word_mom]
  rwa [Fintype.card_fin] at h

theorem trace_word (s k m : ℕ) :
    traceAt (wordWeight w k) (wordAction g k) s m = traceAt w g s (k*m) := by
  rw [traceAt,traceAt,pow_mul,word_power (Fin s) w g]

end Ten.Twist

#print axioms Ten.Twist.trace_time
#print axioms Ten.Twist.trace_length
