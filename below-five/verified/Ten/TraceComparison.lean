import Ten.HalfLaw
import Ten.TraceMono

/-!
# A trace comparison for inserting a contraction

Let A and B be two positive matrices. To compare traces of powers it
suffices that tr(A^i (B-A)) is nonnegative for every i. Indeed the
difference between the two adjacent mixed traces with j+1 factors B
dominates the same expression with j factors B. The remainder is a
positive quadratic form in B-A. This avoids eigenvalue inequalities.
-/

open Matrix Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Insert

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {A B : Matrix X X ℝ}

omit [DecidableEq X] in
theorem mixedSquare (ha : ∃ U : Matrix X X ℝ, A = Uᴴ * U) (hb : B.PosSemidef)
    (D : Matrix X X ℝ) (hd : Dᴴ = D) :
    0 ≤ (A * D * B * D).trace := by
  obtain ⟨U,rfl⟩ := ha
  have e := (hb.mul_mul_conjTranspose_same (U*D)).trace_nonneg
  rw [conjTranspose_mul,hd] at e
  rw [mul_assoc Uᴴ U D,mul_assoc Uᴴ,mul_assoc Uᴴ,trace_mul_comm]
  simpa only [mul_assoc] using e

theorem mixed (ha : ∀ i : ℕ, ∃ U : Matrix X X ℝ, A^i = Uᴴ * U) (hb : B.PosSemidef)
    (hd : (B-A)ᴴ = B-A) (h : ∀ i : ℕ, 0 ≤ (A^i * (B-A)).trace)
    (i j : ℕ) : 0 ≤ (A^i * (B-A) * B^j).trace := by
  induction j generalizing i with
  | zero => simpa only [pow_zero,mul_one] using h i
  | succ j ih =>
    have left := mixedSquare (ha i) (hb.pow j) _ hd
    have right := ih (i+1)
    have e : (A^i * (B-A) * B^(j+1)).trace =
        (A^i * (B-A) * B^j * (B-A)).trace + (A^(i+1) * (B-A) * B^j).trace := by
      rw [pow_succ,← mul_assoc,Matrix.mul_sub (A^i * (B-A) * B^j),
        trace_sub,trace_mul_comm (A^i * (B-A) * B^j) A,pow_succ']
      simp only [mul_assoc,sub_add_cancel]
    rw [e]
    exact add_nonneg left right

theorem compare (pa : A.PosSemidef) (pb : B.PosSemidef)
    (ha : ∀ i : ℕ, ∃ U : Matrix X X ℝ, A^i = Uᴴ * U)
    (h : ∀ i : ℕ, (A^i*A).trace ≤ (A^i*B).trace) (m : ℕ) :
    (A^m).trace ≤ (B^m).trace := by
  have hd : (B-A)ᴴ = B-A := by rw [conjTranspose_sub,pb.isHermitian.eq,pa.isHermitian.eq]
  have p (i : ℕ) : 0 ≤ (A^i * (B-A)).trace := by
    rw [Matrix.mul_sub,trace_sub]
    exact sub_nonneg.mpr (h i)
  have line (i j : ℕ) : (A^(i+j)).trace ≤ (A^i*B^j).trace := by
    induction j generalizing i with
    | zero => simp
    | succ j ih =>
      rw [show i+(j+1)=i+1+j by omega]
      refine (ih (i+1)).trans ?_
      have u := mixed ha pb hd p i j
      rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_nonneg] at u
      rwa [pow_succ,pow_succ',← mul_assoc]
  simpa using line 0 m

end Ten.Insert
end

/-!
## Insertion of a probability law before an independent quotient

In every tuple action, inserting B on the left of Q can only decrease
the trace of the m-th power of the independent quotient. No symmetry
is required of either law.
-/

open Matrix Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Law
open Ten.Twist

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} (p q : Law H) (t : ℕ)

theorem opDrop (K : Matrix (Fin t ↪ Fin n) (Fin t ↪ Fin n) ℝ) (hp : K.PosSemidef) :
    (K * p.op t).trace ≤ K.trace := by
  rw [op,matrix_sum,Finset.mul_sum,Matrix.trace_sum]
  calc
    _ ≤ ∑ g, p.w g * K.trace := by
      refine sum_le_sum fun g _ => ?_
      rw [mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
      have same : matRep (Fin t) (Fin n) g.val =
          ((post (Fin t) (Fin n) g.val)⁻¹).permMatrix ℝ := by
        ext x y
        rw [matRep_apply]
        have f : ((post (Fin t) (Fin n) g.val)⁻¹) x = y ↔ ∀ a, x a = g.val (y a) := by
          rw [Perm.inv_def,Equiv.symm_apply_eq]
          exact ⟨fun h a => congrArg (fun v : Fin t ↪ Fin n => v a) h,fun h => Function.Embedding.ext h⟩
        simp only [← f]
        simp [Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,eq_comm]
      rw [same]
      exact mul_le_mul_of_nonneg_left (rotated_trace K hp _) (p.nn _)
    _ = _ := by rw [← sum_mul,p.total,one_mul]

theorem dropFactor (K : Matrix (Fin t ↪ Fin n) (Fin t ↪ Fin n) ℝ) (hp : K.PosSemidef) :
    (K * (p.prod q).gram.op t).trace ≤ (K*q.gram.op t).trace := by
  have h := opDrop p.gram t (q.op t * K * (q.op t)ᴴ) (hp.mul_mul_conjTranspose_same _)
  rw [op_gram] at h
  rw [mul_assoc (q.op t),mul_assoc (q.op t),trace_mul_comm (q.op t)] at h
  rw [trace_mul_comm (q.op t)] at h
  rw [op_gram,op_gram,op_prod,conjTranspose_mul]
  simpa only [mul_assoc] using h

theorem asTrace (m : ℕ) :
    traceAt p.w (fun g : H => g.val) t m = (p.op t ^ m).trace := by
  rw [traceAt]
  congr 10
  exact Subsingleton.elim _ _

theorem insertTrace (m : ℕ) :
    traceAt (p.prod q).gram.w (fun g : H => g.val) t m ≤
      traceAt q.gram.w (fun g : H => g.val) t m := by
  rw [asTrace,asTrace]
  apply Insert.compare ((p.prod q).op_pos t) (q.op_pos t)
  · intro i
    exact ⟨((p.prod q).halfLaw i).op t,by rw [← op_gram,half_op]⟩
  · exact fun i => dropFactor p q t _ (((p.prod q).op_pos t).pow i)

end Ten.Law
end

#print axioms Ten.Insert.compare
#print axioms Ten.Law.insertTrace
