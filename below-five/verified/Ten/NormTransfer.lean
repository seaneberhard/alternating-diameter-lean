import Ten.PrefixLengths
import Ten.HarmonicSum
import Ten.ErasedFields

/-!
# Controlling the adjoint product on harmonic rows

Both the operator and its adjoint preserve harmonicity. The bound
on the original operator thus controls their product.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

def revWeight (v : Perm X → ℝ) (g : Perm X) := v g⁻¹

variable (v : Perm X → ℝ)

theorem opAdj (I : Type*) [Fintype I] :
    Adj (op v id I) (op (revWeight v) id I) := by
  intro f g
  rw [onRows,flip f,onRows]
  refine Fintype.sum_equiv (Equiv.inv (Perm X)) _ _ fun h => ?_
  change _ = v (h⁻¹)⁻¹ * pair g (fun x => f (act h⁻¹ x))
  rw [inv_inv]
  congr 1
  refine Fintype.sum_equiv (act h) _ _ fun z => ?_
  change f z * g (act h z) = g (act h z) * f ((act h).symm (act h z))
  rw [Equiv.symm_apply_apply,mul_comm]

def normalRows (v : Perm X → ℝ) (I : Type*) : Module.End ℝ (Row I X) :=
  (op (revWeight v) id I).comp (op v id I)

theorem pureOp {f : Row I X} (h : Pure f) : Pure (op v id I f) :=
  on_space v id I f h

theorem pureNormal {f : Row I X} (h : Pure f) : Pure (normalRows v I f) :=
  pureOp _ (pureOp _ h)

def PureAt (v : Perm X → ℝ) (I : Type*) [Fintype I] (q : ℝ) :=
  ∀ f : Row I X, Pure f → mag (op v id I f) ≤ q*mag f

theorem magNormal {q : ℝ} (h : PureAt v I q)
    {f : Row I X} (hf : Pure f) :
    mag (normalRows v I f) ≤ q^2 * mag f := by
  let g := normalRows v I f
  have hg := pureNormal v hf
  have iden : mag g ^ 2 = pair (op v id I f) (op v id I g) := by
    rw [magSq,← Ten.SquaresOfRows.self,flip (op v id I f),opAdj v I g (op v id I f)]
    rfl
  rcases (magNN g).eq_or_lt with a|a
  · exact a.symm.le.trans (mul_nonneg (sq_nonneg _) (magNN _))
  apply le_of_mul_le_mul_right _ a
  change mag g * mag g ≤ _
  rw [← sq,iden]
  refine (magCS _ _).trans ?_
  have b := h f hf
  exact (mul_le_mul b (h g hg) (magNN _) ((magNN _).trans b)).trans_eq (by ring)

end Ten.Reload
end

/-!
## Iterations on a sum of harmonic rows

The constant in the estimate may depend on the chosen decomposition
of the input. It is independent of the number of iterations.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable (v : Perm X → ℝ) {q : ℝ}

theorem iterateNormal (h : PureAt v I q) {f : Row I X} (hf : Pure f) (m : ℕ) :
    Pure ((normalRows v I)^[m] f) ∧
    mag ((normalRows v I)^[m] f) ≤ (q^2)^m * mag f := by
  induction m with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using
      And.intro hf (le_refl (mag f))
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ⟨pureNormal _ ih.1,(magNormal v h ih.1).trans
      (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _))⟩

omit [Fintype X] in
theorem totApp (p : Finset I → Row I X) (x : I ↪ X) :
    (∑ S,p S) x = ∑ S,p S x := Finset.sum_apply _ _ _

theorem normalGlue (f : Parts I X) (m : ℕ) :
    (normalRows v I)^[m] (glue f) =
    ∑ S : Finset I, pull S ((normalRows v ↥S)^[m] (f S).val) := by
  induction m with
  | zero =>
    funext x
    rw [totApp]
    rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,map_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [Function.iterate_succ_apply']
    rfl

theorem magCoord {Y : Type*} [Fintype Y] (f : Y → ℝ) (y : Y) : |f y| ≤ mag f := by
  apply le_of_sq_le_sq _ (magNN _)
  rw [sq_abs,magSq]
  exact coord _ _

theorem normalEstimate (h : ∀ S : Finset I, PureAt v ↥S q) (f : Parts I X)
    (m : ℕ) (x : I ↪ X) :
    |(normalRows v I)^[m] (glue f) x| ≤ (q^2)^m * ∑ S, mag (f S).val := by
  rw [normalGlue,totApp,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun S _ => ?_
  exact (magCoord _ (sub S x)).trans
    (iterateNormal v (h S) (f S).property m).2

end Ten.Reload
end

/-!
## No loss when recombining the harmonic pieces

The spanning decomposition need not be orthogonal or even direct.
A bound for every iterate removes the decomposition constant.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

theorem fromPure {v : Perm X → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ S : Finset I, PureAt v ↥S q) : NormAt v I q := by
  intro f
  obtain ⟨u,rfl⟩ := onto f
  let C := ∑ S, mag (u S).val
  apply magMul hq
  refine adjTest (opAdj v I) (sq_nonneg q)
    (show 0 ≤ Fintype.card (I ↪ X) * C^2 by positivity) fun m => ?_
  change E ((normalRows v I)^[m] (glue u)) ≤ _
  apply (cap _ (normalEstimate v h u m)).trans
  rw [mul_pow,← pow_mul,← pow_mul (q^2) 2,Nat.mul_comm m 2,mul_left_comm]

end Ten.Reload
end

/-!
## Changing the names of tuple slots
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

def renameSlots (e : I ≃ J) : (I ↪ X) ≃ (J ↪ X) where
  toFun x := e.symm.toEmbedding.trans x
  invFun y := e.toEmbedding.trans y
  left_inv x := Function.Embedding.ext fun i => congrArg x (e.symm_apply_apply i)
  right_inv y := Function.Embedding.ext fun j => congrArg y (e.apply_symm_apply j)

variable (e : I ≃ J) (v : Perm X → ℝ) (f : Row J X)

theorem renameMag : mag (f ∘ renameSlots e) = mag f :=
  congrArg Real.sqrt (Equiv.sum_comp (renameSlots e) (fun x => f x ^ 2))

omit [Fintype I] [Fintype J] in
theorem renameOp : op v id I (f ∘ renameSlots e) = (op v id J f) ∘ renameSlots e := rfl

theorem renamePure (hf : Pure f) : Pure (f ∘ renameSlots e) := by
  intro i t ht
  have h : Ignores (e i) (t ∘ (renameSlots (X:=X) e).symm) := by
    intro x y a
    exact ht _ _ (fun j hj => a (e j) (fun b => hj (e.injective b)))
  apply Eq.trans _ (hf _ _ h)
  refine Fintype.sum_equiv (renameSlots e) _ _ fun x => ?_
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem renameMagOp : mag (op v id I (f ∘ renameSlots e)) = mag (op v id J f) := by
  rw [renameOp,renameMag]

include e in
theorem normEquiv {q : ℝ} (h : NormAt v I q) : NormAt v J q := by
  intro g
  rw [← renameMagOp e,← renameMag e g]
  apply h

include e in
theorem pureEquiv {q : ℝ} (h : PureAt v I q) : PureAt v J q := by
  intro g hg
  rw [← renameMagOp e,← renameMag e g]
  exact h _ (renamePure _ _ hg)

end Ten.Reload
end

/-!
## The first tuple levels from the Hilbert–Schmidt estimate
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable {v : Perm X → ℝ} {a q : ℝ}

theorem hsOp (w : Perm X → ℝ) (k : ℕ) (f : Row (Fin k) X) :
    E (op w id (Fin k) f) ≤ HS w k * E f := by
  rw [op_matrix,Matrix.toLin'_apply,HS,sum_mul]
  exact sum_le_sum fun y _ => sum_mul_sq_le_sq_mul_sq univ
    (Twist.matrix (Fin k) w id y) f

theorem normStart [Nonempty G] (u : G → Perm X) {D k : ℕ}
    (thin : Thin v D a) (hk : k ≤ D) (hq : 0 ≤ q) (ha : a ≤ q^2) :
    NormAt (mix u v) (Fin k) q := by
  intro f
  apply magMul hq
  exact (decrease u v f).trans ((hsOp v k f).trans
    (mul_le_mul_of_nonneg_right ((thin k hk).trans ha) (nn _)))

theorem normStep {I : Type*} [Fintype I] {q r : ℝ} (h : NormAt v I q) (e : q ≤ r) :
    NormAt v I r :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right e (magNN _))

theorem pureStep {I : Type*} [Fintype I] {q r : ℝ} (h : PureAt v I q) (e : q ≤ r) :
    PureAt v I r :=
  fun f hf => (h f hf).trans (mul_le_mul_of_nonneg_right e (magNN _))

end Ten.Reload
end

/-!
## Accumulating prefix costs

A linear loss suffices. There is no exponential loss in the
number of levels.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable {v : Perm X → ℝ} {d D s : ℕ} {q δ : ℝ}

theorem accumulate (hq : 0 ≤ q) (hd : 0 ≤ δ) (hs : 0 < s) (hD : s ≤ D)
    (start : ∀ k ≤ D, NormAt v (Fin k) q)
    (step : ∀ i, D < i+s → i+s ≤ d → ∀ r, 0 ≤ r → NormAt v (Fin i) r →
      PureAt v (Fin i ⊕ Fin s) (r+2*δ)) :
    ∀ k ≤ d, NormAt v (Fin k) (q+k*(2*δ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    apply fromPure (by positivity)
    intro T
    let m := Fintype.card ↥T
    have tm : m ≤ k := by simpa [m] using card_le_univ T
    by_cases lo : m ≤ D
    · have a := normEquiv (Fintype.equivFin ↥T).symm v (start m lo)
      exact fun f _ => normStep a (le_add_of_nonneg_right (by positivity)) f
    let i := m-s
    have eq : i+s = m := by omega
    have lt : i < k := by omega
    have pre := ih i lt (by omega)
    have suc := step i (by omega) (by omega) _ (by positivity) pre
    have e : Fintype.card (Fin i ⊕ Fin s) = Fintype.card ↥T := by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      exact eq
    have fin := pureEquiv (Fintype.equivOfCardEq e) v suc
    refine pureStep fin ?_
    have a : (i:ℝ)+1 ≤ k := by exact_mod_cast lt
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ 2*δ by positivity)]

end Ten.Reload
end

#print axioms Ten.Reload.opAdj
#print axioms Ten.Reload.pureNormal
#print axioms Ten.Reload.magNormal
#print axioms Ten.Reload.iterateNormal
#print axioms Ten.Reload.normalGlue
#print axioms Ten.Reload.normalEstimate
#print axioms Ten.Reload.fromPure
#print axioms Ten.Reload.renameMagOp
#print axioms Ten.Reload.normEquiv
#print axioms Ten.Reload.pureEquiv
#print axioms Ten.Reload.hsOp
#print axioms Ten.Reload.normStart
#print axioms Ten.Reload.accumulate
