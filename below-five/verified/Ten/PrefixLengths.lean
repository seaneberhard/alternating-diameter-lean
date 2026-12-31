import Ten.PowerGrowth
import Mathlib.Analysis.Real.Sqrt
import Ten.ConditionalTests
import Ten.GoodPrefixes
import Mathlib.Logic.Equiv.Fintype
import Ten.BadPrefixes

/-!
# Taking square roots of energy estimates
-/

open Finset Ten.SquaresOfRows
noncomputable section
namespace Ten.Reload

variable {Y : Type*} [Fintype Y]
def mag (f : Y → ℝ) := Real.sqrt (E f)

theorem magNN (f : Y → ℝ) : 0 ≤ mag f := Real.sqrt_nonneg _

theorem magSq (f : Y → ℝ) : mag f ^ 2 = E f := Real.sq_sqrt (nn _)

theorem magCS (f g : Y → ℝ) : pair f g ≤ mag f * mag g := by
  apply le_of_sq_le_sq _ (mul_nonneg (magNN _) (magNN _))
  rw [mul_pow,magSq,magSq]
  exact cs _ _

theorem magTest {f : Y → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (p : ∀ g, pair f g ≤ a * mag g) : mag f ≤ a := by
  rcases (magNN f).eq_or_lt with h|h
  · exact h.symm.le.trans ha
  apply le_of_mul_le_mul_right _ h
  rw [← sq,magSq,← Ten.SquaresOfRows.self]
  apply p

theorem magTriangle (f g : Y → ℝ) : mag (f + g) ≤ mag f + mag g := by
  apply magTest (add_nonneg (magNN _) (magNN _))
  intro z
  have h : pair (f + g) z = pair f z + pair g z := by
    simp only [pair,Pi.add_apply,add_mul,sum_add_distrib]
  rw [h,add_mul]
  exact add_le_add (magCS _ _) (magCS _ _)

theorem magLe {f : Y → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : E f ≤ c^2) :
    mag f ≤ c := by
  apply le_of_sq_le_sq _ hc
  rwa [magSq]

theorem magMul {f g : Y → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : E f ≤ c^2*E g) :
    mag f ≤ c*mag g := by
  apply magLe (mul_nonneg hc (magNN _))
  rwa [mul_pow,magSq]

theorem ofMag {f g : Y → ℝ} {c : ℝ} (h : mag f ≤ c*mag g) :
    E f ≤ c^2*E g := by
  simpa only [mul_pow,magSq] using pow_le_pow_left₀ (magNN _) h 2

end Ten.Reload
end

/-!
## Contracting a vector of row lengths

Entrywise positivity lets us forget the suffix on exceptional rows.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

def magnitudes (F : Row (I ⊕ J) X) : Row I X := fun x => mag (slice F x)

variable (F K : Row (I ⊕ J) X)

theorem rowE : E (magnitudes F) = E F := by
  rw [separateE F]
  change ∑ x, (mag (slice F x))^2 = _
  simp only [magSq]

theorem rowMag : mag (magnitudes F) = mag F := by rw [mag,mag,rowE]

theorem magnitudesPair (g : Perm X) :
    pair F (fun z => K (act g z)) ≤
      pair (magnitudes F) (fun x => magnitudes K (act g x)) := by
  unfold pair
  rw [separateSum]
  refine sum_le_sum fun x _ => ?_
  have h : mag (fun y => K (act g (join x y))) = mag (slice K (act g x)) := by
    refine congrArg Real.sqrt (Fintype.sum_equiv (moveRow (J:=J) g
      (show act g x = act g x from rfl)) _ _ (fun y => ?_))
    simp only [slice,movedJoin g (show act g x = act g x from rfl)]
  exact (magCS (slice F x) (fun y => K (act g (join x y)))).trans_eq
    (congrArg (mag (slice F x)*·) h)

theorem forgetSuffix {w : Perm X → ℝ} (pos : ∀ g, 0 ≤ w g) :
    mag (op w id (I ⊕ J) F) ≤ mag (op w id I (magnitudes F)) := by
  apply magTest (magNN _)
  intro v
  rw [← rowMag v]
  refine le_trans ?_ (magCS _ _)
  rw [onRows,onRows]
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (magnitudesPair F v g) (pos g)

end Ten.Reload
end

/-!
## Uniform relabelling sends an injection to a uniform injection
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable (f : Row I X)

omit [Fintype X] in
theorem moveBetween (x y : I ↪ X) : ∃ g : Perm X, act g x = y := by
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair x y x.injective y.injective
  exact ⟨p,Function.Embedding.ext hp⟩

theorem sameMean (x y : I ↪ X) :
    U (fun g : Perm X => f (act g.symm x)) = U (fun g : Perm X => f (act g.symm y)) := by
  obtain ⟨p,hp⟩ := moveBetween x y
  refine U_equiv (Equiv.mulLeft p) _ _ fun g => ?_
  rw [← hp]
  change _ = f ((act g).symm ((act p).symm (act p x)))
  rw [Equiv.symm_apply_apply]
  rfl

theorem uniformRow (x : I ↪ X) : U (fun g : Perm X => f (act g.symm x)) = U f := by
  let _ : Nonempty (I ↪ X) := ⟨x⟩
  have e (g : Perm X) : U (fun y => f (act g.symm y)) = U f :=
    U_equiv (act g.symm) _ _ (fun _ => rfl)
  calc
    _ = U (fun y : I ↪ X => U fun g : Perm X => f (act g.symm y)) := by
      simp only [fun y => sameMean f y x,U_const]
    _ = _ := by rw [U_comm]; simp only [e,U_const]

theorem signedRow {a : Perm X → ℝ} {D : ℝ}
    (bound : ∀ g, (Fintype.card (Perm X):ℝ)*|a g| ≤ D) (x : I ↪ X) :
    |op a id I f x| ≤ D * U (fun z => |f z|) := by
  change |∑ g, a g * f (act g.symm x)| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  exact (U_dom bound (fun g => abs_nonneg (f (act g.symm x)))).trans_eq
    (congrArg (D*·) (uniformRow (fun z => |f z|) x))

end Ten.Reload
end

/-!
## A bounded signed density on vectors supported by a small set
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable {Y : Type*} [Fintype Y] (S : Finset Y) {f : Y → ℝ}

theorem sparseCS (supp : ∀ x ∉ S, f x = 0) :
    (∑ x, |f x|)^2 ≤ S.card * E f := by
  have eq : ∑ x ∈ S, |f x| = ∑ x, |f x| :=
    sum_subset (subset_univ _) (fun x _ hx => by rw [supp x hx,abs_zero])
  rw [← eq]
  have a := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |f i|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at a
  exact a.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _))

theorem sparseMean (supp : ∀ x ∉ S, f x = 0) :
    Fintype.card Y * (U (fun z => |f z|))^2 ≤ share S * E f := by
  cases isEmpty_or_nonempty Y with
  | inl h => simp [share]
  | inr h =>
    have p : 0 < (Fintype.card Y:ℝ) := by positivity
    rw [U,share,div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) p]
    exact le_trans (le_of_eq (by ring : _ = (∑ x, |f x|)^2 * (Fintype.card Y:ℝ)^2))
      (mul_le_mul_of_nonneg_right (sparseCS S supp) (sq_nonneg _))

theorem signedSparse {v : Perm X → ℝ} {D : ℝ}
    (bound : ∀ g, (Fintype.card (Perm X):ℝ)*|v g| ≤ D) (T : Finset (I ↪ X))
    {g : Row I X} (supp : ∀ x ∉ T, g x = 0) :
    E (op v id I g) ≤ D^2 * share T * E g := by
  refine (cap _ (signedRow g bound)).trans ?_
  rw [mul_pow,mul_left_comm (Fintype.card (I ↪ X):ℝ) (D^2),mul_assoc (D^2) (share T)]
  exact mul_le_mul_of_nonneg_left (sparseMean T supp) (sq_nonneg _)

end Ten.Reload
end

/-!
## Factoring the relabelling operator

Uniform averaging on the left can only decrease energy.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable (u : G → Perm X) (w : Perm X → ℝ) (f : Row I X) (b : ℕ)

omit [Fintype I] in
theorem mixApply (z : I ↪ X) :
    op (mix u w) id I f z = U (fun i => op w id I f (act (u i).symm z)) := by
  change ∑ g, mix u w g * f (act g.symm z) = _
  rw [mixMean u w (fun g => f (act g.symm z))]
  simp only [← U_mul,← U_sum]
  rfl

theorem decrease [Nonempty G] : E (op (mix u w) id I f) ≤ E (op w id I f) := by
  have a := sum_le_sum (s:=univ) fun (z : I ↪ X) _ =>
    U_cs (fun i => op w id I f (act (u i).symm z))
  simp only [E,mixApply]
  refine a.trans ?_
  rw [← U_sum]
  refine U_le fun i => ?_
  exact (Equiv.sum_comp (act (u i).symm) (fun y => (op w id I f y)^2)).le

omit [Fintype I] in
theorem mixParts :
    op (mix u w) id I f =
    op (mix u (high b w)) id I f + op (mix u (lo b w)) id I f := by
  funext x
  simp only [Pi.add_apply,mixApply,← U_add]
  congr 1
  funext i
  simp only [high,op,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,sub_mul,
    sum_sub_distrib,sub_add_cancel]

theorem topPart (hf : Pure f) (hb : b < Fintype.card I) :
    op (mix u (high b w)) id I f = op (mix u w) id I f := by
  have a : op (mix u (lo b w)) id I f = 0 := by
    funext z
    simp only [mixApply,visibleZero (loMem b w) hf hb, Pi.zero_apply,U,sum_const_zero,
      zero_div]
  rw [mixParts u w f b,a,add_zero]

end Ten.Reload
end

/-!
## Reusing the shorter estimate on the exceptional set

Only the low-degree part pays for the size of this set. The higher
part is charged at exactly the current operator bound.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

def NormAt (v : Perm X → ℝ) (I : Type*) [Fintype I] (q : ℝ) :=
  ∀ f : Row I X, mag (op v id I f) ≤ q * mag f

variable [Nonempty X] [Nonempty G] (u : G → Perm X) {w : Perm X → ℝ}
    (b : ℕ) {q δ : ℝ} (nnw : ∀ h, 0 ≤ w h) (total : ∑ h, w h = 1)
    (T : Finset (I ↪ X)) (hs : density X b ^ 2 * share T ≤ δ^2)
    (hd : 0 ≤ δ) (prior : NormAt (mix u (high b w)) I q)

include nnw total hs hd prior

theorem sparseRows {f : Row I X} (h : ∀ x ∉ T, f x = 0) :
    mag (op (mix u w) id I f) ≤ (q+δ) * mag f := by
  have low := (decrease u (lo b w) f).trans
    ((signedSparse (loBound b nnw total) T h).trans
      (mul_le_mul_of_nonneg_right hs (nn _)))
  rw [mixParts u w f b,add_mul]
  exact (magTriangle _ _).trans (add_le_add (prior f) (magMul hd low))

theorem sparseFull {F : Row (I ⊕ J) X} (h : ∀ x ∉ T, slice F x = 0) :
    mag (op (mix u w) id (I ⊕ J) F) ≤ (q+δ) * mag F := by
  have supp (x : I ↪ X) (hx : x ∉ T) : magnitudes F x = 0 := by
    simp [magnitudes,h x hx,mag,E]
  have a := sparseRows u b nnw total T hs hd prior supp
  rw [rowMag] at a
  exact (forgetSuffix F (mixNN _ _ nnw)).trans a

end Ten.Reload
end

#print axioms Ten.Reload.magCS
#print axioms Ten.Reload.magTriangle
#print axioms Ten.Reload.magMul
#print axioms Ten.Reload.ofMag
#print axioms Ten.Reload.rowMag
#print axioms Ten.Reload.magnitudesPair
#print axioms Ten.Reload.forgetSuffix
#print axioms Ten.Reload.uniformRow
#print axioms Ten.Reload.signedRow
#print axioms Ten.Reload.sparseMean
#print axioms Ten.Reload.signedSparse
#print axioms Ten.Reload.mixApply
#print axioms Ten.Reload.decrease
#print axioms Ten.Reload.mixParts
#print axioms Ten.Reload.topPart
#print axioms Ten.Reload.sparseRows
#print axioms Ten.Reload.sparseFull
