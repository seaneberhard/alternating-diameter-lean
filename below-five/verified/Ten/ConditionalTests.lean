import Ten.FibreProjection
import Ten.FieldConjugation
import Ten.RowMoves
import Ten.PowerGrowth

/-!
# The resampling matrix is positive

Giving an output suffix its own coordinate allows the prefix to
vary, while squared energies can be computed in one common space.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable {x : I ↪ X} (f : Row J (Rest x)) (u : G → Perm X) (h : Perm X)

def parcel (a : Perm X) (h : Perm X) : (J → X) → ℝ :=
  put (fun y => a ∘ (h ∘ plain (x:=x) y)) f

theorem parcelPair (a b : Perm X) :
    ∑ y, parcel f a h y * parcel f b h y = corr f a b h := putBoth _ _ _

theorem parcelE (a : Perm X) : E (parcel f a h) = E f := by
  have q := parcelPair f h a a
  rw [corrSelf] at q
  simpa only [E,sq] using q

theorem conditionalEnergy (L : V → X) :
    (∑ y, U fun i => (cond (reading u L) (fun j => parcel f (u j) h y) i)^2) =
      evaluate f h (field u L) := by
  rw [scoreField]
  have q := energyReading (reading u L) (fun j => parcel f (u j) h)
  simpa only [parcelPair] using q

theorem positiveField (L : V → X) : 0 ≤ evaluate f h (field u L) := by
  rw [← conditionalEnergy]
  exact sum_nonneg fun _ _ => U_nn fun _ => sq_nonneg _

theorem positiveErased (V : Type*) [Fintype V] :
    0 ≤ evaluate f h (erased u V (place x h)) := by
  rw [evalErased]
  exact U_nn (fun _ => positiveField _ _ _ _)

theorem gramTest (L : V → X) (D : G → (J → X) → ℝ)
    (fixed : ∀ y, observed (reading u L) (fun i => D i y)) :
    2 * U (fun i => pair (parcel f (u i) h) (D i)) ≤
      evaluate f h (field u L) + U (fun i => E (D i)) := by
  simp only [pair,E,← conditionalEnergy, U_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have t := condTest (reading u L) (fun j => parcel f (u j) h y) (fixed y)
  rw [← condCost] at t
  exact t

end Ten.Reload
end

/-!
## Testing an output row

Embed a suffix row by zero in the space of all words. The same
embedding works for every group element yielding the same output
prefix.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable (F K : Row (I ⊕ J) X) (x : I ↪ X) (a h : Perm X)

def pad (K : Row (I ⊕ J) X) (x : I ↪ X) :=
  put (plain (x:=x)) (slice K x)

omit [Fintype I] [Fintype J] [Fintype X] in
theorem plainInj (x : I ↪ X) :
    Function.Injective (plain (J:=J) (x:=x)) :=
  fun _ _ e => Function.Embedding.ext fun i => Subtype.ext (congrFun e i)

theorem padE : E (pad K x) = E (slice K x) := putE (plainInj x) _

theorem padMoved (y : J ↪ Rest x) :
    pad K (act (a*h) x) (a ∘ (h ∘ plain y)) = K (act (a*h) (join x y)) := by
  rw [movedJoin _ (x:=x) (y:=act (a*h) x) rfl]
  exact putAt (plainInj _) _ (moveRow (a*h) rfl y)

theorem parcelTest :
    pair (parcel (slice F x) a h) (pad K (act (a*h) x)) =
      ∑ y, F (join x y) * K (act (a*h) (join x y)) := by
  rw [pair,parcel,putSum]
  exact sum_congr rfl fun y _ => congrArg (F (join x y)*·) (padMoved K x a h y)

theorem sumPairing :
    ∑ x : I ↪ X, pair (parcel (slice F x) a h) (pad K (act (a*h) x)) =
    pair F (fun z => K (act (a*h) z)) := by
  simp only [parcelTest]
  exact (separateSum (fun z => F z * K (act (a*h) z))).symm

theorem sumPadded : ∑ x : I ↪ X, E (pad K (act (a*h) x)) = E K := by
  simp only [padE]
  exact (Equiv.sum_comp (act (a*h)) (fun x => E (slice K x))).trans (separateE K).symm

variable (u : G → Perm X) (d : V → X)

omit [Fintype G] in
theorem padObserved (y : J → X) :
    observed (reading u (Sum.elim (place x h) d))
      (fun i => pad K (act (u i*h) x) y) := by
  intro i j e
  have a : act (u j*h) x = act (u i*h) x :=
    Function.Embedding.ext fun k => congrFun e (.inl k)
  exact congrArg (fun s => pad K s y) a

theorem padCost :
    2 * U (fun i => pair (parcel (slice F x) (u i) h) (pad K (act (u i*h) x))) ≤
      evaluate (slice F x) h (field u (Sum.elim (place x h) d)) +
        U (fun i => E (pad K (act (u i*h) x))) :=
  gramTest _ _ _ _ _ (padObserved _ _ _ _ _)

end Ten.Reload
end

/-!
## The conditional estimate summed over all prefixes

The testing row can be any row on the full tuple. Averaging over
a list of additional labels is harmless even with repetitions.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty G] (F K : Row (I ⊕ J) X) (u : G → Perm X) (h : Perm X)

def fullCost (d : V → X) :=
  ∑ x, evaluate (slice F x) h (field u (Sum.elim (place x h) d))

def testedCost (V : Type*) [Fintype V] :=
  ∑ x, evaluate (slice F x) h (erased u V (place x h))

theorem totalPad (d : V → X) :
    2 * U (fun i => pair F (fun z => K (act (u i*h) z))) ≤ fullCost F u h d + E K := by
  have a := sum_le_sum (s:=univ) (fun x _ => padCost F K x h u d)
  rw [← mul_sum,← U_sum,sum_add_distrib,← U_sum] at a
  simpa only [sumPairing,sumPadded,U_const,fullCost] using a

theorem erasePad [Nonempty X] (V : Type*) [Fintype V] :
    2 * U (fun i => pair F (fun z => K (act (u i*h) z))) ≤ testedCost F u h V + E K := by
  have a := U_mono (fun d : V → X => totalPad F K u h d)
  rw [U_const,U_add,U_const] at a
  unfold fullCost at a
  simpa only [testedCost,evalErased,U_sum] using a

end Ten.Reload
end

/-!
## A uniform element times a relabelling

The mass is expressed directly, so a bounded support is required
only of the first factor.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable (u : G → Perm X) (w : Perm X → ℝ)

def mix (g : Perm X) := U (fun i => w ((u i)⁻¹ * g))

theorem mixMean (z : Perm X → ℝ) :
    ∑ g, mix u w g * z g = ∑ h, w h * U (fun i => z (u i*h)) := by
  simp only [mix,← U_mulR,← U_mul,← U_sum]
  congr 1
  funext i
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (u i)) _ _ fun h => ?_
  change _ = w ((u i)⁻¹ * (u i * h)) * _
  rw [inv_mul_cancel_left]
  rfl

theorem mixTotal [Nonempty G] (total : ∑ h, w h = 1) : ∑ g, mix u w g = 1 := by
  simpa only [U_const,mul_one,total] using mixMean u w (fun _ => 1)

omit [Fintype X] in
theorem mixNN (nn : ∀ g, 0 ≤ w g) (g : Perm X) :
    0 ≤ mix u w g := U_nn (fun _ => nn _)

variable (F K : Row I X)

theorem onRows (F K : Row I X) :
    pair (op w id I F) K =
      ∑ g, w g * pair F (fun z => K (act g z)) := by
  change ∑ y, (∑ g, w g * F (act g.symm y)) * K y = _
  simp only [pair,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  symm
  refine Fintype.sum_equiv (act g) _ _ fun z => ?_
  change _ = w g * F ((act g).symm (act g z)) * K (act g z)
  rw [Equiv.symm_apply_apply,mul_assoc]

theorem mixedRows (F K : Row I X) :
    pair (op (mix u w) id I F) K =
      ∑ h, w h * U (fun i => pair F (fun z => K (act (u i*h) z))) := by
  rw [onRows,mixMean]

end Ten.Reload
end

/-!
## Energy control for a mixed law

Summing the refined conditional estimates bounds the energy on the
output by the sum of conditional quadratic forms on the input.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty X] [Nonempty G] (F : Row (I ⊕ J) X)
    (u : G → Perm X) {w : Perm X → ℝ}

theorem mixedTest (nnw : ∀ h, 0 ≤ w h) (total : ∑ h, w h = 1)
    (V : Type*) [Fintype V] :
    E (op (mix u w) id (I ⊕ J) F) ≤
      ∑ x, ∑ h, w h * evaluate (slice F x) h (erased u V (place x h)) := by
  let K := op (mix u w) id (I ⊕ J) F
  have a := sum_le_sum (s:=univ) (fun h _ =>
    mul_le_mul_of_nonneg_left (erasePad F K u h V) (nnw h))
  simp only [mul_add, mul_left_comm (w _) 2, sum_add_distrib, ← sum_mul, total,
    one_mul, ← mul_sum, ← mixedRows] at a
  change 2 * pair K K ≤ _ at a
  rw [Ten.SquaresOfRows.self] at a
  rw [sum_comm]
  simp only [← mul_sum]
  exact le_of_add_le_add_right (show E K + E K ≤ _ from (two_mul _).symm.le.trans a)

end Ten.Reload
end

#print axioms Ten.Reload.conditionalEnergy
#print axioms Ten.Reload.positiveErased
#print axioms Ten.Reload.gramTest
#print axioms Ten.Reload.padCost
#print axioms Ten.Reload.totalPad
#print axioms Ten.Reload.erasePad
#print axioms Ten.Reload.mixTotal
#print axioms Ten.Reload.mixedRows
#print axioms Ten.Reload.mixedTest
