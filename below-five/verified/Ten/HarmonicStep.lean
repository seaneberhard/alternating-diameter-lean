import Ten.PrefixLengths
import Ten.TupleSlices

/-!
# Splitting by the prefix preserves harmonicity on each suffix
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable (F : Row (I ⊕ J) X) (T : Finset (I ↪ X))

def keep (z : I ⊕ J ↪ X) := if (cut z).1 ∈ T then F z else 0

omit [Fintype J] [Fintype X] in
theorem sliceKeep (x : I ↪ X) : slice (keep F T) x =
    if x ∈ T then slice F x else 0 := by
  funext y
  by_cases h : x ∈ T <;> simp [slice,keep,join,h]

theorem smaller : mag (keep F T) ≤ mag F := by
  apply magLe (magNN _)
  rw [magSq]
  refine sum_le_sum (f:=fun z => (keep F T z)^2) (g:=fun z => (F z)^2) fun z _ => ?_
  unfold keep
  split
  · exact le_rfl
  · simpa using sq_nonneg (F z)

omit [Fintype J] in
theorem keepSplit : F = keep F Tᶜ + keep F T := by
  funext z
  by_cases h : (cut z).1 ∈ T <;> simp [keep,h]

theorem slicedPure {F : Row (I ⊕ J) X} (h : Pure F) (x : I ↪ X) :
    Pure (slice (keep F T) x) := by
  rw [sliceKeep]
  split
  · exact pureSlice h _
  · exact (space J (Rest x)).zero_mem

end Ten.Reload
end

/-!
## One step for a harmonic input

The energy estimates for ordinary and exceptional prefixes enter
additively after taking square roots. There is no constant factor
in front of the previous operator norm.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty X] [Nonempty G] {u : G → Perm X} {w : Perm X → ℝ}

theorem propagatePure (V : Type*) [Fintype V] (b : ℕ)
    (nnw : ∀ h, 0 ≤ w h) (total : ∑ h, w h = 1)
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X)
    {q δ τ : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ δ) (ht : 0 ≤ τ)
    (large : b < Fintype.card I + Fintype.card J)
    (hs : density X b ^ 2 * share (failures u (high b w) I V J τ) ≤ δ^2)
    (bound : tariff X G I V J b τ ≤ δ^2)
    (prior : NormAt (mix u (high b w)) I q)
    {F : Row (I ⊕ J) X} (hf : Pure F) :
    mag (op (mix u (high b w)) id (I ⊕ J) F) ≤ (q+2*δ)*mag F := by
  let T := failures u (high b w) I V J τ
  have hg (x : I ↪ X) (h : ¬Good u V (high b w) τ x J) : slice (keep F Tᶜ) x = 0 := by
    have a : x ∈ T := mem_filter.mpr ⟨mem_univ x,h⟩
    rw [sliceKeep,ite_eq_right (notMem_compl.mpr a)]
  have hb (x : I ↪ X) (h : x ∉ T) : slice (keep F T) x = 0 := by
    rw [sliceKeep,ite_eq_right h]
  have g := (magMul hd ((tariffRows V b nnw total size moves (slicedPure Tᶜ hf) ht hg).trans
    (mul_le_mul_of_nonneg_right bound (nn _)))).trans
    (mul_le_mul_of_nonneg_left (smaller F Tᶜ) hd)
  have e := (sparseFull u b nnw total T hs hd prior hb).trans
    (mul_le_mul_of_nonneg_left (smaller F T) (add_nonneg hq hd))
  rw [topPart u w F b hf (by rwa [Fintype.card_sum])]
  nth_rw 1 [keepSplit F T]
  rw [map_add]
  exact (magTriangle _ _).trans ((add_le_add g e).trans_eq (by ring))

end Ten.Reload
end

#print axioms Ten.Reload.sliceKeep
#print axioms Ten.Reload.smaller
#print axioms Ten.Reload.keepSplit
#print axioms Ten.Reload.slicedPure
#print axioms Ten.Reload.propagatePure
