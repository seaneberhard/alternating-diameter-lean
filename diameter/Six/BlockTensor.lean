import Six.BlockFrame

/-! The joint multiplicities on the m+1 disjoint blocks of places.
See paper.tex 473–477, 1680–1687 and 2771–2778. -/
noncomputable section
namespace Six.BlockTensor

open Equiv Equiv.Perm Finset UnitaryRep Matrix GroupDiameter Diameter250.Parts
open scoped ComplexOrder
open BlockIndicator WalkLate

variable {m : ℕ}

theorem assemble {B J : Type} [Fintype B] [Fintype J] {T Z : ℝ}
    (s : B → ℝ) (w : B → (Fin (m+1) → J) → ℕ) (D : J → ℕ)
    (hs : ∀ b, 0 ≤ s b) (hd : ∀ j, 0 < D j)
    (ht : T = ∑ b, s b ^ (m+1) * ((∑ a, w b a * ∏ i, D (a i) : ℕ) : ℝ))
    (hz : ∀ i, Z = ∑ b, s b ^ m * ((∑ a, w b a * others D a i : ℕ) : ℝ)) :
    Nonempty (SquareData m T Z) := by
  let I := Σ b, Σ a, Fin (w b a)
  let e := (Fintype.equivFin I).symm
  let dim (u : I) (i : Fin (m+1)) := D (u.2.1 i)
  let wt (u : I) := s u.1
  refine ⟨⟨Fintype.card I, wt ∘ e, dim ∘ e, fun u => hs _, fun u i => hd _, ?_, ?_⟩⟩
  · rw [ht]
    refine Eq.trans ?_ (Equiv.sum_comp e (fun u => wt u ^ (m+1) * ∏ i, (dim u i : ℝ))).symm
    simp only [I, Fintype.sum_sigma, wt, dim, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    ring
  · intro i
    rw [hz i]
    apply le_of_eq
    refine Eq.trans (Equiv.sum_comp e (fun u =>
      wt u ^ m * ((∏ j, (dim u j : ℝ)) / dim u i))) ?_
    have ratio (a : Fin (m+1) → J) :
        (∏ j, (D (a j) : ℝ)) / (D (a i) : ℝ) = (others D a i : ℝ) := by
      rw [← prod_erase_mul _ _ (mem_univ i), mul_div_cancel_right₀ _
        (Nat.cast_ne_zero.mpr (hd _).ne'), others, Nat.cast_prod]
    simp only [I, Fintype.sum_sigma, wt, dim, ratio, Nat.cast_sum, Nat.cast_mul,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    ring

variable {h ℓ : ℕ} {X : Type} [Fintype X] [DecidableEq X]

theorem dimensions (V : UnitaryRep (Perm (Fin ℓ)) X)
    (e : Fin h ↪ Fin ℓ) (enough : (m+1) * h ≤ ℓ) :
    ∃ w : (Fin (m+1) → ↥(YoungDiagram.ofCard h)) → ℕ,
      (Fintype.card X = ∑ a, w a * ∏ i, Fintype.card (StandardTableau.OfShape h (a i).val)) ∧
      ∀ i, count (family h) (V.comp (viaEmbeddingHom e)) =
        ∑ a, w a * others (fun k => Fintype.card (StandardTableau.OfShape h k.val)) a i := by
  obtain ⟨f⟩ : Nonempty ((Fin (m+1) × Fin h) ↪ Fin ℓ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using enough)
  let H := (viaEmbeddingHom f).comp (allBlocks (Fin (m+1)) (Fin h))
  obtain ⟨w,dim,c⟩ := weights (family h) (isCompleteFamily_specht h) (V.comp H)
  refine ⟨w,dim,fun i => Eq.trans ?_ (c i)⟩
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair e (piece f i) e.injective (piece f i).injective
  have same : (V.comp (viaEmbeddingHom e)).character =
      ((V.comp H).comp (axis _ i)).character := by
    funext π
    simp only [character_comp,H,MonoidHom.comp_apply,one_block]
    exact (V.character_conj _ τ).symm.trans (by rw [←viaEmbeddingHom_conj hτ,mul_inv_cancel_right])
  exact sum_congr rfl (fun _ _ => multiplicity_congr_right _ same)

set_option maxHeartbeats 160000 in
/-- Spectral projections are representations of the place permutations.
The square indicator counts the constituents on each single factor. -/
theorem matrix (R : UnitaryRep (Perm (Fin ℓ)) X)
    {Y : Matrix X X ℂ} (hp : Y.PosSemidef)
    (comm : ∀ π, Y * R π = R π * Y)
    (e : Fin h ↪ Fin ℓ) (enough : (m+1)*h ≤ ℓ) :
    Nonempty (SquareData m (Y^(m+1)).trace.re
      ((unif (Perm (Fin h))).ex fun g => (Y^m * R (viaEmbeddingHom e (g^2))).trace.re)) := by
  obtain ⟨L, rank, V, nn, trace, total⟩ := decompose R hp comm e m
  choose w dim cnt using fun b => dimensions (V b) e enough
  let D := fun k : ↥(YoungDiagram.ofCard h) =>
    Fintype.card (StandardTableau.OfShape h k.val)
  have hd (k) : 0 < D k := ((isCompleteFamily_specht h).isIrreducible k).card_pos
  refine assemble (m := m) (fun b : ↥L => b.val) (fun b => w b.val) D
    (fun b => nn _ b.property) hd ?_ ?_
  · rw [trace, ← sum_coe_sort]
    refine sum_congr rfl fun b _ => congrArg (fun v : ℕ => b.val ^ (m+1) * (v : ℝ)) ?_
    simpa only [Fintype.card_fin] using dim b.val
  · intro i
    rw [total, ← sum_coe_sort]
    refine sum_congr rfl fun b _ => congrArg (fun v : ℕ => b.val ^ m * (v : ℝ)) ?_
    exact cnt b.val i

/-- Applied to any positive law on permutations. -/
theorem square {n : ℕ} {μ : Law (Perm (Fin n))} (pd : PositiveDefinite μ)
    (e : Fin h ↪ Fin ℓ) (enough : (m+1)*h ≤ ℓ) :
    Nonempty (SquareData m (fixedTuples ℓ (μ^(m+1)))
      ((unif (Perm (Fin h))).ex fun g => twistedTrace (μ^m) (viaEmbeddingHom e (g^2)))) := by
  simp only [fixedTuples_eq_tr, tr, twistedTrace_eq_trace, map_pow (transform (tuples n ℓ))]
  exact matrix (reorder n ℓ) (pd (tuples n ℓ)) transform_mul_reorder e enough

end Six.BlockTensor
