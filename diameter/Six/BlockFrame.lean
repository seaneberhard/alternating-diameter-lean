import Six.BlockIndicator
noncomputable section
namespace Six.BlockTensor

open Equiv Equiv.Perm Finset UnitaryRep Matrix GroupDiameter Diameter250.Parts
open scoped ComplexOrder
open BlockIndicator WalkLate
variable {m h ℓ : ℕ} {X : Type} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 200000 in
theorem decompose (R : UnitaryRep (Perm (Fin ℓ)) X)
    {Y : Matrix X X ℂ} (hp : Y.PosSemidef)
    (comm : ∀ π, Y * R π = R π * Y)
    (e : Fin h ↪ Fin ℓ) (m : ℕ) :
    ∃ (L : Finset ℝ) (a : ℝ → ℕ) (V : ∀ b : ℝ, UnitaryRep (Perm (Fin ℓ)) (Fin (a b))),
      (∀ b ∈ L, 0 ≤ b) ∧
      ((Y^(m+1)).trace.re = ∑ b ∈ L, b^(m+1) * a b) ∧
      (((unif (Perm (Fin h))).ex fun g => (Y^m * R (viaEmbeddingHom e (g^2))).trace.re) =
        ∑ b ∈ L, b^m * count (family h) ((V b).comp (viaEmbeddingHom e))) := by
  let L := univ.image hp.1.eigenvalues
  let P (b : ℝ) := cfc (fun x => if x = b then 1 else 0) Y
  have proj (b : ℝ) : IsStarProjection (P b) := hp.1.isProjection_cfc (· = b)
  choose V char using fun b =>
    exists_subrepresentation R (proj b) fun g => hp.1.commute_cfc (comm g) _
  let W (b) := (V b).comp (viaEmbeddingHom e)
  have expansion (q : ℕ) : Y^q = ∑ b ∈ L, b^q • P b :=
    (hp.1.cfc_pow_id q).symm.trans (hp.1.cfc_eq_sum_projections _)
  have nn : ∀ b ∈ L, 0 ≤ b := forall_mem_image.2 fun i _ => hp.eigenvalues_nonneg i
  have trace : (Y^(m+1)).trace.re = ∑ b ∈ L, b^(m+1) * (P b).rank := by
    rw [expansion]; simp [trace_sum,(proj _).trace_eq_rank,-Complex.ofReal_pow]
  have formula (g : Perm (Fin h)) :
      (Y^m * R (viaEmbeddingHom e (g^2))).trace.re =
        ∑ b ∈ L, b^m * ((W b).character (g^2)).re := by
    rw [expansion]
    simp [Finset.sum_mul, trace_sum, W, char, -Complex.ofReal_pow]
  refine ⟨L, fun b => (P b).rank, V, nn, trace, ?_⟩
  simp only [formula, Law.ex_sum, Law.ex_const_mul, indicator]
  rfl

end Six.BlockTensor
