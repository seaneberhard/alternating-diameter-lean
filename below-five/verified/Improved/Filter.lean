import Improved.Disjoint

/-!
# Detecting total multiplicity with a single character

Against the sum of all irreducible characters, the trace of a
representation counts its constituents with multiplicity. The square
norm of the test function is just the number of irreducibles.
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset Matrix UnitaryRep
open scoped ComplexOrder
namespace Diameter250.Parts
variable {h ℓ r : ℕ} {J M : Type} [Fintype J] [Fintype M] [DecidableEq M]
    {d : J → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    {φ : ∀ j, UnitaryRep (Perm (Fin h)) (d j)}

def test (φ : ∀ j, UnitaryRep (Perm (Fin h)) (d j)) (π : Perm (Fin h)) :=
  ∑ j, ((φ j).character π).re

lemma detect (φ : ∀ j, UnitaryRep (Perm (Fin h)) (d j))
    (V : UnitaryRep (Perm (Fin h)) M) :
    ((unif (Perm (Fin h))).ex fun π => (V.character π).re * test φ π) = count φ V := by
  simp only [test,Finset.mul_sum,Law.ex_sum,ex_character_mul,count,Nat.cast_sum]

lemma test_sq (F : IsCompleteFamily φ) :
    ((unif (Perm (Fin h))).ex fun π => (test φ π)^2) = Fintype.card J := by
  simp only [sq]
  have eq (π) : test φ π * test φ π = ∑ j, ((φ j).character π).re * test φ π :=
    Finset.sum_mul _ _ _
  simp only [eq,Law.ex_sum,detect,count_single φ F,Nat.cast_one,sum_const,card_univ,nsmul_eq_mul,
    mul_one]

lemma trace_account {C : ℝ} {K : Type} (U : Finset K) (A B : K → ℝ)
    (a : ∀ b ∈ U, 0 ≤ B b)
    (c : ∀ b ∈ U, A b ≤ r * B b * (1+B b))
    (d : (∑ b ∈ U, B b)^2 ≤ C) :
    ∑ b ∈ U, A b ≤ r * (1+2*C) := by
  have b : ∀ i ∈ U, B i ≤ ∑ j ∈ U, B j := fun _ hi => single_le_sum a hi
  apply (sum_le_sum c).trans
  apply (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) (b i hi)) (mul_nonneg (Nat.cast_nonneg _) (a i hi)))).trans
  rw [←Finset.sum_mul,←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [d,sq_nonneg (1-∑ i ∈ U, B i)])
    (Nat.cast_nonneg _)

lemma frame (F : IsCompleteFamily φ) (R : UnitaryRep (Perm (Fin ℓ)) M)
    {Y : Matrix M M ℂ} (hp : Y.PosSemidef)
    (comm : ∀ π, Y * R π = R π * Y) (e : Fin h ↪ Fin ℓ) (big : 2 ≤ r) (enough : r*h ≤ ℓ) :
    (Y^r).trace.re ≤ r*(1+2*((unif (Perm (Fin h))).ex
      (fun π => (Y^(r-1)*R (viaEmbeddingHom e π)).trace.re ^ 2) * Fintype.card J)) := by
  let L := univ.image hp.1.eigenvalues
  let P (b : ℝ) := cfc (fun x => if x = b then 1 else 0) Y
  have proj (b : ℝ) : IsStarProjection (P b) := hp.1.isProjection_cfc (· = b)
  choose V char using fun b => exists_subrepresentation R (proj b) fun g =>
    hp.1.commute_cfc (comm g) _
  let W (b) := (V b).comp (viaEmbeddingHom e)
  let bnd (b) := b^(r-1) * count φ (W b)
  let f (π) := (Y^(r-1)*R (viaEmbeddingHom e π)).trace.re
  have expansion (k : ℕ) : Y^k = ∑ b ∈ L, b^k • P b :=
    (hp.1.cfc_pow_id k).symm.trans (hp.1.cfc_eq_sum_projections _)
  have nn : ∀ b ∈ L, 0 ≤ b := forall_mem_image.2 fun i _ => hp.eigenvalues_nonneg i
  have trace : (Y^r).trace.re = ∑ b ∈ L, b^r * (P b).rank := by
    rw [expansion]; simp [trace_sum,(proj _).trace_eq_rank,-Complex.ofReal_pow]
  rw [trace]
  apply trace_account (B:=bnd)
  · exact fun b hb => mul_nonneg (pow_nonneg (nn b hb) _) (Nat.cast_nonneg _)
  · intro b hb
    simpa only [Fintype.card_fin,bnd,W] using restriction_price F (V b) e big enough (nn b hb)
  have formula (π) : f π = ∑ b ∈ L, b^(r-1) * ((W b).character π).re := by
    unfold f
    rw [expansion]
    simp [Finset.sum_mul,trace_sum,W,char,-Complex.ofReal_pow]
  have e1 : ((unif (Perm (Fin h))).ex fun π => f π * test φ π) = ∑ b ∈ L, bnd b := by
    simp only [formula,Finset.sum_mul,mul_assoc,Law.ex_sum,Law.ex_const_mul,detect,bnd]
  have cs := (unif (Perm (Fin h))).ex_mul_sq_le f (test φ)
  rwa [e1,test_sq F] at cs

end Diameter250.Parts
