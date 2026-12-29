import Ten.TupleKernel
import Ten.Cutoff
import Mathlib.Logic.Equiv.Fintype

/-!
# Trace monotonicity, by a comparison on each fibre

If a matrix is positive semidefinite, the sum of its entries on a
square block of size n is at most n times the sum on the diagonal
of the block. Apply this to the completions of a shorter tuple.
-/
open Equiv Finset
open scoped Classical MatrixOrder
noncomputable section
namespace Ten.Twist

variable {U V : Type*} [Fintype U] [Fintype V]

theorem diagonal (K : Matrix U U ℝ) (pos : K.PosSemidef) (x y : U) :
    2*K x y ≤ K x x + K y y := by
  obtain ⟨Y,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.nonneg
  have eq (a b : U) : K a b = ∑ z, Y z a * Y z b := by
    rw [h]
    simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose]
  simp only [eq,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => by nlinarith [sq_nonneg (Y z x - Y z y)]

theorem block (K : Matrix U U ℝ) (pos : K.PosSemidef)
    (S : Finset U) (ne : S.Nonempty) (c : ℝ) (hc : ∀ y ∈ S, ∑ x ∈ S, K x y = c) :
    c ≤ ∑ y ∈ S, K y y := by
  have h : ∑ y ∈ S, ∑ x ∈ S, 2*K x y ≤ ∑ y ∈ S, ∑ x ∈ S, (K x x + K y y) :=
    sum_le_sum fun y _ => sum_le_sum fun x _ => diagonal _ pos _ _
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul] at h
  have he : (S.card : ℝ) * c ≤ S.card * ∑ y ∈ S, K y y := by linarith
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr (Finset.card_pos.mpr ne))

theorem contract [DecidableEq V] (K : Matrix U U ℝ) (pos : K.PosSemidef)
    (r : U → V) (onto : Function.Surjective r) (F : V → ℝ)
    (h : ∀ y, ∑ x with r x = r y, K x y = F (r y)) :
    ∑ v, F v ≤ ∑ x, K x x := by
  rw [← sum_fiberwise univ r (fun x => K x x)]
  apply sum_le_sum
  intro v _
  obtain ⟨y,rfl⟩ := onto v
  refine block K pos (univ.filter fun x => r x = r y) ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ _ ?_
  intro z hz
  rw [← (mem_filter.mp hz).2]
  exact h z

variable {I Ω X : Type*} [Fintype I] [Fintype Ω] [Fintype X] (w : I → ℝ) (g : I → Perm X)

omit [Fintype Ω] [Fintype X] in
def fixedMaps (p : Perm X) :
    {x // Good (1 : Perm Ω) p x} ≃ (Ω ↪ Function.fixedPoints p) where
  toFun x := ⟨fun a => ⟨x.val a,(x.property a).symm⟩,fun _ _ h =>
    x.val.injective (congrArg Subtype.val h)⟩
  invFun x := ⟨⟨fun a => (x a).val,fun _ _ h => x.injective (Subtype.ext h)⟩,
    fun a => (x a).property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem diagonal_sum [DecidableEq Ω] :
    ∑ x, matrix Ω w g x x = mom w (fun i => fixed (g i)) (Fintype.card Ω) := by
  change value Ω w g 1 = _
  rw [twisted_count]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_congr (fixedMaps (Ω:=Ω) _),Fintype.card_embedding_eq]
  rfl

omit [Fintype X] [Fintype Ω] in
theorem complete (r : V ↪ Ω) (hn : Nonempty (Ω ↪ X)) :
    Function.Surjective (fun y : Ω ↪ X => r.trans y) := by
  intro x
  obtain ⟨b⟩ := hn
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair (r.trans b) x (r.trans b).injective x.injective
  exact ⟨b.trans p.toEmbedding,Function.Embedding.ext hp⟩

theorem restrict_kernel [DecidableEq Ω] (r : V ↪ Ω) (y : Ω ↪ X) :
    ∑ x : Ω ↪ X with r.trans x = r.trans y, matrix Ω w g x y =
      matrix V w g (r.trans y) (r.trans y) := by
  unfold matrix
  simp only [Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let z := y.trans (g i).toEmbedding
  have h (x : Ω ↪ X) : (∀ a, x a = g i (y a)) ↔ x = z :=
    ⟨fun he => Function.Embedding.ext he,fun he => by rw [he]; exact fun _ => rfl⟩
  have hv : (∀ a, r.trans y a = g i (r.trans y a)) ↔ r.trans z = r.trans y :=
    ⟨fun he => Function.Embedding.ext (fun a => (he a).symm),
      fun he a => congrArg (fun p : V ↪ X => p a) he.symm⟩
  simp only [h,hv]
  simp

theorem monotone [DecidableEq Ω] (pos : (matrix Ω w g).PosSemidef)
    (large : Fintype.card Ω ≤ Fintype.card X) (s : ℕ) (hs : s ≤ Fintype.card Ω) :
    mom w (fun i => fixed (g i)) s ≤ mom w (fun i => fixed (g i)) (Fintype.card Ω) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin s) (β:=Ω) (by simpa using hs)
  have h := contract _ pos (fun y => r.trans y)
    (complete r (Function.Embedding.nonempty_of_card_le large))
    (fun x => matrix (Fin s) w g x x) (restrict_kernel w g r)
  rwa [diagonal_sum, Fintype.card_fin,diagonal_sum] at h

end Ten.Twist

#print axioms Ten.Twist.monotone
