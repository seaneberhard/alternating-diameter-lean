import PrimeCounts.Factors

/-!
# Averaging over pairs of letters

For each fixed first letter few second letters miss a prime.
For each fixed second letter few first letters have a compatible
period. There are too few pairs in total.
-/
open Real Finset Filter Ten.Reload Ten.Passage.Chain Babai.Alt
open scoped Classical
noncomputable section
namespace PrimeCounts
variable {n k q a b t : ℕ} {r : ℝ}

variable {X : Finset (Fin n)} {u M : Fin n → ℕ} {s t' : ℝ}

theorem matrix (X : Finset (Fin n)) (p : Fin n → Fin n → Prop) [DecidableRel p]
    (row : ∀ x ∈ X, ((X.filter fun y => ¬p x y).card:ℝ) ≤ s)
    (col : ∀ y ∈ X, ((X.filter fun x => p x y).card:ℝ) ≤ t')
    (pos : 0 < X.card) : (X.card:ℝ) ≤ s+t' := by
  have eq : (X.card:ℝ)*X.card =
      (∑ x ∈ X, ((X.filter fun y => ¬p x y).card:ℝ)) +
        (∑ y ∈ X, ((X.filter fun x => p x y).card:ℝ)) := by
    have swap : (∑ y ∈ X, ((X.filter fun x => p x y).card:ℝ)) =
        ∑ x ∈ X, ((X.filter fun y => p x y).card:ℝ) := by
      simp only [←sum_boole]
      rw [sum_comm]
    rw [swap,←sum_add_distrib]
    have e := sum_congr (s₁:=X) (s₂:=X) rfl (fun x _ =>
      (show ((X.filter fun y => ¬p x y).card:ℝ) + (X.filter fun y => p x y).card = X.card by
        rw [add_comm,←Nat.cast_add,card_filter_add_card_filter_not]))
    rw [e,sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos)
  rw [eq,mul_add]
  exact add_le_add (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum row)
    (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum col)

theorem missed (h : ((k.primeFactors.card):ℝ) ≤ s) (pos : 0 ≤ t')
    (small : ∀ p ∈ k.primeFactors, ((X.filter fun y => p ∉ (M y).primeFactors).card:ℝ) ≤ t') :
    ((X.filter fun y => ¬k.primeFactors ⊆ (M y).primeFactors).card:ℝ) ≤ s*t' := by
  let W := fun p => X.filter fun y => p ∉ (M y).primeFactors
  have sub : (X.filter fun y => ¬k.primeFactors ⊆ (M y).primeFactors) ⊆
      k.primeFactors.biUnion W := by
    intro y hy
    obtain ⟨m,bad⟩ := mem_filter.mp hy
    obtain ⟨p,hp,fail⟩ := not_subset.mp bad
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨m,fail⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum small)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h pos

theorem hits {g : A n} {S : Finset ℕ}
    (sparse : Sparse g 0.50695) (sub : ∀ x ∈ X, MulAction.period g x ∈ S) :
    (X.card:ℝ) ≤ (S.card:ℝ)*(n:ℝ)^(0.50695:ℝ) := by
  let W (q : ℕ) := univ.filter (fun x : Fin n => MulAction.period g x = q)
  have cover : X ⊆ S.biUnion W := fun x hx =>
    mem_biUnion.mpr ⟨_,sub _ hx,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact le_trans (sum_le_sum (s:=S) (fun j _ => (sparse j).le)) (by rw [sum_const,nsmul_eq_mul])

#print axioms matrix
#print axioms missed
#print axioms hits
end PrimeCounts
end
