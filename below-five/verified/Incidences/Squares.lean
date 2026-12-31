import ClassWalk.Tests

/-!
# Counting pairs of indices in a common cell
-/
open Finset Real Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open Copies
open scoped Classical
noncomputable section
namespace Incidences
variable {n m q r : ℕ} {H K J M : Subgroup (A n)} {X Z : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v p g : A n} {d : Gauge (A n)} {B R L D : ℝ}
    {x y z : Fin n} {f : Fin r → A n}
local notation "O" => Ten.LocalBreak.orbit


def hit (P : Prop) : ℝ := if P then 1 else 0

lemma hit_ge (P : Prop) : 0 ≤ hit P := by unfold hit; split <;> norm_num
lemma hit_le (P : Prop) : hit P ≤ 1 := by unfold hit; split <;> norm_num
lemma hit_yes {P : Prop} (h : P) : hit P = 1 := ite_eq_left h
lemma hit_no {P : Prop} (h : ¬ P) : hit P = 0 := ite_eq_right h

variable {ι κ : Type*} {s : Finset ι} {v₀ : ι → κ}

theorem squares [DecidableEq κ] (s : Finset ι) (v : ι → κ) :
    (s.card:ℝ)^2 ≤ (s.image v).card * ∑ i ∈ s, ∑ j ∈ s, hit (v i = v j) := by
  let e (i : ι) (k : κ) : ℝ := if v i=k then 1 else 0
  let c (k : κ) := ∑ i ∈ s, e i k
  have mass : ∑ k ∈ s.image v, c k = (s.card:ℝ) := by
    unfold c
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ s, (1:ℝ) := by
        apply sum_congr rfl
        intro i hi
        simp [e, mem_image_of_mem v hi]
      _ = _ := by simp
  have expand : ∑ k ∈ s.image v, c k ^ 2 = ∑ i ∈ s, ∑ j ∈ s, hit (v i = v j) := by
    simp only [c,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [e,mem_image_of_mem v hi,hit,eq_comm]
  have h := sq_sum_le_card_mul_sum_sq (s:=s.image v) (f:=c)
  rwa [mass, expand] at h

theorem cells (s : Finset ι) (v : ι → Fin n)
    (sub : ∀ i ∈ s, O H (v i) ⊆ X)
    (big : ∀ i ∈ s, B ≤ ((O H (v i)).card:ℝ))
    (pos : 0 < B) (c : (X.card:ℝ) ≤ D*B) :
    (s.card:ℝ)^2 ≤ D * ∑ i ∈ s, ∑ j ∈ s, hit (O H (v i) = O H (v j)) := by
  let F (i : ι) := O H (v i)
  let S := s.image F
  have sep : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id := by
    rintro A hA B hB ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (((parts H).2 _ _ hx).symm.trans ((parts H).2 _ _ hy))
  have u : S.biUnion id ⊆ X := by
    apply biUnion_subset.mpr
    intro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    exact sub _ hi
  have w : (S.card:ℝ)*B ≤ (X.card:ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr (card_le_card u))
    rw [card_biUnion sep, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro A hA
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
    exact big _ hi
  exact (squares s F).trans (mul_le_mul_of_nonneg_right
    (le_of_mul_le_mul_right (w.trans c) pos) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => hit_ge _))

end Incidences
end
