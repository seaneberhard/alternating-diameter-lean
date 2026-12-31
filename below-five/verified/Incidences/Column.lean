import Incidences.Local

/-!
# Counting along a column of the array of images of letters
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


open ClassWalk (pair)
def marks (f : Fin r → A n) (Z : Finset (Fin n)) (t : Fin n) :=
  univ.filter fun i => (f i).val t ∈ Z

def row (U : Finset (A n)) (g : A n) (x : Fin n) :=
  ∑ u ∈ U, ∑ v ∈ U, meet (v⁻¹*u) g x

lemma row_pos (U : Finset (A n)) (g : A n) (x : Fin n) : 0 ≤ row U g x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_ge _

def mass (U : Finset (A n)) (f : Fin r → A n) (t : Fin n) :=
  ∑ j, ∑ i, row U (pair f i j) ((f j).val t)

def Large (K M : Subgroup (A n)) (Z : Finset (Fin n)) (B : ℝ) :=
  ∀ z ∈ Z, B ≤ ((O K z).card:ℝ) ∧ B ≤ ((O M z).card:ℝ)

lemma arrives {i j : Fin r}
    (e : O M ((f j).val x) = O M ((f i).val x)) :
    (pair f i j).val ((f j).val x) ∈ O M ((f j).val x) := by
  rw [e,show (pair f i j).val ((f j).val x) = (f i).val x from
    congrArg (f i).val ((f j).val.symm_apply_apply x)]
  exact (parts M).1 _

lemma Sources.column (s : Sources H K U V B D) (good : Large K (spanV V) Z B)
    (sub : ∀ i, f i ∈ H) (t : Fin n) :
    ((marks f Z t).card:ℝ)^2 * (U.card:ℝ)^2 ≤ D^2 * mass U f t := by
  let S := marks f Z t
  let F (i : Fin r) := (f i).val t
  let E (j i : Fin r) := hit (O (spanV V) (F j)=O (spanV V) (F i))
  let R (j i : Fin r) := row U (pair f i j) (F j)
  have big (i : Fin r) (hi : i ∈ S) := good _ (mem_filter.mp hi).2
  have inside : ∀ i ∈ S, O (spanV V) (F i) ⊆ O H t := by
    intro i _ z hz
    obtain ⟨b,hb,rfl⟩ := (mem_orbit _ _ _).mp hz
    exact (mem_orbit _ _ _).mpr ⟨b*f i,H.mul_mem (s.nested hb) (sub i),rfl⟩
  have l := cells S F inside (fun i hi => (big i hi).2) s.pos (s.small t)
  have bound (j : Fin r) (hj : j ∈ S) (i : Fin r) :
      E j i * (U.card:ℝ)^2 ≤ D * R j i := by
    unfold E
    by_cases e : O (spanV V) (F j)=O (spanV V) (F i)
    · rw [hit_yes e,one_mul]
      exact s.fibre (H.mul_mem (sub i) (H.inv_mem (sub j))) (big j hj).1 (arrives e)
    rw [hit_no e,zero_mul]
    exact mul_nonneg s.dist (row_pos _ _ _)
  calc
    _ ≤ (D * ∑ j ∈ S, ∑ i ∈ S, E j i) * (U.card:ℝ)^2 :=
      mul_le_mul_of_nonneg_right l (sq_nonneg _)
    _ = D * ∑ j ∈ S, ∑ i ∈ S, E j i * (U.card:ℝ)^2 := by simp only [mul_assoc,sum_mul]
    _ ≤ D * ∑ j ∈ S, ∑ i ∈ S, D * R j i :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => sum_le_sum fun i _ =>
        bound j hj i) s.dist
    _ = D^2 * ∑ j ∈ S, ∑ i ∈ S, R j i := by simp only [sq,←mul_sum,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (f:=fun j => ∑ i, R j i) (fun _ _ _ => sum_nonneg fun _ _ => row_pos _ _ _))
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun _ _ _ => row_pos _ _ _)

end Incidences
end
