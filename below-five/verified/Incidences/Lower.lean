import Incidences.Column

/-!
# The lower bound for the number of points of commutation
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

theorem hits {ι : Type} (A : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ A, hit (P i) = ((A.filter P).card:ℝ) := by
  have c (i : ι) : hit (P i) = if P i then (1:ℝ) else 0 := by unfold hit;split_ifs <;> rfl
  simp [c]

theorem mark_count (f : Fin r → A n) (Z : Finset (Fin n)) :
    ∑ t, ((marks f Z t).card:ℝ) = r * (Z.card:ℝ) := by
  have a (t : Fin n) : ((marks f Z t).card:ℝ) = ∑ i, hit ((f i).val t ∈ Z) := by
    exact (hits univ (fun i => (f i).val t ∈ Z)).symm
  simp_rw [a]
  rw [sum_comm]
  have b (i : Fin r) : ∑ t, hit ((f i).val t ∈ Z) = (Z.card:ℝ) := by
    rw [Equiv.sum_comp (f i).val (fun x => hit (x ∈ Z))]
    rw [hits]
    simp
  simp_rw [b]
  simp

theorem Sources.lower (s : Sources H K U V B D) (good : Large K (spanV V) Z B)
    (sub : ∀ i, f i ∈ H) (hn : 0 < (n:ℝ)) (size : (n:ℝ) ≤ 2*Z.card) :
    (n:ℝ) * r^2 * (U.card:ℝ)^2 ≤ 4*D^2 * ∑ t, mass U f t := by
  have low : ((n:ℝ)*r)^2 ≤ 4*n*∑ t, ((marks f Z t).card:ℝ)^2 := by
    have c := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun t => ((marks f Z t).card:ℝ))
    rw [card_univ,Fintype.card_fin,mark_count] at c
    calc
      _ ≤ (2*Z.card*(r:ℝ))^2 := by gcongr
      _ = 4*((r:ℝ)*Z.card)^2 := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left c (by norm_num)
  have u := sum_le_sum (s:=univ) (fun t _ => s.column good sub t)
  rw [←sum_mul,←mul_sum] at u
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = ((n:ℝ)*r)^2*(U.card:ℝ)^2 := by ring
    _ ≤ (4*n*∑ t, ((marks f Z t).card:ℝ)^2) * (U.card:ℝ)^2 :=
      mul_le_mul_of_nonneg_right low (sq_nonneg _)
    _ ≤ 4*(n:ℝ)*(D^2*∑ t, mass U f t) := by
      rw [mul_assoc (4*(n:ℝ))]
      exact mul_le_mul_of_nonneg_left u (by positivity)
    _ = _ := by ring

theorem straighten (U : Finset (A n)) (f : Fin r → A n) :
    ∑ t, mass U f t = ∑ u ∈ U, ∑ v ∈ U, ∑ j, ∑ i, ∑ x, meet (v⁻¹*u) (pair f i j) x := by
  unfold mass row
  have trade {ι κ : Type} (A : Finset ι) (B : Finset κ) (h : ι → κ → Fin n → ℝ) :
      ∑ x, ∑ a ∈ A, ∑ b ∈ B, h a b x = ∑ a ∈ A, ∑ b ∈ B, ∑ x, h a b x := by
    rw [sum_comm]
    exact sum_congr rfl (fun a _ => sum_comm)
  rw [trade _ _ (fun j i t => ∑ u ∈ U, ∑ v ∈ U, meet (v⁻¹*u) (pair f i j) ((f j).val t))]
  have eq (j i : Fin r) :
      ∑ t, ∑ u ∈ U, ∑ v ∈ U, meet (v⁻¹*u) (pair f i j) ((f j).val t) =
      ∑ u ∈ U, ∑ v ∈ U, ∑ x, meet (v⁻¹*u) (pair f i j) x := by
    rw [Equiv.sum_comp (f j).val (fun x => ∑ u ∈ U, ∑ v ∈ U, meet (v⁻¹*u) (pair f i j) x)]
    exact trade U U (fun u v x => meet (v⁻¹*u) (pair f i j) x)
  simp_rw [eq]
  have swap {ι κ : Type} (X : Finset ι) (Y : Finset κ) (h : ι → ι → κ → κ → ℝ) :
      ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ Y, ∑ d ∈ Y, h a b c d =
      ∑ c ∈ Y, ∑ d ∈ Y, ∑ a ∈ X, ∑ b ∈ X, h a b c d := by
    let F (s : ι × ι) (t : κ × κ) := h s.1 s.2 t.1 t.2
    have e : ∑ s ∈ X ×ˢ X, ∑ t ∈ Y ×ˢ Y, F s t =
        ∑ t ∈ Y ×ˢ Y, ∑ s ∈ X ×ˢ X, F s t := sum_comm
    simpa only [sum_product,F] using e
  exact swap univ U (fun j i u v => ∑ x, meet (v⁻¹*u) (pair f i j) x)

#print axioms Sources.lower
end Incidences
end
