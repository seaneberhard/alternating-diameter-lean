import InnerClass.Mark

/-!
# Variance for a walk with a loop

One edge with substantial oscillation suffices for our time bound.
The marking can be asymmetric. Its only prescribed letter is 1.
-/
open Subgroup Finset
open scoped Classical
noncomputable section
namespace ClassWalk
variable {G : Type*} [Group G] [Fintype G]
    {T : Finset G} {x y z p : G} {m k j r : ℕ} {μ : G → ℝ}

def rev (a z : G) := a⁻¹*z*a

def step (T : Finset G) (μ : G → ℝ) (z : G) : ℝ :=
  (∑ a ∈ T, μ (rev a z))/(T.card:ℝ)

def energy (μ : G → ℝ) := ∑ z, μ z ^ 2

omit [Fintype G] in
lemma variance (h : 1 ∈ T) (μ : G → ℝ) (z : G) :
    (∑ a ∈ T, (μ (rev a z) - step T μ z)^2) =
     (∑ a ∈ T, μ (rev a z)^2) - T.card * step T μ z ^ 2 := by
  have t : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,h⟩
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul]
  unfold step
  field_simp
  ring

omit [Fintype G] in
theorem one_edge (h : 1 ∈ T) (μ : G → ℝ) (z a : G) (ha : a ∈ T) :
    (μ z - μ (rev a z))^2 ≤
    4*((∑ b ∈ T, μ (rev b z)^2) - T.card * step T μ z ^ 2) := by
  rw [← variance h]
  let d (b : G) := (μ (rev b z)-step T μ z)^2
  have bound : ∀ b ∈ T, d b ≤ ∑ c ∈ T, d c :=
    fun b m => single_le_sum (f:=d) (fun _ _ => sq_nonneg _) m
  have e := bound 1 h
  have f := bound a ha
  rw [show d 1 = (μ z - step T μ z)^2 by simp [d,rev]] at e
  change (μ (rev a z)-step T μ z)^2 ≤ _ at f
  change _ ≤ 4 * ∑ c ∈ T, d c
  nlinarith [sq_nonneg (μ z + μ (rev a z) - 2*step T μ z)]

theorem shuffle (a : G) (μ : G → ℝ) : ∑ z, μ (rev a z) = ∑ z, μ z := by
  simpa [rev] using Equiv.sum_comp (MulAut.conj a⁻¹).toEquiv μ

theorem total (T : Finset G) (μ : G → ℝ) :
    ∑ z, ∑ a ∈ T, μ (rev a z) = T.card * ∑ z, μ z := by
  rw [sum_comm]
  simp_rw [shuffle, sum_const, nsmul_eq_mul]

theorem drop (h : 1 ∈ T) (μ : G → ℝ) (z a : G) (ha : a ∈ T) :
    (μ z - μ (rev a z))^2 ≤
    4*T.card*(energy μ - energy (step T μ)) := by
  apply (single_le_sum (s:=univ) (f:=fun x => (μ x - μ (rev a x))^2)
    (fun _ _ => sq_nonneg _) (mem_univ z)).trans
  apply (sum_le_sum fun x _ => one_edge h μ x a ha).trans
  rw [←mul_sum, sum_sub_distrib, ←mul_sum, total T (fun y => μ y ^ 2)]
  unfold energy
  exact le_of_eq (by ring)

end ClassWalk
end
