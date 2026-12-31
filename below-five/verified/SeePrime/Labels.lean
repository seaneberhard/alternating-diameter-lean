import SeePrime.Index
import SeePrime.Generate

/-!
# The orbit of the cell as a system of coset labels
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections RegularCells
open Ten.Law ShortNormal
open scoped Classical
noncomputable section
namespace SeePrime
variable {n k m p i : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {d : Gauge (A n)} {R : ℝ}

theorem labels (s : Context J H K) (x : Fin n) :
    Labels J (keep J (cell H K x)) (fun w => cell H K (w.val x)) (tiles J H K x) := by
  refine ⟨fun _ h => (mem_keep.mp h).1,?_,?_⟩
  · intro u hu
    exact mem_image_of_mem _ ((mem_orbit _ _ _).mpr ⟨u,hu,rfl⟩)
  intro a ha b hb
  constructor
  · intro eq
    apply keep_cell s.first s.second (J.mul_mem (J.inv_mem hb) ha)
    have h : a.val x ∈ cell H K (b.val x) := eq ▸ (partition_cell H K).1 _
    have t := mem_image_of_mem (b⁻¹).val h
    rw [s.first.mapping s.second (J.inv_mem hb),
      show (b⁻¹).val (b.val x) = x from b.val.symm_apply_apply _] at t
    exact t
  intro h
  have f := ((mem_keep.mp h).2 x).mp ((partition_cell H K).1 x)
  have t := mem_image_of_mem b.val f
  rw [s.first.mapping s.second hb,show b.val ((b⁻¹*a).val x) = a.val x
    from b.val.apply_symm_apply _] at t
  exact (partition_cell H K).2 _ _ t

theorem generated (s : Gap (Subgroup.closure U) H K d x p) (hn : 1 ≤ (n:ℝ))
    (cost : ∀ u ∈ U, d.dist u ≤ (n:ℝ)^(0.0005:ℝ))
    (fit : 3*(n:ℝ)^(0.0995:ℝ) ≤ (n:ℝ)^(0.0996:ℝ))
    (L : Subgroup (A n))
    (short : ∀ g ∈ keep (Subgroup.closure U) (cell H K x), d.dist g ≤ (n:ℝ)^(0.0996:ℝ) → g ∈ L) :
    keep (Subgroup.closure U) (cell H K x) ≤ L := by
  have pos := zero_lt_one.trans_le hn
  have c := labels s.setup x
  have high := count s hn
  have bound := mul_le_mul_of_nonneg_right high (rpow_nonneg (Nat.cast_nonneg n) (0.0005:ℝ))
  rw [←rpow_add pos,show (0.099:ℝ)+0.0005=0.0995 by norm_num] at bound
  apply (c.reach (by positivity) cost).generate c.sub (by positivity) (by positivity) cost
  intro g hg e
  have h := rpow_le_rpow_of_exponent_le hn (show (0.0005:ℝ) ≤ 0.0995 by norm_num)
  exact short _ hg (by linarith only [fit,e,bound,h])

#print axioms labels
#print axioms generated
end SeePrime
end
