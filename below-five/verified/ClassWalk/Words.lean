import ClassWalk.Decay

/-!
# A single family realizing the walk for every starting point
-/
open Subgroup Finset
open scoped Classical
noncomputable section
namespace ClassWalk
variable {G : Type*} [Group G] [Fintype G]
    {T : Finset G} {x y z p : G} {m k j r : ℕ} {μ : G → ℝ}

open Ten.Law
variable {d : Gauge G} {R : ℝ}

omit [Fintype G] in
theorem realize (h : 1 ∈ T) (cheap : ∀ a ∈ T, d.dist a ≤ R) (j : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∃ f : Fin r → G,
      (∀ i, f i ∈ Subgroup.closure (T : Set G) ∧ d.dist (f i) ≤ j*R) ∧
      ∀ x y, ∑ i, (if f i*x*(f i)⁻¹ = y then (1:ℝ) else 0) =
        r * walk T x j y := by
  induction j with
  | zero =>
    exact ⟨1,by decide,fun _ => 1,
      fun _ => ⟨Subgroup.one_mem _, by simp [d.unit]⟩,fun _ _ => by simp [walk]⟩
  | succ j ih =>
    obtain ⟨r,hr,f,hf,sum⟩ := ih
    let g (s : T × Fin r) := s.1.val * f s.2
    let e := (Fintype.equivFin (T × Fin r)).symm
    have c : Fintype.card (T × Fin r) = T.card*r := by simp
    have t := card h
    have s : 0 < T.card := card_pos.mpr ⟨_,h⟩
    refine ⟨Fintype.card (T × Fin r),by rw [c];positivity,g ∘ e,?_,?_⟩
    · intro i
      refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (e i).1.property)
        (hf (e i).2).1,?_⟩
      change d.dist ((e i).1.val*f (e i).2) ≤ _
      apply (d.triangle _ _).trans
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ R]
      exact add_le_add (cheap _ (e i).1.property) (hf _).2
    intro x y
    have eq (u : T × Fin r) :
        (if g u*x*(g u)⁻¹ = y then (1:ℝ) else 0) =
        if f u.2*x*(f u.2)⁻¹ = rev u.1.val y then 1 else 0 := by
      have z : g u*x*(g u)⁻¹ = y ↔ f u.2*x*(f u.2)⁻¹ = rev u.1.val y := by
        constructor
        · intro k
          rw [←k]
          simp [rev,g,mul_assoc]
        intro k
        rw [show g u*x*(g u)⁻¹=u.1.val*(f u.2*x*(f u.2)⁻¹)*u.1.val⁻¹ by
          simp [g,mul_assoc], k]
        simp [rev,mul_assoc]
      simp only [z]
    change ∑ i, (if g (e i)*x*(g (e i))⁻¹ = y then (1:ℝ) else 0) = _
    rw [Equiv.sum_comp e (fun a => if g a*x*(g a)⁻¹ = y then (1:ℝ) else 0)]
    simp_rw [eq,Fintype.sum_prod_type,sum,←mul_sum]
    rw [Finset.sum_coe_sort T (fun a => walk T x j (rev a y)), c, walk, step]
    push_cast
    field_simp

end ClassWalk
end
