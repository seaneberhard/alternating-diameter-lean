import SeePrime.Generate
import SeePrime.Short

/-!
# Lifting words through an image with a displacement budget
-/
open Finset Ten.Law
open scoped Classical
noncomputable section
namespace SeePrime
variable {G T : Type*} [Group G] {U : Set G} {D : Gauge G} {R : ℝ}
    {C J : Subgroup G} {f : G → T} {B : Finset T} {g : G}


open Real Vtlean.NonVN
variable {F : Type*} [Group F] [Fintype F] {f : C →* F} {r : ℝ} {y : F}

theorem lift_letter (h : y ∈ marking f D r ∨ y⁻¹ ∈ marking f D r) :
    ∃ x : C, D.dist x.val ≤ r ∧ f x = y := by
  rcases h with h|h
  · exact mem_mark.mp h
  obtain ⟨x,b,e⟩ := mem_mark.mp h
  exact ⟨x⁻¹,by rw [Subgroup.coe_inv,D.rev]; exact b,by rw [map_inv,e,inv_inv]⟩

theorem lift_list (w : List F) (h : ∀ g ∈ w, g ∈ marking f D r ∨ g⁻¹ ∈ marking f D r) :
    ∃ x : C, D.dist x.val ≤ w.length*r ∧ f x = w.prod := by
  induction w with
  | nil => exact ⟨1,by simp [D.unit],by simp⟩
  | cons a w ih =>
    obtain ⟨x,b,e⟩ := lift_letter (h a (by simp))
    obtain ⟨z,c,t⟩ := ih (fun g hg => h _ (List.mem_cons_of_mem _ hg))
    refine ⟨x*z,?_,by rw [map_mul,e,t,List.prod_cons]⟩
    rw [Subgroup.coe_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (D.triangle _ _).trans (add_le_add b c)

theorem lift_ball {p : ℕ} (hr : 0 ≤ r) (hR : 0 ≤ R) (h : y ∈ ball (marking f D r) R)
    (dv : p ∣ orderOf y) :
    ∃ x ∈ C, D.dist x ≤ R*r ∧ p ∣ orderOf x := by
  obtain ⟨w,letters,b,rfl⟩ := (mem_ball_iff hR).mp h
  obtain ⟨x,c,e⟩ := lift_list w letters
  rw [←e] at dv
  exact ⟨x.val,x.property,c.trans (mul_le_mul_of_nonneg_right b hr),
    by rw [Subgroup.orderOf_coe]; exact dv.trans (image_order f x)⟩

#print axioms lift_ball
end SeePrime
end
