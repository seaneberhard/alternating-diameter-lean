import Ten.Reference

/-!
# Quadratic cost for the reference word

For the mask operator T put D = 1 - T and let y solve (1 + T)y = Dx.
The expected squared displacement of the word with the mask between
two prescribed factors is at most 4 times the quadratic form of
(1 - T)/(1 + T), plus twice the two squared endpoint displacements.
-/

namespace Ten.Reference
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem complete_square (D : E →ₗ[ℝ] E) (symm : ∀ a b, ⟪D a,b⟫ = ⟪D b,a⟫)
    (upper : ∀ v, ⟪D v,v⟫ ≤ 2*‖v‖^2)
    (x y m : E) (solve : D (x + y) = (2:ℝ) • y) :
    2 * ⟪D x,x⟫ + 4 * ⟪D x,m⟫ + 2 * ⟪D m,m⟫ ≤ 4 * ⟪x,y⟫ + 4 * ‖m‖^2 := by
  have e (u : E) : ⟪D x,u⟫ + ⟪D y,u⟫ = 2 * ⟪y,u⟫ := by
    rw [← inner_add_left,← map_add,solve,real_inner_smul_left]
  have h := upper (m-y)
  simp only [map_sub,inner_sub_left,inner_sub_right,norm_sub_sq_real,symm m y] at h
  have h₁ := e x
  have h₂ := e m
  have h₃ := e y
  rw [symm y x,real_inner_comm x y] at h₁
  rw [real_inner_comm m y] at h₂
  rw [real_inner_self_eq_norm_sq] at h₃
  linarith

theorem sharp_radius (D : E →ₗ[ℝ] E) (symm : ∀ a b, ⟪D a,b⟫ = ⟪D b,a⟫)
    (pos : ∀ v, 0 ≤ ⟪D v,v⟫) (upper : ∀ v, ⟪D v,v⟫ ≤ 2*‖v‖^2)
    (x y m d : E) (solve : D (x + y) = (2:ℝ) • y) :
    value D (x + (m+d)) (x + (m-d)) ≤ 4 * ⟪x,y⟫ + 2 * (‖m+d‖^2 + ‖m-d‖^2) := by
  rw [expansion D symm,norm_add_sq_real,norm_sub_sq_real]
  linarith [complete_square D symm upper x y m solve,pos d]

end
end Ten.Reference

#print axioms Ten.Reference.sharp_radius
