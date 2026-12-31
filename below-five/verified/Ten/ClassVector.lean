import Ten.ClassAction

/-!
# Central vectors for two commuting actions

The second action represents right multiplication in the trace model.
The decomposition of a central vector is central on every joint eigenspace.
-/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Twist
variable {H I : Type*} [Group H] [Fintype H] [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Mirror (R : Action H E) where
  right : H → Module.End ℝ E
  orth : ∀ g x y, ⟪right g x, right g y⟫ = ⟪x,y⟫
  comm : ∀ a g x, R.act g (right a x) = right a (R.act g x)

namespace Mirror

variable {R : Action H E} (M : Mirror R)

def Central (x : E) := ∀ h, R.act h x = M.right h x

variable {x y : E} {c : H → ℝ}

omit [Fintype H] in
theorem same (hx : M.Central x) (hy : M.Central y) (a h : H) :
    ⟪R.act (a*h*a⁻¹) x,y⟫ = ⟪R.act h x,y⟫ := by
  rw [R.compose, R.compose, R.adj, hx a⁻¹, hy a⁻¹, M.comm, M.orth]

theorem matrix_entry (hx : M.Central x) (hy : M.Central y) (hc : R.Joint c x) (h : H) :
    ⟪R.act h x,y⟫ = c h * ⟪x,y⟫ := by
  have hv : ⟪R.ave h x,y⟫ = ⟪R.act h x,y⟫ := by
    rw [R.formula, real_inner_smul_left, sum_inner]
    simp only [M.same hx hy, sum_const, card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (card_pos H).ne' _
  rw [← hv, hc, real_inner_smul_left]

theorem spherical (hx : M.Central x) (hc : R.Joint c x) (hne : x ≠ 0) : Spherical c := by
  have nz : ⟪x,x⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  have val := M.matrix_entry hx hx hc
  have conj (a h : H) : c (a*h*a⁻¹) = c h := by
    apply mul_right_cancel₀ nz
    rw [← val, ← val, M.same hx hx]
  refine ⟨?_, ?_, conj, ?_⟩
  · apply mul_right_cancel₀ nz
    rw [← val, one_mul, map_one]
    rfl
  · intro h
    obtain ⟨a,ha⟩ := R.inverse h
    rw [← ha, conj]
  · intro g h
    have hsum : ∑ a, R.act (a*h*a⁻¹) x = (Fintype.card H : ℝ) • c h • x := by
      rw [← hc, R.formula, smul_inv_smul₀ (card_pos H).ne']
    apply mul_right_cancel₀ nz
    calc
      _ = ⟪R.act g (∑ a, R.act (a*h*a⁻¹) x), x⟫ := by
        rw [map_sum, sum_inner, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [← R.compose, val, mul_assoc g a, mul_assoc g (a*h)]
      _ = _ := by
        rw [hsum, map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, val]
        ring

theorem retain (v : I → E) {d : I → H → ℝ} (hd : Function.Injective d)
    (hv : ∀ i, R.Joint (d i) (v i)) (cent : M.Central (∑ i, v i)) (i : I) :
    M.Central (v i) := by
  intro g
  let z := fun j => R.act g (v j) - M.right g (v j)
  have hz (j : I) : R.Joint (d j) (z j) := by
    intro h
    dsimp [z]
    rw [map_sub, R.shift (hv j) g h, R.transform (hv j) _ (M.comm g) h, smul_sub]
  have h0 : ∑ j, z j = 0 := by
    dsimp [z]
    rw [sum_sub_distrib, ← map_sum, ← map_sum, cent g, sub_self]
  have h1 : ⟪z i,z i⟫ = 0 := by
    calc
      _ = ⟪z i, ∑ j, z j⟫ := by
        rw [inner_sum, sum_eq_single i]
        · intro j _ hji
          exact R.perp (hz i) (hz j) (hd.ne hji.symm)
        · simp
      _ = _ := by rw [h0, inner_zero_right]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)

end Mirror
end Ten.Twist

#print axioms Ten.Twist.Mirror.spherical
#print axioms Ten.Twist.Mirror.retain
