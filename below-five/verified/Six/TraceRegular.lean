import Six.TraceCommon
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The regular walk

The regular representation used in paper.tex, lines 2078–2104, acts by left
translation. Its walk matrix and every power are invariant under simultaneous
right translation of the two indices.
-/

noncomputable section

namespace Six.TraceRegular

variable {G : Type*} [Group G] [Fintype G]

def ρ (g : G) : EuclideanSpace ℝ G →ₗᵢ[ℝ] EuclideanSpace ℝ G :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g)).toLinearIsometry

theorem ρ_apply (g : G) (v : EuclideanSpace ℝ G) (i : G) :
    ρ g v i = v (g⁻¹ * i) := rfl

/-- The homomorphism version can also be used in the short conjugate estimate. -/
def regular : G →* (EuclideanSpace ℝ G →ₗᵢ[ℝ] EuclideanSpace ℝ G) where
  toFun := ρ
  map_one' := by
    ext v i
    change ρ (1 : G) v i = v i
    simp [ρ_apply]
  map_mul' g h := by
    ext v i
    change ρ (g * h) v i = ρ g (ρ h v) i
    simp [ρ_apply, mul_assoc]

def K (p : G → ℝ) : Matrix G G ℝ := Matrix.of fun i j => p (i * j⁻¹)

omit [Fintype G] in
theorem K_apply (p : G → ℝ) (i j : G) : K p i j = p (i * j⁻¹) := rfl

theorem row_sum (p : G → ℝ) (i : G) : (∑ j, K p i j) = ∑ g, p g := by
  refine Fintype.sum_equiv (Equiv.divLeft i) _ _ fun j => ?_
  simp [K_apply, div_eq_mul_inv]

theorem column_sum (p : G → ℝ) (j : G) : (∑ i, K p i j) = ∑ g, p g := by
  exact Fintype.sum_equiv (Equiv.mulRight j⁻¹) _ _ fun _ => rfl

theorem ρ_sum (g : G) (v : EuclideanSpace ℝ G) :
    (∑ i, ρ g v i) = ∑ i, v i :=
  Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl

variable [DecidableEq G]

theorem walk_eq (p : G → ℝ) : TraceCommon.walk ρ p = Matrix.toEuclideanLin (K p) := by
  ext v i
  rw [TraceCommon.walk_apply, WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ g, (p g • ρ g v) i) = ∑ j, K p i j * v j
  symm
  refine Fintype.sum_equiv (Equiv.divLeft i) _ _ fun j => ?_
  change p (i * j⁻¹) * v j = p (i / j) * v ((i / j)⁻¹ * i)
  simp [div_eq_mul_inv, mul_assoc]

theorem pow_translate (p : G → ℝ) (N : ℕ) (i j a : G) :
    ((K p) ^ N) (i * a) (j * a) = ((K p) ^ N) i j := by
  induction N generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun l => ?_
    simp [ih, K_apply, mul_assoc]

theorem diagonal (p : G → ℝ) (N : ℕ) (i j : G) :
    ((K p) ^ N) i i = ((K p) ^ N) j j := by
  simpa using pow_translate p N j j (j⁻¹ * i)

/-- The identity column is the law obtained by repeated left convolution. -/
theorem pow_apply_one (q : G → ℝ) (m : ℕ → G → ℝ)
    (h0 : ∀ x, m 0 x = if x = 1 then 1 else 0)
    (hs : ∀ j x, m (j+1) x = ∑ y, q y * m j (y⁻¹ * x)) (M : ℕ) (x : G) :
    (K q ^ M) x 1 = m M x := by
  induction M generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply, h0]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply, hs]
    refine Fintype.sum_equiv (Equiv.divLeft x) _ _ fun y => ?_
    simp [ih, K_apply, div_eq_mul_inv, mul_assoc]

end Six.TraceRegular
