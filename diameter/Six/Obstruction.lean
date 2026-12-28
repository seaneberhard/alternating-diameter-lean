import Six.AltReturn
import Six.TraceFinal

/-! The two obstructions of §17 for an arbitrary symmetric generating alphabet.
The scale, displacement, and collision estimates all refer to the same vector.
The Cayley distance on inverses makes the kernel convention agree with the
right-invariant word distance. -/
noncomputable section
open Equiv Real GroupDiameter Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple Filter
namespace Six.OnAlt
open PowerPrice TraceRegular TraceCommon TraceFinal
variable {n k : ℕ}

abbrev Vector (n k : ℕ) := Fin k → EuclideanSpace ℝ (A n)
def Energy (z : Vector n k) (μ : Law (A n)) : ℝ := energy ρ μ.mass z

/-- The same functional tests every later walk, whether or not the laws commute. -/
structure Barrier (p : Law (A n)) (z : Vector n k) : Prop where
  small : Energy z p ≤ 1
  large : ∃ g : A n, (n:ℝ) ^ (3.59:ℝ) < D z g
  test : ∀ {μ : Law (A n)} {x a d : ℝ}, Test (extend μ) x a →
    (K μ.mass).PosSemidef → Energy z μ ≤ ((n:ℝ)^(d+0.0001))^2 →
    6.219 ≤ 1.626 + d + CostOpening.P x + (a-x)/2

def Obstruction (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(6.22:ℝ) < diam S →
    ∀ (p : Law (A n)), (K p.mass).PosSemidef →
      (∀ g, p.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(1.626:ℝ))) →
      ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card (A n) ∧ ∃ z : Vector n k, Barrier p z

theorem obstruction : ∀ᶠ n : ℕ in atTop, Obstruction n := by
  filter_upwards [Diameter250.eventually_room, returns, eventually_test] with n hn rates test
  intro S gen bad p hp support
  cases subsingleton_or_nontrivial (A n) with
  | inl trivialG =>
    rw [diam, SimpleGraph.diam_eq_zero.mpr (.inr trivialG), Nat.cast_zero] at bad
    exact ((rpow_nonneg (Nat.cast_nonneg _) _).not_gt bad).elim
  | inr nt =>
    let Γ := SimpleGraph.mulCayley (S : Set (A n))
    let d := fun i j : A n => (Γ.dist i⁻¹ j⁻¹ : ℝ)
    have hc : Γ.Connected := Vtlean.FiniteSimple.connected gen
    have diag : ∀ i, d i i = 0 := by intro i; simp [d]
    have tri : ∀ i j l, d i l ≤ d i j + d j l := by
      intro i j l
      unfold d
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr hc.dist_triangle
    have step : ∀ i j, p.mass (i * j⁻¹) ≠ 0 → d i j ≤ (n:ℝ)^(1.626:ℝ) := by
      intro i j h
      apply (dist_iff gen i⁻¹ j⁻¹ (by positivity : 0 ≤ (n:ℝ)^(1.626:ℝ))).mpr
      rw [inv_inv]
      exact support _ h
    have far : ∃ i j, (n:ℝ)^(6.22:ℝ) < d i j := by
      obtain ⟨i,j,h⟩ := SimpleGraph.exists_dist_eq_diam (G := Γ)
      refine ⟨i⁻¹,j⁻¹,?_⟩
      unfold d
      rw [inv_inv, inv_inv,h]
      exact bad
    have hn2 : 2 ≤ n := by have := hn.size; omega
    have card : (Fintype.card (A n):ℝ) ≤ (n:ℝ)^n := by
      have h : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast (Nat.factorial_le_pow n)
      linarith only [h,twice hn2,Nat.cast_nonneg (α := ℝ) (Fintype.card (A n))]
    obtain ⟨k,hk,hd,z,lo,hi,estimate⟩ := test card p.mass p.sum_mass hp
      p.mass_nonneg d diag tri step far
    refine ⟨k,hk,hd,z,lo,hi,?_⟩
    intro μ x a b hit psd h
    obtain ⟨M,_,long,short,small⟩ := small_return hn2 rates hit
    exact obstruct hn short (estimate μ.mass M _ μ.sum_mass psd long small h)

end Six.OnAlt
#print axioms Six.OnAlt.obstruction
