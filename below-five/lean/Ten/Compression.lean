import Ten.ClassEnergy
import Ten.ClassVector
import Ten.ClassCollect

/-!
# An averaging inequality with a freely varying commuting action

For each h in the subgroup of slots one may append a different orthogonal
operator V h, provided that it commutes with both the left and right actions.
Applied to the rows of a cyclic permutation this avoids a pointwise
character ratio estimate.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Twist
variable {H B I : Type*} [Group H] [Fintype H] [Fintype B] [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : Action H E} {M : Mirror R}

structure Data (M : Mirror R) where
  V : H → Module.End ℝ E
  Z : Module.End ℝ E
  orthV : ∀ h x y, ⟪V h x,V h y⟫ = ⟪x,y⟫
  orthZ : ∀ x y, ⟪Z x,Z y⟫ = ⟪x,y⟫
  vh : ∀ h g x, R.act g (V h x) = V h (R.act g x)
  vj : ∀ h g x, M.right g (V h x) = V h (M.right g x)
  zh : ∀ g x, R.act g (Z x) = Z (R.act g x)

namespace Data

variable (D : Data M)

def Y (h : H) : Module.End ℝ E := R.act h * D.V h

theorem local_price {x : E} {c : H → ℝ} (hx : M.Central x)
    (hc : R.Joint c x) (hs : Spherical c) :
    (∑ h, ⟪D.Y h x,D.Z x⟫)^2 ≤ Fintype.card H * (mass c * ⟪x,x⟫^2) := by
  have hV (h : H) : M.Central (D.V h x) :=
    fun g => by rw [D.vh, hx, D.vj]
  have hW (h : H) : R.Joint c (D.V h x) := R.transform hc _ (D.vh h)
  rw [← D.orthZ x x]
  apply single_bound hs (fun h => D.V h x)
  · intro h
    rw [D.orthV, D.orthZ]
  intro g h
  change ⟪R.act g (D.V g x), R.act h (D.V h x)⟫ = _
  rw [R.adj, ← R.compose, real_inner_comm (R.act _ _) (D.V g x)]
  rw [M.matrix_entry (hV h) (hV g) (hW h), real_inner_comm (D.V g x) (D.V h x)]

theorem diagonal {d : I → H → ℝ} (hd : Function.Injective d)
    (A B : I → E) (ha : ∀ i, R.Joint (d i) (A i)) (hb : ∀ i, R.Joint (d i) (B i)) :
    ⟪∑ i, A i, ∑ i, B i⟫ = ∑ i, ⟪A i, B i⟫ := by
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, sum_eq_single i]
  · intro j _ hji
    exact R.perp (ha i) (hb j) (hd.ne hji.symm)
  · simp

theorem aggregate (f : B → H) (hall : ∀ x, ∃ b g, g * f b * g⁻¹ = x)
    (v : I → E) {d : I → H → ℝ} (hd : Function.Injective d)
    (hv : ∀ i, R.Joint (d i) (v i)) (hn : ∀ i, v i ≠ 0) (cent : M.Central (∑ i, v i)) :
    (∑ h, ⟪D.Y h (∑ i, v i), D.Z (∑ i, v i)⟫)^2 ≤
      Fintype.card B * ((Fintype.card H : ℝ) * ∑ h, ⟪R.act h (∑ i, v i), ∑ i, v i⟫^2) := by
  have h0 (i : I) := M.retain v hd hv cent i
  have hs (i : I) := M.spherical (h0 i) (hv i) (hn i)
  have left (h : H) :
      ⟪D.Y h (∑ i, v i), D.Z (∑ i, v i)⟫ = ∑ i, ⟪D.Y h (v i),D.Z (v i)⟫ := by
    rw [map_sum, map_sum]
    exact diagonal hd _ _ (fun i => R.shift (R.transform (hv i) _ (D.vh h)) h)
      (fun i => R.transform (hv i) _ D.zh)
  have right (h : H) :
      ⟪R.act h (∑ i, v i), ∑ i, v i⟫ = ∑ i, ⟪v i,v i⟫ * d i h := by
    rw [map_sum]
    refine (diagonal hd (fun i => R.act h (v i)) v (fun i => R.shift (hv i) h) hv).trans ?_
    exact sum_congr rfl fun i _ => (M.matrix_entry (h0 i) (h0 i) (hv i) h).trans (mul_comm ..)
  simp only [left, right]
  rw [sum_comm]
  exact collect hs hd f hall (fun i => ⟪v i,v i⟫)
    (fun i => ∑ h, ⟪D.Y h (v i),D.Z (v i)⟫) (fun i => D.local_price (h0 i) (hv i) (hs i))

theorem compress [FiniteDimensional ℝ E] (f : B → H)
    (hall : ∀ x, ∃ b g, g * f b * g⁻¹ = x) {x : E} (cent : M.Central x) :
    (∑ h, ⟪D.Y h x,D.Z x⟫)^2 ≤
      Fintype.card B * ((Fintype.card H : ℝ) * ∑ h, ⟪R.act h x,x⟫^2) := by
  classical
  obtain ⟨s, v, hx, hv, hn⟩ := R.parts x
  have hh : (∑ c : s, v c.val) = x := by simpa only [Finset.sum_coe_sort] using hx
  rw [← hh]
  exact D.aggregate f hall (fun c : s => v c.val) (d := Subtype.val) Subtype.val_injective
    (fun c => hv c.val c.property) (fun c => hn c.val c.property) (by rwa [hh])

end Data
end Ten.Twist

#print axioms Ten.Twist.Data.compress
