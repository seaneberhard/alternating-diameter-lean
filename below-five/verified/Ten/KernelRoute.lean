import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Routing in the kernel of a bounded quotient

Take X to be the set of tuples in a large orbit and Q the induced action
on the union of the small orbits. Use more disjoint buffers than the size
of Q. A coincidence in Q gives a move between buffers in the kernel.
Route the pair of buffers to a prescribed pair of disjoint tuples by one
conjugation. A spare buffer then removes the disjointness requirement.
The proof works for an arbitrary seminorm and any invariant set of tuples.
-/
namespace Ten.KernelRoute
variable {G Q X J : Type*} [Group G] [Group Q] [MulAction G X]
    [Fintype J] [Fintype Q]

structure Budget (G : Type*) [Group G] where
  cost : G → ℝ
  inv : ∀ g, cost g⁻¹ = cost g
  mul : ∀ g h, cost (g*h) ≤ cost g + cost h

variable (r : Budget G) (χ : G →* Q) (z : J → X) (a : X) (H : ℝ)
    (many : Fintype.card Q < Fintype.card J)
    (cover : ∀ i, ∃ g : G, g • a = z i ∧ r.cost g ≤ H)

include many cover in
theorem disjoint_route (x y : X)
    (both : ∀ i j, i ≠ j → ∃ u : G, u • z i = x ∧ u • z j = y ∧ r.cost u ≤ H) :
    ∃ g : G, g • x = y ∧ χ g = 1 ∧ r.cost g ≤ 4 * H := by
  choose f hf hcost using cover
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t => χ (f t)) many
  obtain ⟨u,hx,hy,hu⟩ := both i j hij
  refine ⟨u * (f j * (f i)⁻¹) * u⁻¹, ?_, ?_, ?_⟩
  · rw [← hx, mul_smul, inv_smul_smul, mul_smul, mul_smul, ← hf i,
      inv_smul_smul, hf j, hy]
  · change χ (f i) = χ (f j) at eq
    simp [eq]
  · have hi := r.mul (f j) (f i)⁻¹
    rw [r.inv] at hi
    have h := r.mul (u * (f j * (f i)⁻¹)) u⁻¹
    rw [r.inv] at h
    linarith [r.mul u (f j * (f i)⁻¹), hcost i, hcost j]

def bridge (x y : X) : Prop :=
  ∀ i j, i ≠ j → ∃ u : G, u • z i = x ∧ u • z j = y ∧ r.cost u ≤ H

include many cover in
theorem via_buffer (x y b : X) (h₁ : bridge r z H x b) (h₂ : bridge r z H b y) :
    ∃ g : G, g • x = y ∧ χ g = 1 ∧ r.cost g ≤ 8 * H := by
  obtain ⟨g,hg,cg,rg⟩ := disjoint_route r χ z a H many cover x b h₁
  obtain ⟨f,hf,cf,rf⟩ := disjoint_route r χ z a H many cover b y h₂
  exact ⟨f*g, by rw [mul_smul,hg,hf], by rw [map_mul,cf,cg,one_mul],
    by linarith [r.mul f g]⟩

include many cover in
/-- The same quotient value is attainable by fixing the output tuple.
Such representatives correct the quotient at a bounded extra cost. -/
theorem fix_output (y b : X) (u : G)
    (h₁ : bridge r z H (u • y) b) (h₂ : bridge r z H b y) :
    ∃ f : G, f • y = y ∧ χ f = χ u ∧ r.cost f ≤ r.cost u + 8*H := by
  obtain ⟨g,hg,cg,rg⟩ := via_buffer r χ z a H many cover (u • y) y b h₁ h₂
  exact ⟨g*u, by rw [mul_smul,hg], by rw [map_mul,cg,one_mul],
    by linarith [r.mul g u]⟩

end Ten.KernelRoute
#print axioms Ten.KernelRoute.disjoint_route
#print axioms Ten.KernelRoute.via_buffer
#print axioms Ten.KernelRoute.fix_output

