import InsideGrowth.Layer

/-!
# Binary products count the nontrivial layers

We keep a full set of binary products for each possible truncation
of the series. This lets the argument stop at the first radius where
the size of the ambient word ball is known.
-/
open Finset Real Subgroup Vtlean.NonVN
open scoped Classical
noncomputable section
namespace SeriesCost
variable {G : Type*} [Group G] {H K : Subgroup G} {A B : Finset G}
    {r R M : ℝ} {x g : G} {s t k : ℕ}

def Cube (A : Finset G) (r : ℝ) (H : Subgroup G) (k : ℕ) : Prop :=
  ∃ W : Finset G, W.card = 2^k ∧ ∀ x ∈ W, x ∈ H ∧ x ∈ ball A (k*r)

theorem empty (A : Finset G) (r : ℝ) (H : Subgroup G) : Cube A r H 0 := by
  refine ⟨{1},by simp,?_⟩
  intro x h
  rw [mem_singleton.mp h]
  exact ⟨H.one_mem,one_ball _ _⟩

theorem Cube.upper (a : Cube A r H k) (h : (k:ℝ)*r ≤ R) :
    2^k ≤ (ball A R).card := by
  obtain ⟨W,c,p⟩ := a
  rw [← c]
  exact card_le_card fun x hx => ball_mono h (p x hx).2

theorem Cube.more (a : Cube A r H k) (hr : 0 ≤ r) (sub : H ≤ K)
    (hg : g ∈ ball A r) (m : g ∈ K) (out : g ∉ H) : Cube A r K (k+1) := by
  obtain ⟨W,c,p⟩ := a
  let V := W.image (g * ·)
  have d : Disjoint W V := by
    apply disjoint_left.mpr
    intro x hx hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    apply out
    simpa only [mul_inv_cancel_right] using H.mul_mem (p _ hx).1 (H.inv_mem (p _ hy).1)
  have eq : V.card = W.card := card_image_of_injective W (mul_right_injective g)
  refine ⟨W ∪ V,?_,?_⟩
  · rw [card_union_of_disjoint d,eq,c,pow_succ,mul_two]
  intro x hx
  rw [Nat.cast_succ,add_mul,one_mul,add_comm]
  rcases mem_union.mp hx with h|h
  · exact ⟨sub (p _ h).1,ball_mono (le_add_of_nonneg_left hr) (p _ h).2⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact ⟨K.mul_mem m (sub (p _ hy).1),mem_ball_mul hr (by positivity) hg (p _ hy).2⟩

#print axioms Cube.more
end SeriesCost
end
