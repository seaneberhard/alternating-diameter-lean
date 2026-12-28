import Six.PromoCert
import Six.PromoTrials

/-! A fresh test rank and all preceding training ranks are drawn uniformly
from the selected cycles. The decoder continues to use the entire alphabet
as in paper.tex 3028. -/

noncomputable section
namespace Six.PromoHit
open Finset Real PromoInsert PromoTrials

variable {α β X : Type*} {m : ℕ} [Fintype α] [DecidableEq α]

private def rankWeight [Fintype X] (f : X ↪ α) (b : α) : ℝ :=
  if b ∈ univ.map f then (Fintype.card X : ℝ)⁻¹ else 0

private theorem mass [Fintype X] [Nonempty X] (f : X ↪ α) :
    ∑ b, rankWeight f b = 1 := by
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  simp only [rankWeight, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    card_map, card_univ, mul_inv_cancel₀ hx.ne']

private theorem ranks [Fintype X] (f : X ↪ α) (P : (Fin m → α) → Prop)
    [DecidablePred P] :
    (∑ a, if P a then (∏ j, rankWeight f (a j)) else 0) =
      (∑ z : Fin m → X, if P (f ∘ z) then (1:ℝ) else 0) / (Fintype.card X : ℝ)^m := by
  let lift : (Fin m → X) ↪ (Fin m → α) :=
    ⟨fun z => f ∘ z, fun _ _ h => funext fun j => f.injective (congrFun h j)⟩
  have hf (x : X) : rankWeight f (f x) = (Fintype.card X : ℝ)⁻¹ :=
    ite_eq_left (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
  have off (a : Fin m → α) (_ : a ∈ univ) (ha : a ∉ univ.map lift) :
      (if P a then (∏ j, rankWeight f (a j)) else 0) = 0 := by
    have hb : ∃ j, a j ∉ univ.map f := by
      by_contra! h
      have hall (j : Fin m) : ∃ x, f x = a j := by
        obtain ⟨x, _, hx⟩ := mem_map.mp (h j)
        exact ⟨x, hx⟩
      choose z hz using hall
      exact ha (mem_map.mpr ⟨z, mem_univ _, funext hz⟩)
    obtain ⟨j,hj⟩ := hb
    split
    · exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
    · rfl
  rw [← sum_subset (subset_univ _) off, sum_map, sum_div]
  refine sum_congr rfl fun z _ => ?_
  change (if P (f ∘ z) then (∏ j, rankWeight f (f (z j))) else 0) = _
  simp only [hf, prod_const, card_univ, Fintype.card_fin, inv_pow]
  split <;> simp

omit [DecidableEq α] [Fintype α] in
private theorem snoc_map (f : X ↪ α) (x : X) (y : Fin m → X) :
    f ∘ Fin.snocEquiv (fun _ : Fin (m+1) => X) (x,y) =
    Fin.snocEquiv (fun _ : Fin (m+1) => α) (f x, f ∘ y) := by
  funext j
  change f (Fin.snoc (α:=fun _ : Fin (m+1) => X) y x j) =
    Fin.snoc (α:=fun _ : Fin (m+1) => α) (f ∘ y) (f x) j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

variable [Nonempty α] [DecidableEq β]

/-- Count successful unshifted queries before either narrow shift is exposed. -/
theorem hit (e : α ↪ β) (B : Finset (Equiv.Perm β)) (hB : ∀ g ∈ B, g.symm ∈ B)
    {g : Equiv.Perm β} (hg : g ∈ B) (f : X ↪ α) [Fintype X] [Nonempty X]
    {N K U : ℝ} (hN : 1 < N) (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(m+1:ℕ) : ℝ))
    (hsize : 100000 / (N-1) ≤ log K)
    (hU : ∀ y : Fin (m+1) → β, log (imagesIn e B y).card ≤ U) :
    0.00009 * Fintype.card X * Fintype.card (Fin m → X) ≤
      ∑ x : X, ∑ y : Fin m → X,
        if 1/K ≤ lastScore e B N g (f ∘ y) (f x) then (1:ℝ) else 0 := by
  have hn (b : α) : 0 ≤ rankWeight f b := by
    unfold rankWeight
    split <;> positivity
  have hs := narrow_success e B hB hg (Fin.last m) hn (mass f) hN hK hlength hsize hU
  rw [ranks f, le_div_iff₀ (by positivity),
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m+1) => X)), Fintype.sum_prod_type] at hs
  simp only [snoc_map, accepted, mem_filter, mem_univ, true_and] at hs
  simp only [snoc_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact le_trans (le_of_eq (by ring)) hs

#print axioms hit

end Six.PromoHit
