import Ten.Squares
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped Classical
noncomputable section
namespace Ten.Squares

variable {G X : Type*} [Group G] [MulAction G X]

/-! In a permutation centralizer, sufficiently many commuting involutions
force large agreement counts. The shifts T_i are usually the first half
of the powers of a permutation, on the period class of x. -/

def images (S : Finset G) (x : X) := S.image fun s => s • x

theorem image_bound {I : Type*} (S : Finset G) (x : X) (C : Finset X)
    (shifts : Finset I) (T : I → X → X)
    (hi : ∀ i, Function.Injective (T i))
    (hc : ∀ i j y, T i (T j y) = T j (T i y))
    (hd : Set.InjOn (fun i => T i (T i x)) ↑shifts)
    (he : ∀ i ∈ shifts, ∀ s ∈ S, T i (s • x) ∈ C)
    (hT : ∀ i, ∀ s ∈ S, ∀ y, T i (s • y) = s • T i y)
    (h₂ : ∀ s ∈ S, s ^ 2 = 1)
    (hab : ∀ s ∈ S, ∀ t ∈ S, Commute s t) :
    #shifts * #(images S x) ≤ #C := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => T p.1 p.2) ?_ ?_
  · rintro ⟨i, y⟩ hp
    obtain ⟨hi', hy⟩ := mem_product.mp hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    exact he i hi' s hs
  · rintro ⟨i, y⟩ hp ⟨j, z⟩ hq h
    obtain ⟨hi', hy⟩ := mem_product.mp hp
    obtain ⟨hj', hz⟩ := mem_product.mp hq
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    change T i (s • x) = T j (t • x) at h
    have h₁ := congrArg (fun z => s • z) h
    have h₃ := congrArg (fun z => t • z) h
    rw [← hT i s hs, ← hT j s hs, ← mul_smul, ← pow_two, h₂ s hs, one_smul,
      ← mul_smul] at h₁
    rw [← hT i t ht, ← hT j t ht, ← mul_smul, (hab t ht s hs).eq, ← mul_smul,
      ← pow_two, h₂ t ht, one_smul] at h₃
    have hij : i = j := hd hi' hj' (by
      change T i (T i x) = T j (T j x)
      rw [h₁, hc i j, h₃])
    subst j
    exact Prod.ext rfl (hi i h)

def agreements (S : Finset G) (x : X) : ℕ :=
  ∑ s ∈ S, #(S.filter fun t => t • x = s • x)

theorem cauchy_agree (S : Finset G) (x : X) :
    #S ^ 2 ≤ #(images S x) * agreements S x := by
  let f : G → X := fun s => s • x
  let w : X → ℕ := fun y => #(S.filter fun t => f t = y)
  have hm : ∀ s ∈ S, f s ∈ images S x := fun s hs => mem_image_of_mem _ hs
  have h₁ : #S = ∑ y ∈ images S x, w y :=
    card_eq_sum_card_fiberwise (f := f) (by intro s hs; exact hm s hs)
  have h₂ : agreements S x = ∑ y ∈ images S x, w y ^ 2 := by
    change (∑ s ∈ S, w (f s)) = _
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_congr rfl
    intro y hy
    calc
      _ = ∑ _t ∈ S with f _t = y, w y := by
        apply sum_congr rfl
        intro t ht
        rw [(mem_filter.mp ht).2]
      _ = _ := by rw [sum_const, smul_eq_mul, pow_two]
  rw [h₁, h₂]
  simpa using sum_mul_sq_le_sq_mul_sq (images S x) (fun _ => (1 : ℕ)) w

theorem sum_agree (S : Finset G) (Y : Finset X) (F : ℕ)
    (hfix : ∀ s ∈ S, ∀ t ∈ S, t ≠ s → #(Y.filter (fun x => t • x = s • x)) ≤ F) :
    ∑ x ∈ Y, agreements S x ≤ #S * (#Y + #S * F) := by
  have hcounts (s : G) :
      (∑ x ∈ Y, #(S.filter fun t => t • x = s • x)) =
      ∑ t ∈ S, #(Y.filter fun x => t • x = s • x) := by
    calc
      _ = ∑ x ∈ Y, ∑ t ∈ S, if t • x = s • x then 1 else 0 := by simp
      _ = _ := by rw [sum_comm]; simp
  unfold agreements
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s hs
  rw [hcounts]
  calc
    _ ≤ ∑ t ∈ S, ((if t = s then #Y else 0) + F) := by
      apply sum_le_sum
      intro t ht
      by_cases h : t = s
      · simp [h]
      · simpa [h] using hfix s hs t ht h
    _ = _ := by simp [sum_add_distrib, hs]

theorem cap (S : Finset G) (Y : Finset X) (F E : ℕ)
    (hfix : ∀ s ∈ S, ∀ t ∈ S, t ≠ s → #(Y.filter (fun x => t • x = s • x)) ≤ F)
    (himg : ∀ x ∈ Y, #(images S x) ≤ E) :
    #Y * #S ^ 2 ≤ E * (#S * (#Y + #S * F)) := by
  calc
    _ = ∑ _x ∈ Y, #S ^ 2 := by simp
    _ ≤ ∑ x ∈ Y, E * agreements S x :=
      sum_le_sum (fun x hx => (cauchy_agree S x).trans (Nat.mul_le_mul_right _ (himg x hx)))
    _ ≤ _ := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_agree S Y F hfix)

/-- Ordered pairs with non-involutive difference agreeing at x. -/
def hits (V : Finset G) (x : X) : ℕ :=
  ∑ s ∈ V, #((bad V s).filter fun t => t • x = s • x)

lemma incidence (V : Finset G) (Y : Finset X) (F : ℕ)
    (hfix : ∀ s ∈ V, ∀ t ∈ bad V s, #(Y.filter (fun x => t • x = s • x)) ≤ F) :
    ∑ x ∈ Y, hits V x ≤ #V ^ 2 * F := by
  unfold hits
  rw [sum_comm, pow_two, Nat.mul_assoc]
  calc
    _ ≤ ∑ _s ∈ V, (#V * F) := by
      apply sum_le_sum
      intro s hs
      calc
        _ = ∑ x ∈ Y, ∑ t ∈ bad V s, if t • x = s • x then 1 else 0 := by simp
        _ = ∑ t ∈ bad V s, #(Y.filter (fun x => t • x = s • x)) := by
          rw [sum_comm]; simp
        _ ≤ ∑ _t ∈ bad V s, F := sum_le_sum (hfix s hs)
        _ = #(bad V s) * F := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ = _ := by simp

theorem fibre_count (V : Finset G) (x : X) (m : ℕ)
    (hmany : ∀ W ⊆ V, 4 * 4 ^ m < #W →
      #W * #W ≤ 8 * (m + 1) * ∑ s ∈ W, #(bad W s)) :
    #V ^ 2 ≤ #(images V x) * (4 * 4 ^ m * #V + 8 * (m + 1) * hits V x) := by
  have hm : ∀ s ∈ V, s • x ∈ images V x := fun s hs => mem_image_of_mem _ hs
  apply (cauchy_agree V x).trans
  apply Nat.mul_le_mul_left
  let f : G → ℕ := fun s => 4 * 4 ^ m +
    8 * (m + 1) * #((bad V s).filter fun t => t • x = s • x)
  have hf : 4 * 4 ^ m * #V + 8 * (m + 1) * hits V x = ∑ s ∈ V, f s := by
    simp [f, sum_add_distrib, ← mul_sum, hits, Nat.mul_comm (#V)]
  rw [hf, ← sum_fiberwise_of_maps_to hm]
  unfold agreements
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro y _
  let W := V.filter fun s => s • x = y
  have hw : W ⊆ V := filter_subset _ _
  have ha : (∑ s ∈ W, #(V.filter fun t => t • x = s • x)) = #W * #W := by
    calc
      _ = ∑ _s ∈ W, #W := by
        apply sum_congr rfl
        intro s hs
        rw [(mem_filter.mp hs).2]
      _ = _ := by simp
  change (∑ s ∈ W, _) ≤ ∑ s ∈ W, f s
  rw [ha]
  by_cases h : 4 * 4 ^ m < #W
  · apply (hmany W hw h).trans
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    unfold f
    rw [(mem_filter.mp hs).2]
    have hs' : bad W s = (bad V s).filter (fun t => t • x = y) := by
      ext t
      simp [W, bad, and_assoc, and_comm]
    rw [hs']
    exact Nat.le_add_left _ _
  · calc
      _ ≤ #W * (4 * 4 ^ m) := Nat.mul_le_mul_left _ (le_of_not_gt h)
      _ = ∑ _s ∈ W, 4 * 4 ^ m := by simp
      _ ≤ _ := sum_le_sum (fun _ _ => Nat.le_add_right _ _)

/-- An integral version of the exceptional set estimate. Cauchy--Schwarz is
taken separately on each orbit, and the small fibres are charged explicitly. -/
theorem exceptional (V : Finset G) (Y : Finset X) (m R F B : ℕ) (len : G → ℕ)
    (h₀ : len 1 = 0) (hR : ∀ a ∈ V, ∀ b ∈ V, len (a⁻¹ * b) ≤ R)
    (hmul : ∀ x y, len (x * y) ≤ len x + len y)
    (hsmall : ∀ S : Finset G, (∀ s ∈ S, s ^ 2 = 1 ∧ len s ≤ m * R) →
      (∀ s ∈ S, ∀ t ∈ S, Commute s t) → #S < 2 ^ m)
    (hfix : ∀ s ∈ V, ∀ t ∈ bad V s, #(Y.filter (fun x => t • x = s • x)) ≤ F)
    (himg : ∀ x ∈ Y, #(images V x) ≤ B) :
    #Y * #V ^ 2 ≤ B * (#Y * (4 * 4 ^ m * #V) + 8 * (m + 1) * (#V ^ 2 * F)) := by
  have hmany : ∀ W ⊆ V, 4 * 4 ^ m < #W →
      #W * #W ≤ 8 * (m + 1) * ∑ s ∈ W, #(bad W s) :=
    fun W hw h => many_differences W len R m h h₀
      (fun a ha b hb => hR _ (hw ha) _ (hw hb)) hmul hsmall
  calc
    _ = ∑ _x ∈ Y, #V ^ 2 := by simp
    _ ≤ ∑ x ∈ Y, B * (4 * 4 ^ m * #V + 8 * (m + 1) * hits V x) := by
      apply sum_le_sum
      exact fun x hx => (fibre_count V x m hmany).trans (Nat.mul_le_mul_right _ (himg x hx))
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (incidence V Y F hfix)) _)
end Ten.Squares

