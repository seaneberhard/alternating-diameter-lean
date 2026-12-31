import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical
noncomputable section
namespace Ten.Squares
variable {G : Type*} [Group G]

/-! Greedy selection of products of commuting involutions in a large set with
few differences of order greater than two. All comparisons are finite. -/

def bad (V : Finset G) (x : G) : Finset G :=
  V.filter fun y => (x⁻¹ * y) ^ 2 ≠ 1

lemma inv_of_sq {x : G} (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by rwa [← pow_two])

lemma commute_of_good {a x y : G}
    (hx : (a⁻¹ * x) ^ 2 = 1) (hy : (a⁻¹ * y) ^ 2 = 1)
    (h : (x⁻¹ * y) ^ 2 = 1) : Commute (a⁻¹ * x) (a⁻¹ * y) := by
  have h' : ((a⁻¹ * x) * (a⁻¹ * y)) ^ 2 = 1 := by
    calc
      _ = ((a⁻¹ * x)⁻¹ * (a⁻¹ * y)) ^ 2 := by rw [inv_of_sq hx]
      _ = 1 := by simpa [mul_assoc] using h
  change _ * _ = _ * _
  have e := inv_of_sq h'
  rw [mul_inv_rev, inv_of_sq hx, inv_of_sq hy] at e
  exact e.symm

variable (V : Finset G) (a : G) (len : G → ℕ) (R B : ℕ)
def Stage (j : ℕ) (S W : Finset G) : Prop :=
  #S = 2 ^ j ∧ W ⊆ V ∧ #V ≤ #W + (j + 1) * B ∧
  (∀ x ∈ S, x ^ 2 = 1 ∧ len x ≤ j * R) ∧
  (∀ x ∈ S, ∀ y ∈ S, Commute x y) ∧
  (∀ b ∈ W, (a⁻¹ * b) ^ 2 = 1 ∧ ∀ x ∈ S, Commute (a⁻¹ * b) x)

lemma seed (ha : a ∈ V) (h₀ : len 1 = 0)
    (hB : ∀ x ∈ V, #(bad V x) ≤ B) :
    Stage V a len R B 0 {1} (V \ bad V a) := by
  refine ⟨by simp, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · have := card_le_card_sdiff_add_card (s := V) (t := bad V a)
    simpa using le_trans this (Nat.add_le_add_left (hB a ha) _)
  · simp [h₀]
  · simp
  · intro b hb
    have ⟨hv, hn⟩ := mem_sdiff.mp hb
    have hs : (a⁻¹ * b) ^ 2 = 1 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hv, h⟩)
    exact ⟨hs, by simp [Commute.one_right]⟩

lemma exists_outside {j : ℕ} {S W : Finset G}
    (hs : #S = 2 ^ j) (hw : 4 ^ j < #W) :
    ∃ b ∈ W, Disjoint S (S.image (fun x => a⁻¹ * b * x)) := by
  let D := (S ×ˢ S).image (fun p => a * (p.1 * p.2⁻¹))
  have hd : #D ≤ 4 ^ j := by
    calc
      #D ≤ #(S ×ˢ S) := card_image_le
      _ = 4 ^ j := by rw [card_product, hs, ← mul_pow]; rfl
  by_contra! hn
  have hin : W ⊆ D := by
    intro b hb
    have hj := hn b hb
    rw [disjoint_left] at hj
    push Not at hj
    obtain ⟨x, hx, hx'⟩ := hj
    obtain ⟨y, hy, hy'⟩ := mem_image.mp hx'
    exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, by
      change a * (x * y⁻¹) = b
      rw [← hy']
      group⟩
  exact hw.not_ge ((card_le_card hin).trans hd)

lemma double_stage {j : ℕ} {S W : Finset G}
    (h : Stage V a len R B j S W)
    (hB : ∀ x ∈ V, #(bad V x) ≤ B)
    (hR : ∀ b ∈ V, len (a⁻¹ * b) ≤ R)
    (hmul : ∀ x y, len (x * y) ≤ len x + len y)
    (hw : 4 ^ j < #W) :
    ∃ S' W', Stage V a len R B (j + 1) S' W' := by
  obtain ⟨hs, hwv, hv, hxs, hss, hws⟩ := h
  obtain ⟨b, hb, hd⟩ := exists_outside a hs hw
  let u := a⁻¹ * b
  have ⟨hub, hu⟩ := hws b hb
  refine ⟨S ∪ S.image (fun x => u * x), W \ bad V b, ?_, sdiff_subset.trans hwv,
    ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, card_image_of_injective _ (mul_right_injective u),
      hs, pow_succ, Nat.mul_two]
  · have hcard := card_le_card_sdiff_add_card (s := W) (t := bad V b)
    have hcard' := hB b (hwv hb)
    rw [Nat.add_mul (j + 1), one_mul]
    omega
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨(hxs x hx).1, (hxs x hx).2.trans (Nat.mul_le_mul_right R (by omega))⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [(hu y hy).mul_pow, hub, (hxs y hy).1, one_mul]
      refine ⟨rfl, (hmul u y).trans ?_⟩
      rw [Nat.add_mul, one_mul, Nat.add_comm (j * R)]
      exact Nat.add_le_add (hR b (hwv hb)) (hxs y hy).2
  · intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hss x hx y hy
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact (hu x hx).symm.mul_right (hss x hx z hz)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact (hu y hy).mul_left (hss z hz y hy)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact ((Commute.refl u).mul_left (hu z hz).symm).mul_right
        ((hu t ht).mul_left (hss z hz t ht))
  · intro c hc
    obtain ⟨hcw, hc'⟩ := mem_sdiff.mp hc
    have hbc : (b⁻¹ * c) ^ 2 = 1 := by
      by_contra he
      exact hc' (mem_filter.mpr ⟨hwv hcw, he⟩)
    obtain ⟨hsc, hcs⟩ := hws c hcw
    refine ⟨hsc, ?_⟩
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hcs x hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact (commute_of_good hub hsc hbc).symm.mul_right (hcs y hy)

theorem select_products (m : ℕ) (ha : a ∈ V) (h₀ : len 1 = 0)
    (hB : ∀ x ∈ V, #(bad V x) ≤ B)
    (hR : ∀ b ∈ V, len (a⁻¹ * b) ≤ R)
    (hmul : ∀ x y, len (x * y) ≤ len x + len y)
    (hsize : 4 ^ m + (m + 1) * B < #V) :
    ∃ S : Finset G, #S = 2 ^ m ∧
      (∀ x ∈ S, x ^ 2 = 1 ∧ len x ≤ m * R) ∧
      (∀ x ∈ S, ∀ y ∈ S, Commute x y) := by
  have aux : ∀ j ≤ m, ∃ S W, Stage V a len R B j S W := by
    intro j hj
    induction j with
    | zero => exact ⟨_, _, seed V a len R B ha h₀ hB⟩
    | succ j ih =>
      obtain ⟨S, W, h⟩ := ih (by omega)
      have h₁ := h.2.2.1
      have h₂ : 4 ^ j ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      have h₃ : (j + 1) * B ≤ (m + 1) * B := Nat.mul_le_mul_right B (by omega)
      exact double_stage V a len R B h hB hR hmul (by omega)
  obtain ⟨S, W, hs, _, _, hx, hc, _⟩ := aux m le_rfl
  exact ⟨S, hs, hx, hc⟩

def good (V : Finset G) (B : ℕ) : Finset G :=
  V.filter fun x => #(bad V x) ≤ B

lemma good_bad (x : G) (hx : x ∈ good V B) : #(bad (good V B) x) ≤ B := by
  apply le_trans _ (mem_filter.mp hx).2
  apply card_le_card
  intro y hy
  obtain ⟨hg, hy'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_filter.mp hg).1, hy'⟩

lemma good_many (ht : 2 * (∑ x ∈ V, #(bad V x)) < #V * (B + 1)) :
    #V < 2 * #(good V B) := by
  have h₁ : #(V \ good V B) * (B + 1) ≤ ∑ x ∈ V, #(bad V x) := by
    calc
      _ = ∑ _x ∈ V \ good V B, (B + 1) := by simp
      _ ≤ ∑ x ∈ V \ good V B, #(bad V x) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hv, hn⟩ := mem_sdiff.mp hx
        exact Nat.lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hv, h⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
  have h₂ := card_sdiff_add_card_eq_card (show good V B ⊆ V from filter_subset _ _)
  by_contra! hn
  have h₃ : #V * (B + 1) ≤ (2 * #(V \ good V B)) * (B + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc] at h₃
  omega

theorem many_differences (m : ℕ) (hsize : 4 * 4 ^ m < #V)
    (h₀ : len 1 = 0) (hR : ∀ a ∈ V, ∀ b ∈ V, len (a⁻¹ * b) ≤ R)
    (hmul : ∀ x y, len (x * y) ≤ len x + len y)
    (hsmall : ∀ S : Finset G, (∀ x ∈ S, x ^ 2 = 1 ∧ len x ≤ m * R) →
      (∀ x ∈ S, ∀ y ∈ S, Commute x y) → #S < 2 ^ m) :
    #V * #V ≤ 8 * (m + 1) * ∑ x ∈ V, #(bad V x) := by
  by_contra! hn
  let D := 4 * (m + 1)
  let B₀ := #V / D
  have hp : 0 < D := by unfold D; omega
  have hlo : D * B₀ ≤ #V := Nat.mul_div_le _ _
  have hup : #V < D * (B₀ + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mod_add_div (#V) D
    have hr := Nat.mod_lt (#V) hp
    unfold B₀
    omega
  have ht : 2 * (∑ x ∈ V, #(bad V x)) < #V * (B₀ + 1) := by
    by_contra! he
    apply hn.not_ge
    calc
      #V * #V ≤ #V * (D * (B₀ + 1)) := Nat.mul_le_mul_left _ hup.le
      _ = D * (#V * (B₀ + 1)) := by ring
      _ ≤ D * (2 * (∑ x ∈ V, #(bad V x))) := Nat.mul_le_mul_left _ he
      _ = 8 * (m + 1) * (∑ x ∈ V, #(bad V x)) := by unfold D; ring
  have hs := good_many V B₀ ht
  have hsize' : 4 ^ m + (m + 1) * B₀ < #(good V B₀) := by
    unfold D at hlo
    rw [mul_assoc] at hlo
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #(good V B₀) by omega)
  obtain ⟨S, hS, hA, hC⟩ := select_products (good V B₀) x len R B₀ m hx h₀
    (good_bad V B₀) (fun b hb => hR x (mem_filter.mp hx).1 b (mem_filter.mp hb).1)
    hmul hsize'
  exact (hsmall S hA hC).ne hS

end Ten.Squares

