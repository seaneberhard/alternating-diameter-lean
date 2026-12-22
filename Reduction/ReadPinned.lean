import Reduction.ReadSupport
import Reduction.Startup
import Reduction.ReadAmplify

/-! Section 3. All tests use a single set of pins. The original ball
provides a collision on these pins, before any larger radius is used. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical

variable {n k a : ℕ} {S : Finset (A n)} {R r : ℝ}
  {T D W : Finset (Fin n)} {ν : Law (ball S r)}

/-- If no pinned edge joins different letters outside W, a word fixing all
pins can only move a letter in W or a letter it sends into W. -/
lemma pinned_support {g : A n} (hg : g ∈ ball S (2*R)) (hfix : Slot.Pins g (T ∪ D))
    (exclude : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬ Slot.Edge S R (T ∪ D) x y) :
    moved g ⊆ W ∪ W.image g.val.symm := by
  intro x hx
  by_cases hw : x ∈ W
  · exact mem_union_left _ hw
  have hy : g.val x ∈ W := by
    by_contra h
    exact exclude x hw _ h (Equiv.Perm.mem_support.mp hx).symm ⟨g,hg,hfix,rfl⟩
  exact mem_union_right _ (mem_image.mpr ⟨_,hy,g.val.symm_apply_apply _⟩)

/-- In the paper W is a union of components for the original pins T.
Adding the common pool pins D preserves it, also for the inverse word. -/
lemma pinned_support_subset {g : A n} (hg : g ∈ ball S (2*R))
    (hfix : Slot.Pins g (T ∪ D)) (stable : Slot.Preserved S R T W)
    (exclude : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬ Slot.Edge S R (T ∪ D) x y) :
    moved g ⊆ W := by
  have inv : Slot.Pins g⁻¹ T := by
    intro x hx
    change g.val.symm x = x
    exact (congrArg g.val.symm (hfix x (mem_union_left _ hx))).symm.trans
      (g.val.symm_apply_apply x)
  intro x hx
  rcases mem_union.mp (pinned_support hg hfix exclude hx) with h | h
  · exact h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact stable g⁻¹ (mem_ball_inv hg) inv y hy

/-- The collision is obtained by comparing the restrictions of elements
of B_R to T ∪ D. Even without invariance the support has size at most
twice the exceptional set, enough for the small support lemma. -/
theorem pinned_collision (hn : 0 < n) (hR : 0 ≤ R)
    (price : ((T ∪ D).card:ℝ) * log (n:ℝ) < volume S R)
    (small : 10*W.card ≤ n)
    (exclude : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬ Slot.Edge S R (T ∪ D) x y) :
    ∃ g ∈ ball S (2*R), g ≠ 1 ∧ Slot.Pins g (T ∪ D) ∧
      4*(moved g).card ≤ n ∧ (Slot.Preserved S R T W → moved g ⊆ W) := by
  obtain ⟨g,hg,ne,hfix⟩ := nontrivial_fixer (P:=T ∪ D) hn hR rfl price
  refine ⟨g,hg,ne,hfix,?_,fun stable => pinned_support_subset hg hfix stable exclude⟩
  have h := (card_le_card (pinned_support hg hfix exclude)).trans (card_union_le _ _)
  have u : (W.image g.val.symm).card ≤ W.card := card_image_le
  omega

/-- The two collections may overlap or contain repeated labels.
The coefficient in the volume hypothesis need only exceed the sum of
the two coefficients for the numbers of pins. -/
lemma pinned_price {A₀ C₀ C : ℝ} (hl : 0 < log (n:ℝ))
    (cost : (T.card:ℝ) ≤ C₀ * log (n:ℝ)) (extra : (D.card:ℝ) ≤ C * log (n:ℝ))
    (room : C₀ + C < A₀) (rich : A₀ * log (n:ℝ)^2 ≤ volume S R) :
    ((T ∪ D).card:ℝ) * log (n:ℝ) < volume S R := by
  have sz : ((T ∪ D).card:ℝ) ≤ (C₀+C)*log (n:ℝ) := by
    refine (Nat.cast_le.mpr (card_union_le T D)).trans ?_
    rw [Nat.cast_add,add_mul]
    exact add_le_add cost extra
  calc
    _ ≤ (C₀+C)*log (n:ℝ)*log (n:ℝ) := mul_le_mul_of_nonneg_right sz hl.le
    _ = (C₀+C)*log (n:ℝ)^2 := by ring
    _ < A₀ * log (n:ℝ)^2 := mul_lt_mul_of_pos_right room (pow_pos hl _)
    _ ≤ _ := rich

variable [NeZero n]

/-- Use the four-column pools at any logarithmic level k ≤ C log n.
The bounds concern each pair separately. The word below fixes all the
old pins and the same additional pins for every pair. -/
theorem small_word_of_pools_log {A₀ C₀ C : ℝ}
    (hn : 100 ≤ log (n:ℝ)) (hk : 100 ≤ k) (ht : (k:ℝ) ≤ C * log (n:ℝ))
    (ha : a ≤ 2*k) (hR : 0 ≤ R) (small : 10*W.card ≤ n)
    (cost : (T.card:ℝ) ≤ C₀ * log (n:ℝ))
    (room : C₀ + (168*C+80) < A₀) (rich : A₀ * log (n:ℝ)^2 ≤ volume S R)
    (q : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (Slot.flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
        Slot.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    ∃ g ∈ ball S (2*R), g ≠ 1 ∧ Slot.Pins g T ∧ 4*(moved g).card ≤ n ∧
      (Slot.Preserved S R T W → moved g ⊆ W) := by
  obtain ⟨D,hD,e⟩ := Amplify.exclude_log hn hk ht ha q
  have price := pinned_price (by linarith only [hn]) cost hD room rich
  obtain ⟨g,hg,ne,hfix,u,v⟩ := pinned_collision (NeZero.pos n) hR price small e
  exact ⟨g,hg,ne,fun x hx => hfix x (mem_union_left _ hx),u,v⟩

/-- Direct exit when a short small-support word was not excluded in
advance. The only enlargement here is the small-support lemma. -/
theorem finish_of_pools_log {A₀ C₀ C : ℝ}
    (hn : Large n) (hk : 100 ≤ k) (ht : (k:ℝ) ≤ C * log (n:ℝ))
    (ha : a ≤ 2*k) (hR : 1 ≤ R) (hr : 2*R ≤ r) (hl : Level S r k)
    (small : 10*W.card ≤ n) (cost : (T.card:ℝ) ≤ C₀ * log (n:ℝ))
    (room : C₀ + (168*C+80) < A₀) (rich : A₀ * log (n:ℝ)^2 ≤ volume S R)
    (q : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (Slot.flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
        Slot.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    Level S ((n:ℝ)^32*r) (start n) := by
  obtain ⟨g,hg,ne,_,u,_⟩ := small_word_of_pools_log (by linarith only [hn.L])
    hk ht ha (zero_le_one.trans hR) small cost room rich q
  exact Reading.boot_small hn (by linarith only [hR,hr]) (hl.restrict (by omega))
    (ball_mono hr hg) ne u

/-- Deterministic contradiction in the opening argument with a
variable logarithmic pin budget. -/
theorem impossible_of_pools_log {A₀ C₀ C : ℝ}
    (hn : 100 ≤ log (n:ℝ)) (hk : 100 ≤ k) (ht : (k:ℝ) ≤ C * log (n:ℝ))
    (ha : a ≤ 2*k) (hR : 0 ≤ R)
    (far : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card)
    (small : 10*W.card ≤ n) (cost : (T.card:ℝ) ≤ C₀ * log (n:ℝ))
    (room : C₀ + (168*C+80) < A₀) (rich : A₀ * log (n:ℝ)^2 ≤ volume S R)
    (q : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (Slot.flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
        Slot.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) : False := by
  obtain ⟨g,hg,ne,_,u,_⟩ := small_word_of_pools_log hn hk ht ha hR small cost room rich q
  exact (far g hg ne).not_ge u

/-- The same argument in the existing logarithmic bootstrap interface. -/
theorem impossible_of_pools (h : Slot.Arena S R r k ν) (ha : a ≤ 2*k)
    (small : 10*W.card ≤ n) (cost : (T.card:ℝ) ≤ 10^36*log (n:ℝ))
    (q : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (Slot.flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
        Slot.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) : False := by
  obtain ⟨D,hD,e⟩ := Amplify.exclude h.toLarge (by have := h.low; omega) h.top ha q
  have price := pinned_price h.toLarge.plus cost hD (by norm_num) h.rich
  obtain ⟨g,hg,ne,_,u,_⟩ :=
    pinned_collision (NeZero.pos n) (zero_le_one.trans h.base) price small e
  exact (h.far g hg ne).not_ge u

/-- For the variance test there are no earlier pins or exceptional letters. -/
theorem impossible_of_pools_empty (h : Slot.Arena S R r k ν) (ha : a ≤ 2*k)
    (q : ∀ x y, x ≠ y →
      (Slot.flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
        Slot.Edge S R (univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) : False := by
  refine impossible_of_pools (W:=∅) (T:=∅) h ha (by simp) ?_ ?_
  · simp only [card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) h.toLarge.plus.le
  intro x _ y _ hxy
  simpa only [empty_union] using q x y hxy

end Babai.Alt.Reading
end
