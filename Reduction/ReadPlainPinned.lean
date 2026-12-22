import Reduction.ReadPlainSupport
import Reduction.ReadPlainArena
import Reduction.ReadPlainPins
import Reduction.ReadPlainAmplify

/-! Section 3. All tests use a single set of pins. The original ball
provides a collision on these pins, before any larger radius is used. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
open Classical

variable {n k a : ℕ} {S : Finset (Perms n)} {R r : ℝ}
  {T D W : Finset (Fin n)} {ν : Law (ball S r)}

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
        Plain.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    ∃ g ∈ ball S (2*R), g ≠ 1 ∧ Plain.Pins g T ∧ 4*(moved g).card ≤ n ∧
      (Plain.Preserved S R T W → moved g ⊆ W) := by
  obtain ⟨D,hD,e⟩ := Plain.Amplify.exclude_log hn hk ht ha q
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
        Plain.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) :
    Level S ((n:ℝ)^32*r) (start n) := by
  obtain ⟨g,hg,ne,_,u,_⟩ := small_word_of_pools_log (by linarith only [hn.L])
    hk ht ha (zero_le_one.trans hR) small cost room rich q
  exact Plain.boot_small hn (by linarith only [hR,hr]) (hl.restrict (by omega))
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
        Plain.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) : False := by
  obtain ⟨g,hg,ne,_,u,_⟩ := small_word_of_pools_log hn hk ht ha hR small cost room rich q
  exact (far g hg ne).not_ge u

/-- The same argument in the existing logarithmic bootstrap interface. -/
theorem impossible_of_pools (h : Plain.Arena S R r k ν) (ha : a ≤ 2*k)
    (small : 10*W.card ≤ n) (cost : (T.card:ℝ) ≤ 10^36*log (n:ℝ))
    (q : ∀ x ∉ W, ∀ y ∉ W, x ≠ y →
      (Slot.flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
        Plain.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) : False := by
  obtain ⟨D,hD,e⟩ := Plain.Amplify.exclude h.toLarge (by have := h.low; omega) h.top ha q
  have price := pinned_price h.toLarge.plus cost hD (by norm_num) h.rich
  obtain ⟨g,hg,ne,_,u,_⟩ :=
    pinned_collision (NeZero.pos n) (zero_le_one.trans h.base) price small e
  exact (h.far g hg ne).not_ge u

/-- For the variance test there are no earlier pins or exceptional letters. -/
theorem impossible_of_pools_empty (h : Plain.Arena S R r k ν) (ha : a ≤ 2*k)
    (q : ∀ x y, x ≠ y →
      (Slot.flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
        Plain.Edge S R (univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y)
        ≤ exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2)) : False := by
  refine impossible_of_pools (W:=∅) (T:=∅) h ha (by simp) ?_ ?_
  · simp only [card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) h.toLarge.plus.le
  intro x _ y _ hxy
  simpa only [empty_union] using q x y hxy

#print axioms finish_of_pools_log
#print axioms impossible_of_pools_log
#print axioms impossible_of_pools
#print axioms impossible_of_pools_empty

end Babai.Alt.Reading.Plain
end
