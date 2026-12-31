import Reduction.Windows

/-!
# Initial transport tools

The definitions for fixed sets and conditional sampling, closure of
short orbits, and elementary circle estimates from the earlier proof.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical Equiv
variable {n k : ℕ} {S : Finset (A n)}
  {r R ε L u v : ℝ} {T U V W : Finset (Fin n)} {g₀ w₀ : A n}

def Preserved (S : Finset (A n)) (R : ℝ) (T W : Finset (Fin n)) :=
  ∀ w ∈ ball S (2*R), Pins w T → ∀ x ∈ W, w.val x ∈ W

namespace Pair
lemma right_shift (v : Sym n) (F : Sym n → ℝ) :
    (randomPerm n).mean (fun σ => F (σ*v)) = (randomPerm n).mean F :=
  flat_shift (Equiv.mulRight v) (Equiv.mulRight v).injective _

lemma swap_fixed {x y : Fin n} (hx : x ∉ T) (hy : y ∉ T) (σ : Sym n) :
    ∀ i ∈ T, (σ * swap x y) i = σ i := by
  intro i hi
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by rintro rfl;contradiction)
    (by rintro rfl;contradiction)]

def Reads (T : Finset (Fin n)) {X : Type} (F : Sym n → X) :=
  ∀ σ τ, (∀ i ∈ T, σ i = τ i) → F σ = F τ
lemma pin_inverse {w : A n} (pin : Pins w T) : Pins w⁻¹ T :=
  fun i e => w.val.symm_apply_eq.mpr (pin i e).symm

lemma permutes {w : A n} (h : ∀ i ∈ W, w.val i ∈ W) : W.image w.val = W :=
  eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (card_image_of_injective W w.val.injective).ge

end Pair

namespace Build
lemma stable_more (p : Preserved S R T U) (s : T ⊆ V) : Preserved S R V U :=
  fun w c h => p w c (fun i hi => h i (s hi))

structure Tracks (S : Finset (A n)) (R : ℝ) (T : Finset (Fin n)) (w : A n) : Prop where
  pins : Pins w T
  keeps : ∀ X, Preserved S R T X → ∀ x ∈ X, w.val x ∈ X

lemma Tracks.step (p : Tracks S R T g₀) (m : w₀ ∈ ball S (2*R))
    (h : Pins w₀ T) : Tracks S R T (w₀*g₀) := by
  refine ⟨?_,fun X q x hx => q w₀ m h _ (p.keeps X q x hx)⟩
  intro x hx
  change w₀.val (g₀.val x) = x
  rw [p.pins _ hx,h _ hx]

def From (S : Finset (A n)) (R r : ℝ) (T U V : Finset (Fin n)) :=
  ∀ y ∈ V, ∃ x ∈ U, ∃ w ∈ ball S r, Tracks S R T w ∧ w.val x = y

lemma From.mono (h : From S R r T U V) (e : r ≤ s) : From S R s T U V := by
  intro y hy
  obtain ⟨x,hx,w,m,t,d⟩ := h y hy
  exact ⟨x,hx,w,ball_mono e m,t,d⟩

lemma From.extend (hr : 0 ≤ R) (a : U ⊆ V) (h : From S R (k*(2*R)) T U V)
    (c : ¬Preserved S R T V) :
    ∃ D : Finset (Fin n), U ⊆ D ∧ V.card < D.card ∧
      From S R ((k+1:ℕ)*(2*R)) T U D := by
  unfold Preserved at c
  push Not at c
  obtain ⟨w,m,l,y,o,u⟩ := c
  refine ⟨insert (w.val y) V,a.trans (subset_insert _ _),by rw [card_insert_of_notMem u];omega,?_⟩
  intro z hz
  rw [Nat.cast_succ,add_mul,one_mul,add_comm]
  rcases mem_insert.mp hz with rfl|r
  · obtain ⟨x,hx,g,b,t,d⟩ := h _ o
    exact ⟨x,hx,w*g,mem_ball_mul (by positivity) (by positivity) m b,t.step m l,
      congrArg w.val d⟩
  exact h.mono (le_add_of_nonneg_left (by positivity)) _ r

lemma From.close {k : ℕ} {V : Finset (Fin n)} (hr : 0 ≤ R) (c : k ≤ V.card) (e : k ≤ n) (a : U ⊆ V)
    (h : From S R (k*(2*R)) T U V) :
    ∃ D, U ⊆ D ∧ Preserved S R T D ∧ From S R ((n:ℝ)*(2*R)) T U D := by
  by_cases q : Preserved S R T V
  · exact ⟨V,a,q,h.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (by positivity))⟩
  obtain ⟨D,d,g,b⟩ := h.extend hr a q
  have z : D.card ≤ n := by simpa using card_le_univ D
  exact From.close (k:=k+1) hr (by omega) (by omega) d b
termination_by n-k

def mask (T : Finset (Fin n)) (σ : Sym n) := bit (∀ i ∈ T, σ i = i)

lemma mask_query (T : Finset (Fin n)) : Queries T (mask T) := by
  intro σ τ e
  apply congrArg bit
  exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [e i hi])

lemma mask_pos (T : Finset (Fin n)) : 0 < (randomPerm n).mean (mask T) := by
  have q : 0 < (Fintype.card (Sym n):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine lt_of_lt_of_le (inv_pos.mpr q) ?_
  rw [←flat_point (1 : Sym n)]
  exact Law.mono _ (fun _ _ => bit_mono fun e i _ => by rw [e];rfl)

lemma ratio_approx {a b c e x : ℝ} (u : |a-c| ≤ e*c) (v : |b-c| ≤ e*c)
    (p : 0 ≤ c) (d : 10*e ≤ x) (m : x ≤ 1) (y : 0 ≤ x) :
    a ≤ (1+x)*b := by
  have l := (abs_le.mp v).1
  have t := mul_le_mul_of_nonneg_right d p
  have w : c ≤ 2*b := by linarith only [l,t,mul_le_of_le_one_left p m,p]
  linarith only [(abs_le.mp u).2,l,t,mul_le_mul_of_nonneg_left w y,mul_nonneg y p]

end Build
end Babai.Alt.Slot
end
