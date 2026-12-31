import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Positivity
import Reduction.Harmonic
import Reduction.Patterns
import Reduction.Queries
import Reduction.Records
import Reduction.Tails

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

/- Six/MomentPlacement.lean -/
/-!
# Squared masses of the sections in the fourth moment

Paper, lines 401–406 and 423–434.  A placement specifies the position of
each letter of U, so it is an embedding of U into the coordinate set.
The incidence count below sums over all orderings of the letters.
-/

open Finset
open scoped Classical

noncomputable section
namespace Six.MomentPlacement

variable {n q : ℕ}

/-- The image of an injective tuple. -/
def letters (y : Fin q ↪ Fin n) : Finset (Fin n) := univ.map y

@[simp] theorem card_letters (y : Fin q ↪ Fin n) : (letters y).card = q := by
  simp [letters]

/-- Squared norm of the section for a given placement. -/
def a (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n)) (φ : ↥U ↪ Fin q) : ℝ :=
  ∑ y : Fin q ↪ Fin n, if ∀ u : ↥U, y (φ u) = u.val then f y ^ 2 else 0

theorem a_nonneg (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n)) (φ : ↥U ↪ Fin q) :
    0 ≤ a f U φ := by
  unfold a
  exact sum_nonneg fun y _ => by split <;> [exact sq_nonneg _; exact le_rfl]

/-- A tuple containing U determines just one placement. -/
theorem placement_unique (y : Fin q ↪ Fin n) (U : Finset (Fin n)) (h : U ⊆ letters y) :
    ∃! φ : ↥U ↪ Fin q, ∀ u : ↥U, y (φ u) = u.val := by
  have hy : ∀ u : ↥U, ∃ i, y i = u.val := fun u => by
    obtain ⟨i, _, hi⟩ := mem_map.mp (h u.property)
    exact ⟨i, hi⟩
  let p : ↥U → Fin q := fun u => (hy u).choose
  have hp : ∀ u, y (p u) = u.val := fun u => (hy u).choose_spec
  have inj : Function.Injective p := fun u v huv =>
    Subtype.ext ((hp u).symm.trans ((congrArg y huv).trans (hp v)))
  refine ⟨⟨p, inj⟩, hp, ?_⟩
  intro ψ hψ
  exact Function.Embedding.ext (fun u => y.injective ((hψ u).trans (hp u).symm))

theorem sum_placement (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n)) :
    (∑ φ : ↥U ↪ Fin q, a f U φ) = ∑ y with U ⊆ letters y, f y ^ 2 := by
  unfold a
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : U ⊆ letters y
  · obtain ⟨φ, hφ, huniq⟩ := placement_unique y U h
    rw [ite_eq_left h, sum_eq_single_of_mem φ (mem_univ _), ite_eq_left hφ]
    intro ψ _ hψ
    exact ite_eq_right (fun e => hψ (huniq ψ e))
  · rw [ite_eq_right h]
    refine sum_eq_zero fun φ _ => ite_eq_right fun e => h ?_
    intro x hx
    exact mem_map.mpr ⟨φ ⟨x, hx⟩, mem_univ _, e ⟨x, hx⟩⟩

/-- Each tuple contributes once for every s-subset of its allowed letters. -/
theorem placement_count (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, a f U φ) =
      ∑ y, ((A ∩ letters y).card.choose s : ℝ) * f y ^ 2 := by
  simp_rw [sum_placement, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h : (A.powersetCard s).filter (fun U => U ⊆ letters y) =
      (A ∩ letters y).powersetCard s := by
    ext U
    rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_inter_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [← sum_filter, h, sum_const, card_powersetCard, nsmul_eq_mul]

/-- When f vanishes off the allowed alphabet, the first moment is exact. -/
theorem mean_placement (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ)
    (hunit : (∑ y, f y ^ 2) = 1) (hoff : ∀ y, f y ≠ 0 → letters y ⊆ A) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, a f U φ) / (A.card.choose s : ℝ) =
      (q.choose s : ℝ) / (A.card.choose s : ℝ) := by
  rw [placement_count]
  have he : (∑ y, ((A ∩ letters y).card.choose s : ℝ) * f y ^ 2) =
      ∑ y, (q.choose s : ℝ) * f y ^ 2 := by
    refine sum_congr rfl fun y _ => ?_
    by_cases h : f y = 0
    · simp [h]
    · rw [inter_eq_right.mpr (hoff y h), card_letters]
  rw [he, ← mul_sum, hunit, mul_one]

/-- Both placements can be summed without an extra ordering factor. -/
theorem placement_pair_le (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n))
    (hunit : (∑ y, f y ^ 2) ≤ 1) :
    (∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q, a f U φ * a f U ψ) ≤
      ∑ φ : ↥U ↪ Fin q, a f U φ := by
  have h : (∑ ψ : ↥U ↪ Fin q, a f U ψ) ≤ 1 := by
    rw [sum_placement]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun y _ _ => sq_nonneg (f y))).trans hunit
  refine sum_le_sum fun φ _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (a_nonneg f U φ) h

theorem sum_placement_pair (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ)
    (hunit : (∑ y, f y ^ 2) ≤ 1) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q,
      a f U φ * a f U ψ) ≤ (q.choose s : ℝ) := by
  refine (sum_le_sum fun U _ => placement_pair_le f U hunit).trans ?_
  rw [placement_count]
  calc
    _ ≤ ∑ y, (q.choose s : ℝ) * f y ^ 2 := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Nat.cast_le.mpr (Nat.choose_le_choose s
        ((card_le_card inter_subset_right).trans_eq (card_letters y)))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hunit

theorem mean_placement_pair (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ)
    (hunit : (∑ y, f y ^ 2) ≤ 1) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q,
      a f U φ * a f U ψ) / (A.card.choose s : ℝ) ≤
        (q.choose s : ℝ) / (A.card.choose s : ℝ) :=
  div_le_div_of_nonneg_right (sum_placement_pair f A s hunit) (Nat.cast_nonneg _)

/-- Clearing denominators gives an integer inequality even in the degenerate cases. -/
theorem choose_mul_pow_le {F N : ℕ} (h : F ≤ N) (s : ℕ) :
    F.choose s * N ^ s ≤ N.choose s * F ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsub : (F - s) * N ≤ (N - s) * F := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm N F]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s h) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
    calc
      F.choose (s+1) * N ^ (s+1) * (s+1) =
          F.choose s * N ^ s * ((F - s) * N) := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm _ N,
          Nat.mul_right_comm _ (N ^ s), Nat.choose_succ_right_eq]
        ac_rfl
      _ ≤ N.choose s * F ^ s * ((N - s) * F) := Nat.mul_le_mul ih hsub
      _ = N.choose (s+1) * F ^ (s+1) * (s+1) := by
        rw [pow_succ, ← Nat.mul_assoc (N.choose (s+1)), Nat.mul_right_comm _ F,
          Nat.mul_right_comm _ (F ^ s) (s+1), Nat.choose_succ_right_eq]
        ac_rfl

/-- Sampling an s-subset without replacement is bounded by s independent draws. -/
theorem choose_ratio_le_pow {F N : ℕ} (h : F ≤ N) (s : ℕ) :
    (F.choose s : ℝ) / (N.choose s : ℝ) ≤ ((F : ℝ) / N) ^ s := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases hN : s ≤ N
  · have hc : (0 : ℝ) < N.choose s := Nat.cast_pos.mpr (Nat.choose_pos hN)
    have hp : (0 : ℝ) < N := Nat.cast_pos.mpr ((Nat.pos_of_ne_zero hs).trans_le hN)
    rw [div_pow, div_le_div_iff₀ hc (pow_pos hp s), mul_comm ((F : ℝ) ^ s)]
    exact_mod_cast choose_mul_pow_le h s
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hN), Nat.cast_zero, div_zero]
    positivity

end Six.MomentPlacement
end

/- Six/MomentSection.lean -/
/-!
# Free coordinates of a fourth-moment section

Paper, lines 401–407. Numbering the free coordinates gives a section on
d-tuples of the original alphabet, extended by zero where needed. Its
squared norm is the placement mass. The deleted-coordinate marginals
remain zero. We use the formulation of harmonicity in Reduction/Sections.lean.
-/

open Finset
open scoped Classical

noncomputable section
namespace Six.MomentSection

open Six.MomentPlacement

variable {n q d : ℕ} {U : Finset (Fin n)}

/-- Extend the placement by a numbering of all unused coordinates. -/
theorem frame_exists (φ : ↥U ↪ Fin q) (h : U.card + d = q) :
    ∃ e : (↥U ⊕ Fin d) ≃ Fin q, ∀ u, e (.inl u) = φ u := by
  let p : Fin q → Prop := fun i => i ∈ Set.range φ
  let l : ↥U ≃ {i // p i} := Equiv.ofInjective φ φ.injective
  have hc : Fintype.card (Fin d) = Fintype.card {i // ¬p i} := by
    rw [Fintype.card_subtype_compl p, ← Fintype.card_congr l, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_coe]
    omega
  let r := Fintype.equivOfCardEq hc
  exact ⟨(l.sumCongr r).trans (Equiv.sumCompl p), fun _ => rfl⟩

open Babai Babai.Alt

private theorem test_marginal {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y)
    (f : X → ℝ) (b : Y → ℝ) :
    (∑ z, marginal p f z * b z) = ∑ y, f y * b (p y) := Babai.marginal_test p f b

variable (e : (↥U ⊕ Fin d) ≃ Fin q)

/-- The placement and the complementary tuple map. -/
def placement : ↥U ↪ Fin q := Function.Embedding.inl.trans e.toEmbedding

def project (y : Fin q ↪ Fin n) : Fin d ↪ Fin n :=
  (Function.Embedding.inr.trans e.toEmbedding).trans y

def fits (y : Fin q ↪ Fin n) : Prop := ∀ u : ↥U, y (e (.inl u)) = u.val

def restrict (f : (Fin q ↪ Fin n) → ℝ) : (Fin d ↪ Fin n) → ℝ :=
  marginal (project e) (fun y => if fits e y then f y else 0)

/-- A specified injection of the shared letters into a tuple determines
the unique placement of the source letters. -/
theorem placement_unique_of_image (r : ↥U ↪ Fin n) (z : Tuples n q)
    (hr : ∀ x : ↥U, r x ∈ univ.image z) :
    ∃! φ : ↥U ↪ Fin q, ∀ x, z (φ x) = r x := by
  have h : ∀ x, ∃ i, z i = r x := fun x => by
    obtain ⟨i, _, hi⟩ := mem_image.mp (hr x)
    exact ⟨i, hi⟩
  let p : ↥U → Fin q := fun x => (h x).choose
  have hp : ∀ x, z (p x) = r x := fun x => (h x).choose_spec
  have hinj : Function.Injective p := fun x y eq =>
    r.injective ((hp x).symm.trans ((congrArg z eq).trans (hp y)))
  refine ⟨⟨p, hinj⟩, hp, ?_⟩
  intro ψ hψ
  exact Function.Embedding.ext (fun x => z.injective ((hψ x).trans (hp x).symm))

theorem project_inj_of_fits (r : ↥U ↪ Fin n) {z z' : Tuples n q}
    (hz : ∀ x, z (e (.inl x)) = r x) (hz' : ∀ x, z' (e (.inl x)) = r x)
    (heq : project e z = project e z') : z = z' := by
  refine Function.Embedding.ext fun i => ?_
  obtain ⟨u | j, rfl⟩ := e.surjective i
  · exact (hz u).trans (hz' u).symm
  · exact DFunLike.congr_fun heq j

theorem project_inj {y y' : Fin q ↪ Fin n} (hy : fits e y) (hy' : fits e y')
    (heq : project e y = project e y') : y = y' :=
  project_inj_of_fits e (Function.Embedding.subtype _) hy hy' heq

theorem restrict_eval (f : (Fin q ↪ Fin n) → ℝ) (y : Fin q ↪ Fin n) (hy : fits e y) :
    restrict e f (project e y) = f y := by
  unfold restrict Babai.marginal
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp [bit, hy]
  intro y' _ hne
  by_cases hy' : fits e y'
  · have h : project e y' ≠ project e y := fun e' => hne (project_inj e hy' hy e')
    simp [bit, h]
  · simp [hy']

theorem restrict_support (f : (Fin q ↪ Fin n) → ℝ) (z : Fin d ↪ Fin n)
    (hz : restrict e f z ≠ 0) :
    ∃ y : Fin q ↪ Fin n, fits e y ∧ project e y = z ∧ f y ≠ 0 := by
  by_contra h
  apply hz
  unfold restrict Babai.marginal
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : fits e y
  · by_cases hp : project e y = z
    · have hzero : f y = 0 := by
        by_contra hn
        exact h ⟨y, hy, hp, hn⟩
      simp [hzero]
    · simp [bit, hp]
  · simp [hy]

/-- The section vanishes on tuples meeting either U or any previous forbidden set. -/
theorem avoids_restrict (f : (Fin q ↪ Fin n) → ℝ) (P : Finset (Fin n))
    (hoff : ∀ y, f y ≠ 0 → ∀ i, y i ∉ P) (z : Fin d ↪ Fin n)
    (hz : restrict e f z ≠ 0) (j : Fin d) : z j ∉ P ∪ U := by
  obtain ⟨y, hy, rfl, hny⟩ := restrict_support e f z hz
  intro hm
  rcases mem_union.mp hm with h | h
  · exact hoff y hny (e (.inr j)) h
  · have ht : Sum.inl (⟨project e y j, h⟩ : ↥U) = Sum.inr j :=
      e.injective (y.injective (hy ⟨project e y j, h⟩))
    cases ht

theorem energy_restrict (f : (Fin q ↪ Fin n) → ℝ) :
    (∑ z, restrict e f z ^ 2) = a f U (placement e) := by
  simp only [sq]
  change (∑ z, marginal (project e) (fun y => if fits e y then f y else 0) z *
    restrict e f z) = _
  rw [test_marginal]
  unfold a
  refine sum_congr rfl fun y _ => ?_
  by_cases h : fits e y
  · have h' : ∀ u : ↥U, y (placement e u) = u.val := h
    rw [ite_eq_left h, ite_eq_left h', restrict_eval e f y h, sq]
  · have h' : ¬∀ u : ↥U, y (placement e u) = u.val := h
    rw [ite_eq_right h, ite_eq_right h', zero_mul]

/-- Fixing any coordinates and removing one more is a single-coordinate
deletion of the full tuple, followed by a test on the remaining entries. -/
theorem harmonic_restrict (f : (Fin q ↪ Fin n) → ℝ) (hf : Harmonic f) :
    Harmonic (restrict e f) := by
  intro j hj t
  have hc : U.card + d = q := by
    simpa using Fintype.card_congr e
  let r := Fintype.equivFinOfCardEq (α := ↥U ⊕ Fin j)
    (show Fintype.card (↥U ⊕ Fin j) = U.card + j by simp)
  let s : Fin (U.card + j) ↪ Fin q := r.symm.toEmbedding.trans
    (((Function.Embedding.refl ↥U).sumMap t).trans e.toEmbedding)
  have hs := hf (U.card + j) (by omega) s
  funext z
  let b (w : Fin (U.card + j) ↪ Fin n) :=
    (if ∀ u : ↥U, w (r (.inl u)) = u.val then (1 : ℝ) else 0) *
      bit ((Function.Embedding.inr.trans r.toEmbedding).trans w = z)
  have hb (y : Fin q ↪ Fin n) :
      b (face s y) = (if fits e y then (1 : ℝ) else 0) *
        bit (face t (project e y) = z) := by
    have hs₁ (u : ↥U) : s (r (.inl u)) = e (.inl u) := by
      change e (Sum.map id t (r.symm (r (.inl u)))) = _
      rw [r.symm_apply_apply]
      rfl
    have hs₂ : (Function.Embedding.inr.trans r.toEmbedding).trans (face s y) =
        face t (project e y) := by
      refine Function.Embedding.ext fun i => ?_
      change y (e (Sum.map id t (r.symm (r (.inr i))))) = y (e (.inr (t i)))
      rw [r.symm_apply_apply]
      rfl
    unfold b
    rw [hs₂]
    simp only [fits, face, Function.Embedding.trans_apply, hs₁]
    by_cases h : ∀ u : ↥U, y (e (.inl u)) = u.val <;> simp [h]
  have hzero := test_marginal (face s) f b
  rw [hs] at hzero
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, hb] at hzero
  change (∑ w, bit (face t w = z) * restrict e f w) = 0
  simp_rw [mul_comm (bit _)]
  unfold restrict
  rw [test_marginal]
  refine Eq.trans ?_ hzero.symm
  refine sum_congr rfl fun y _ => ?_
  by_cases h : fits e y <;> simp [h]

end Six.MomentSection
end

/- Reduction/ReadPlainHolder.lean -/
/-! The double-cover step of Lemma 10.2 by successive Cauchy–Schwarz.
We keep the injective assignments. At each coordinate two incident
projections suffice, since their images for different values are disjoint. -/
noncomputable section
open Real Finset Classical
namespace Babai.Alt.Reading.Plain

variable {I J G X Y : Type}

/-- Sum over one coordinate. Use the square sums for two factors,
and the pointwise bounds for all the others. -/
private lemma two_factors (T : Finset X) (D : Finset J)
    (v : X → J → ℝ) (w : J → ℝ)
    (hv : ∀ x j, 0 ≤ v x j) (hw : ∀ j, 0 ≤ w j)
    (le : ∀ x j, v x j ≤ w j)
    {a b : J} (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b)
    (A : ∑ x ∈ T, (v x a)^2 ≤ (w a)^2) (B : ∑ x ∈ T, (v x b)^2 ≤ (w b)^2) :
    ∑ x ∈ T, ∏ j ∈ D, v x j ≤ ∏ j ∈ D, w j := by
  have cs : ∑ x ∈ T, v x a * v x b ≤ w a * w b := by
    apply le_of_sq_le_sq _ (mul_nonneg (hw a) (hw b))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq T (fun x => v x a) (fun x => v x b)).trans
      (mul_le_mul A B (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  let R := (D.erase a).erase b
  have split (f : J → ℝ) :
      ∏ j ∈ D, f j = f a * f b * ∏ j ∈ R, f j := by
    rw [← mul_prod_erase _ f ha, ← mul_prod_erase _ f (mem_erase.mpr ⟨ne.symm,hb⟩),
      ← mul_assoc]
  simp_rw [split]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cs
    (prod_nonneg (s:=R) (fun j _ => hw j)))
  rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => hv x j) (fun j _ => le x j))
    (mul_nonneg (hv x a) (hv x b))

private def size (u : Y → ℝ) (p : G → Y) (S : Finset G) :=
  √(∑ y ∈ S.image p, u y ^ 2)

private lemma size_mono (u : Y → ℝ) (p : G → Y) {S T : Finset G} (h : S ⊆ T) :
    size u p S ≤ size u p T :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (image_mono p h)
    (fun _ _ _ => sq_nonneg _))

private lemma size_sq (u : Y → ℝ) (p : G → Y) (S : Finset G) :
    size u p S ^ 2 = ∑ y ∈ S.image p, u y ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- An incident projection determines the chosen coordinate. Thus
each of its values contributes to at most one of the square sums. -/
private lemma disjoint_squares (u : Y → ℝ) (p : G → Y) (z : G → X)
    (S : Finset G) (T : Finset X)
    (same : ∀ x ∈ S, ∀ y ∈ S, p x = p y → z x = z y) :
    ∑ t ∈ T, size u p (S.filter fun x => z x = t) ^ 2 ≤ size u p S ^ 2 := by
  let L := fun t => (S.filter fun x => z x = t).image p
  have dis : Set.PairwiseDisjoint (↑T) L := by
    intro s _ t _ ne
    apply disjoint_left.mpr
    intro e hs ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,eq⟩ := mem_image.mp ht
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact ne (ex.symm.trans ((same x hx y hy eq.symm).trans ey))
  have sub : T.biUnion L ⊆ S.image p := by
    intro y hy
    obtain ⟨t,_,e⟩ := mem_biUnion.mp hy
    exact image_mono p (filter_subset (fun x => z x = t) S) e
  simp_rw [size_sq]
  rw [← sum_biUnion dis]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

/-- Induction on the coordinates which still distinguish the assignments
in S. Each factor pays only for its projected values on the current set. -/
private lemma cover (z : I → G → X) (D : Finset J) (r : J → Finset I)
    (p : J → G → Y) (u : Y → ℝ)
    (h : ∀ i, 2 ≤ ∑ j ∈ D, bit (i ∈ r j))
    (L : Finset I) (S : Finset G)
    (inj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ L, z i x = z i y) → x = y)
    (same : ∀ j ∈ D, ∀ x ∈ S, ∀ y ∈ S, p j x = p j y → ∀ i ∈ r j, z i x = z i y) :
    ∑ x ∈ S, ∏ j ∈ D, |u (p j x)| ≤ ∏ j ∈ D, size u (p j) S := by
  induction L using Finset.induction_on generalizing S with
  | empty =>
    rcases S.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · rw [e,sum_empty]
      exact prod_nonneg (fun _ _ => sqrt_nonneg _)
    have e : S = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (inj y hy x hx (by simp)),
        fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
    simp [e,size,Real.sqrt_sq_eq_abs]
  | @insert i L _ ih =>
    have hits := h i
    rw [bit_sum] at hits
    have many : 1 < (D.filter fun j => i ∈ r j).card := by exact_mod_cast hits
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨hb,ib⟩ := mem_filter.mp hb
    let T := S.image (z i)
    let F (t : X) := S.filter fun x => z i x = t
    have sub (t) : F t ⊆ S := filter_subset _ _
    have step (t) : ∑ x ∈ F t, ∏ j ∈ D, |u (p j x)| ≤ ∏ j ∈ D, size u (p j) (F t) := by
      refine ih (F t) ?_ (fun j hj x hx y hy => same j hj x (sub t hx) y (sub t hy))
      intro x hx y hy eq
      apply inj x (sub t hx) y (sub t hy)
      intro l hl
      rcases mem_insert.mp hl with rfl | e
      · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact eq l e
    have sq (j) (hj : j ∈ D) (ij : i ∈ r j) :
        ∑ t ∈ T, size u (p j) (F t) ^ 2 ≤ size u (p j) S ^ 2 :=
      disjoint_squares u (p j) (z i) S T
        (fun x hx y hy e => same j hj x hx y hy e i ij)
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (z i) hx)
      (fun x => ∏ j ∈ D, |u (p j x)|)]
    refine (sum_le_sum (s:=T) (fun t _ => step t)).trans ?_
    exact two_factors T D (fun t j => size u (p j) (F t)) (fun j => size u (p j) S)
      (fun _ _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
      (fun t j => size_mono u (p j) (sub t)) ha hb ne (sq a ha ia) (sq b hb ib)

open Incidence

variable {n q : ℕ} {u : Tuples n q → ℝ} [Fintype I] [Fintype J]

/-- The double-cover case of the signed sum in Lemma 10.2. -/
theorem regular (a : J → Fin q → I)
    (h : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)) (norm : energy u ≤ 1) :
    |∑ x : I ↪ Fin n, form a u x| ≤ 1 := by
  let p (j : J) (x : I ↪ Fin n) := x ∘ a j
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [form,abs_prod]
  have b := cover (fun i (x : I ↪ Fin n) => x i) univ (letters a) p (padded u)
    h univ univ (fun _ _ _ _ e => Function.Embedding.ext (fun i => e i (mem_univ i)))
    (by
      intro j _ x _ y _ e i hi
      obtain ⟨k,rfl⟩ := (mem_letters a i j).mp hi
      exact congrFun e k)
  refine b.trans (prod_le_one₀ (fun _ _ => sqrt_nonneg _) ?_)
  intro j _
  apply Real.sqrt_le_iff.mpr
  rw [one_pow]
  refine ⟨zero_le_one, le_trans ?_ ((energy_padded u).le.trans norm)⟩
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end Babai.Alt.Reading.Plain
end

/- Reduction/ReadPlainSigned.lean -/
/-! Signed incidence sums by harmonic cancellation and the direct
Hölder bound for variables appearing in at least two factors. -/
noncomputable section
open Finset Classical
namespace Babai.Alt.Reading.Plain
open Deletion
variable {n q : ℕ} {u : Tuples n q → ℝ}
  {I J : Type} [Fintype I] [Fintype J]

/-- Eliminate a variable appearing in just one factor. Each surviving
term identifies it with a different variable and retains the cover. -/
theorem signed (a : J → Fin q → I) (hu : Harmonic u) (norm : energy u ≤ 1)
    (h : Incidence.covers a) :
    |∑ x : I ↪ Fin n, Incidence.form a u x| ≤ ((Fintype.card I).factorial : ℝ) := by
  generalize hd : Fintype.card I = d
  induction d generalizing I with
  | zero =>
    have no := Fintype.card_eq_zero_iff.mp hd
    simpa only [Nat.factorial_zero, Nat.cast_one] using
      Plain.regular a (fun i => isEmptyElim i) norm
  | succ d ih =>
    by_cases good : ∀ i, 2 ≤ ∑ j, bit (i ∈ Incidence.letters a j)
    · exact (Plain.regular a good norm).trans (Nat.one_le_cast.mpr (Nat.factorial_pos _))
    obtain ⟨i, j, hit, uniq⟩ := Incidence.singleton a h good
    have sz : Fintype.card (Rest i) = d := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun x => x = i), hd]
      simp
    rw [Deletion.remove i (Incidence.form a u) (Incidence.cancel a i hu hit uniq), abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have part (r : Rest i) (_ : r ∈ univ) :
        |∑ x : Rest i ↪ Fin n, Incidence.form a u (x ∘ put i id r)| ≤ (d.factorial : ℝ) :=
      ih (fun j => put i id r ∘ a j) (Incidence.collapse a i h r) sz
    refine (sum_le_sum part).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, sz, Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

#print axioms Babai.Alt.Reading.Plain.signed

end Babai.Alt.Reading.Plain
end

/- Reduction/ReadArrow.lean -/
/-! The weight for exposing one arrow counts each new endpoint once.
An old endpoint costs at most one. A fresh loop and a fresh nonloop
consume respectively one and two powers of the weight. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading

theorem arrow_step {n : ℕ} (T : Equiv.Perm (Fin n)) (D : Finset (Fin n)) {w : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1) :
    (∑ x, w ^ ((insert x (insert (T x) D)).card - D.card)) ≤ 2 * (D.card : ℝ) + 2 := by
  have point (x : Fin n) :
      w ^ ((insert x (insert (T x) D)).card - D.card) ≤
        bit (x ∈ D) + bit (T x ∈ D) + w * bit (T x = x) + w^2 := by
    have hlo := mul_nonneg hw (bit_pos (T x = x))
    by_cases hx : x ∈ D
    · rw [bit_yes hx]
      exact (pow_le_one₀ hw hw1).trans
        (((le_add_of_nonneg_right (bit_pos _)).trans (le_add_of_nonneg_right hlo)).trans
          (le_add_of_nonneg_right (sq_nonneg _)))
    rw [bit_no hx, zero_add]
    by_cases ht : T x ∈ D
    · rw [bit_yes ht]
      exact (pow_le_one₀ hw hw1).trans
        ((le_add_of_nonneg_right hlo).trans (le_add_of_nonneg_right (sq_nonneg _)))
    rw [bit_no ht, zero_add]
    by_cases he : T x = x
    · rw [bit_yes he, mul_one, he, insert_eq_of_mem (mem_insert_self _ _),
        card_insert_of_notMem hx, show D.card + 1 - D.card = 1 by omega, pow_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hf : x ∉ insert (T x) D := by simp [hx, Ne.symm he]
    rw [card_insert_of_notMem hf, card_insert_of_notMem ht,
      show D.card + 1 + 1 - D.card = 2 by omega]
    exact le_add_of_nonneg_left hlo
  have old : (∑ x, bit (x ∈ D)) = (D.card : ℝ) := by
    rw [bit_sum, show univ.filter (fun x => x ∈ D) = D by ext; simp]
  refine (sum_le_sum fun x _ => point x).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp T (fun x => bit (x ∈ D)), old, ← mul_sum, bit_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hfix, hn]

end Babai.Alt.Reading
end

/- Reduction/ReadArrows.lean -/
/-! Section 10. Sum over the union of the arrow endpoints. We first
allow arbitrary lists. Injectivity can only decrease the total. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading

variable {n q h : ℕ} {w : ℝ}

private def touched (T : Equiv.Perm (Fin n)) (z : Fin h → Fin n) : Finset (Fin n) :=
  univ.image z ∪ univ.image (T ∘ z)

private lemma touched_cons (T : Equiv.Perm (Fin n)) (D : Finset (Fin n))
    (x : Fin n) (z : Fin h → Fin n) :
    D ∪ touched T (Fin.cons x z) = insert x (insert (T x) D) ∪ touched T z := by
  ext y
  simp only [touched,mem_union,mem_insert,mem_image,mem_univ,true_and,Fin.exists_fin_succ,
    Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
  grind

/-- D contains the endpoints exposed so far. Each remaining arrow
needs room for at most two additional endpoints. -/
private lemma sum_lists (T : Equiv.Perm (Fin n)) (q : ℕ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1)
    (h : ℕ) (D : Finset (Fin n)) (room : D.card + 2*h ≤ 4*q) :
    (∑ z : Fin h → Fin n, w ^ (D ∪ touched T z).card) ≤
      w^D.card * (8*(q:ℝ)+2)^h := by
  induction h generalizing D with
  | zero =>
    have empty (z : Fin 0 → Fin n) : touched T z = ∅ := by
      ext i
      simp [touched]
    simp only [empty,union_empty,Fintype.sum_unique,pow_zero,mul_one,le_refl]
  | succ h ih =>
    let U (x : Fin n) := insert x (insert (T x) D)
    have step : (∑ x, w ^ (U x).card) ≤ w^D.card * (8*(q:ℝ)+2) := by
      have split (x : Fin n) : w ^ (U x).card = w^D.card * w^((U x).card-D.card) := by
        have sub : D ⊆ U x := by
          intro y hy
          exact mem_insert_of_mem (mem_insert_of_mem hy)
        rw [← pow_add,Nat.add_sub_of_le (card_le_card sub)]
      simp_rw [split]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((arrow_step T D hw hw1 hfix hn).trans ?_) (pow_nonneg hw _)
      have dc : (D.card:ℝ) ≤ 4*q := by exact_mod_cast (show D.card ≤ 4*q by omega)
      linarith only [dc]
    rw [Tails.sum_cons]
    calc
      _ ≤ ∑ x, w^(U x).card * (8*(q:ℝ)+2)^h := by
        refine sum_le_sum fun x _ => ?_
        simp_rw [touched_cons]
        refine ih (U x) ?_
        have a := card_insert_le (T x) D
        have b := card_insert_le x (insert (T x) D)
        unfold U
        omega
      _ ≤ _ := by
        rw [← sum_mul,pow_succ' (8*(q:ℝ)+2),← mul_assoc]
        exact mul_le_mul_of_nonneg_right step (by positivity)

/-- The set of labels occurring in the two tuples z and Tz. -/
def arrowLabels (T : Equiv.Perm (Fin n)) (z : Tuples n q) : Finset (Fin n) :=
  univ.image z ∪ univ.image (T • z)

lemma arrowLabels_card (T : Equiv.Perm (Fin n)) (z : Tuples n q) :
    q ≤ (arrowLabels T z).card ∧ (arrowLabels T z).card ≤ 2*q := by
  have size (y : Tuples n q) : (univ.image y).card = q := by
    rw [card_image_of_injective _ y.injective,card_univ,Fintype.card_fin]
  constructor
  · exact (size z).ge.trans (card_le_card subset_union_left)
  · unfold arrowLabels
    refine (card_union_le _ _).trans ?_
    rw [size,size,two_mul]

lemma arrow_pair_card (T : Equiv.Perm (Fin n)) (z z' : Tuples n q) :
    q ≤ (arrowLabels T z ∪ arrowLabels T z').card ∧
      (arrowLabels T z ∪ arrowLabels T z').card ≤ 4*q := by
  have a := arrowLabels_card T z
  have b := arrowLabels_card T z'
  exact ⟨a.1.trans (card_le_card subset_union_left),(card_union_le _ _).trans (by omega)⟩

private lemma sum_tuples (T : Equiv.Perm (Fin n)) (q : ℕ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1) (D : Finset (Fin n)) (room : D.card ≤ 2*q) :
    (∑ z : Tuples n q, w ^ (D ∪ arrowLabels T z).card) ≤
      w^D.card * (8*(q:ℝ)+2)^q := by
  have a := sum_lists T q hw hw1 hfix hn q D (by omega)
  exact (Tails.sum_embedded (f:=fun z : Fin q → Fin n => w^(D ∪ touched T z).card)
    (fun _ => pow_nonneg hw _)).trans a

theorem arrows (T : Equiv.Perm (Fin n)) (q : ℕ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q, w^(arrowLabels T z ∪ arrowLabels T z').card) ≤
      (8*(q:ℝ)+2)^(2*q) := by
  have a := sum_tuples T q hw hw1 hfix hn ∅ (by simp)
  simp only [empty_union,card_empty,pow_zero,one_mul] at a
  refine (sum_le_sum (fun z _ =>
    sum_tuples T q hw hw1 hfix hn (arrowLabels T z) (arrowLabels_card T z).2)).trans ?_
  rw [← sum_mul,two_mul q,pow_add]
  exact mul_le_mul_of_nonneg_right a (by positivity)

/-- The n^(-.99h) sum in the uniform comparison, with h counting distinct
labels across z, Tz, z' and Tz'. -/
theorem weighted_arrows (T : Equiv.Perm (Fin n)) (q : ℕ) (hn : 1 ≤ n)
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      (n:ℝ)^(-(99/100:ℝ)*((arrowLabels T z ∪ arrowLabels T z').card:ℝ))) ≤
      (8*(q:ℝ)+2)^(2*q) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  simp_rw [rpow_mul_natCast np.le]
  refine arrows T q (by positivity) ?_ ?_ ?_
  · exact (rpow_le_rpow_of_exponent_le one (by norm_num : -(99/100:ℝ) ≤ 0)).trans_eq
      (rpow_zero _)
  · refine (mul_le_mul_of_nonneg_left hfix (by positivity)).trans ?_
    rw [← rpow_add np,neg_add_cancel,rpow_zero]
  · rw [sq,← rpow_add np]
    calc
      _ = (n:ℝ)^(-(99/100:ℝ) + -(99/100:ℝ) + 1) := by
        rw [rpow_add np _ (1:ℝ),rpow_one]
      _ ≤ (n:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le one (by norm_num)
      _ = 1 := rpow_zero _

end Babai.Alt.Reading
end

/- Reduction/ReadArrowSigned.lean -/
/-! Lemma 10.2. Number the distinct letters of the four tuples once.
The same numbering works for every relabelling. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading.Arrow
variable {n p q : ℕ} {P : Tuples n p} {u : Tuples n q → ℝ}

/-- Factor the four evaluations through the tuple of distinct arrow
endpoints. The resulting signed sum costs at most the factorial of
the number of endpoints, even if some of the four tuples coincide. -/
theorem signed (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    ∃ (X : Tuples n m) (f : Tuples n m → ℝ),
      |∑ x, f x| ≤ (m.factorial : ℝ) ∧ Avoids P f ∧
      ∀ v : A n, f (v • X) =
        u (v • z) * u (v • (T • z)) * (u (v • z') * u (v • (T • z'))) := by
  let U := arrowLabels T z ∪ arrowLabels T z'
  let Z (j : Bool × Bool) : Tuples n q :=
    if j.1 then (if j.2 then z else T • z) else (if j.2 then z' else T • z')
  have mem (j : Bool × Bool) (k : Fin q) : Z j k ∈ U := by
    rcases j with ⟨a,b⟩
    cases a <;> cases b
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
  have all (x : Fin n) (hx : x ∈ U) : ∃ j k, Z j k = x := by
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨k,_,hk⟩ := mem_image.mp h
        exact ⟨(true,true),k,hk⟩
      obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(true,false),k,hk⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(false,true),k,hk⟩
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact ⟨(false,false),k,hk⟩
  let e := U.equivFin.symm
  let X : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let E (j : Bool × Bool) : Tuples U.card q :=
    ⟨fun k => e.symm ⟨Z j k,mem j k⟩,
      fun _ _ h => (Z j).injective (congrArg Subtype.val (e.symm.injective h))⟩
  have base (j : Bool × Bool) (k : Fin q) : X (E j k) = Z j k :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z j k,mem j k⟩)
  let a := fun j k => E j k
  have cov : Incidence.covers a := by
    intro i
    obtain ⟨j,k,hk⟩ := all (X i) (e i).property
    exact ⟨j,(Incidence.mem_letters _ _ _).mpr ⟨k,X.injective ((base j k).trans hk)⟩⟩
  let f (x : Tuples n U.card) := ∏ j, u (face (E j) x)
  refine ⟨X,f,?_,?_,?_⟩
  · have eq (x : Tuples n U.card) : f x = Incidence.form a u x := by
      unfold f Incidence.form
      apply prod_congr rfl
      intro j _
      exact (padded_at u (face (E j) x)).symm
    simp_rw [eq]
    simpa only [Fintype.card_fin] using Plain.signed a hu norm cov
  · intro x hx i l
    obtain ⟨j,hj⟩ := cov l
    obtain ⟨k,hk⟩ := (Incidence.mem_letters _ _ _).mp hj
    have nz : u (face (E j) x) ≠ 0 := by
      intro bad
      exact hx (prod_eq_zero (mem_univ j) bad)
    rw [← hk]
    exact off _ nz i k
  · intro v
    have move (j : Bool × Bool) : face (E j) (v • X) = v • Z j :=
      congrArg (fun y : Tuples n q => v • y)
        (show face (E j) X = Z j from Function.Embedding.ext (base j))
    unfold f
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,move]
    rfl

end Babai.Alt.Reading.Arrow
end

/- Reduction/ReadArrowUniform.lean -/
/-! Lemma 10.2. A prescribed inverse prefix leaves a uniform injection
into the complementary letters. Work before division by its probability. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading.Arrow

variable {n k p m : ℕ} {C : Finset (A n)} {ν : Law C}

private lemma split_slots (n p m : ℕ) :
    slots n (p+m) = slots n p * slots (n-p) m := by
  unfold slots
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,ih,Nat.sub_sub]
    ring

/-- Off the prefix the signed average is the full sum divided by the
number of injections into the complementary letters. -/
theorem uniform_apart (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (X : Tuples n m) (f : Tuples n m → ℝ)
    (off : Avoids P f) (room : p+m ≤ 2*k) (dis : Apart R X) :
    ν.mean (fun v => bit (v • R = P) * f (v • X)) =
      ν.prob (fun v => v • R = P) * ((∑ x, f x) / slots (n-p) m) := by
  have pin := mix_point (exacts p (by omega)) R P
  rw [slots_card,zero_mul,abs_nonpos_iff,sub_eq_zero] at pin
  erw [joint_test,pin]
  calc
    _ = ∑ x, f x * (slots n (p+m))⁻¹ := by
      apply sum_congr rfl
      intro x _
      by_cases z : f x = 0
      · rw [z,zero_mul,zero_mul]
      have a := prescriptions P R x X (exacts _ room) (off x z) dis
      rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at a
      rw [a]
    _ = _ := by rw [← sum_mul,split_slots,mul_inv,div_eq_mul_inv]; ring

theorem uniform (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0) (big : 4*k ≤ n)
    (P R : Tuples n p) (X : Tuples n m) (f : Tuples n m → ℝ)
    (off : Avoids P f) (room : p+m ≤ 2*k) :
    |ν.mean (fun v => bit (v • R = P) * f (v • X))| ≤
      ν.prob (fun v => v • R = P) * (|∑ x, f x| / slots (n-p) m) := by
  have pos := slots_pos (by omega : m ≤ n-p)
  have nn := ν.prob_nonneg (fun v => v • R = P)
  by_cases dis : Apart R X
  · rw [uniform_apart exacts P R X f off room dis,abs_mul,abs_of_nonneg nn,
      abs_div,abs_of_pos pos]
  have zero (v : A n) : bit (v • R = P) * f (v • X) = 0 := by
    by_cases a : v • R = P
    · have z : f (v • X) = 0 := by
        by_contra nz
        apply dis
        apply Apart.of_smul v
        rw [a]
        exact off _ nz
      rw [z,mul_zero]
    rw [bit_no a,zero_mul]
  rw [ν.congr (fun v _ => zero v),ν.const,abs_zero]
  exact mul_nonneg nn (div_nonneg (abs_nonneg _) pos.le)

end Babai.Alt.Reading.Arrow
end

/- Reduction/ReadArrowPrice.lean -/
/-! Section 10. Numerical estimates for sequential exposure of 2q arrows.
We keep the actual denominator for sampling outside a prescribed prefix. -/
noncomputable section
open Finset Real
namespace Babai.Alt.Reading
variable {n k p h q : ℕ}

/-- Cost of the 2q exposures after the factorial estimate. -/
theorem arrow_price (hn : 1 ≤ n) (hk : 25 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) :
    2 * (4*(q:ℝ))^(4*q) * (8*(q:ℝ)+2)^(2*q) * (n:ℝ)^(-(1/100:ℝ)*q) ≤
      (n:ℝ)^(-(9/1000:ℝ)*q) := by
  let R := (n:ℝ)^(1/1000000:ℝ)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 ≤ R := by unfold R; positivity
  have a : 2 ≤ R := le_trans (by exact_mod_cast (by omega : 2 ≤ k)) small
  have b : 4*(q:ℝ) ≤ R := le_trans (by exact_mod_cast (by omega : 4*q ≤ k)) small
  have c : 8*(q:ℝ)+2 ≤ R := le_trans (by exact_mod_cast (by omega : 8*q+2 ≤ k)) small
  calc
    _ ≤ R * R^(4*q) * R^(2*q) * (n:ℝ)^(-(1/100:ℝ)*q) := by gcongr
    _ = R^(1+4*q+2*q) * (n:ℝ)^(-(1/100:ℝ)*q) := by rw [pow_add,pow_add,pow_one]
    _ ≤ _ := by
      unfold R
      rw [← rpow_mul_natCast np.le,← rpow_add np]
      apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      push_cast
      linarith only [show 1 ≤ (q:ℝ) by exact_mod_cast (by omega : 1 ≤ q)]

/-- Even with p letters already prescribed, losing half of n^h is sufficient.
The same bound applies with p = 0 at the original tuple level. -/
theorem arrow_slots (hn : 1 ≤ n) (hk : 25 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hp : p ≤ k) (hh : h ≤ k) :
    (n:ℝ)^h / 2 ≤ slots (n-p) h := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have kr : 25 ≤ (k:ℝ) := by exact_mod_cast hk
  have cube : (k:ℝ)^3 ≤ n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans ?_
    rw [← rpow_mul_natCast np.le]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  have width : 2*(k:ℝ) ≤ n := by
    nlinarith only [kr,cube,mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith only [kr])
      (sq_nonneg (k:ℝ)),sq_nonneg ((k:ℝ)-1)]
  have keep : 4*(h:ℝ)*k ≤ n := by
    have hr : (h:ℝ) ≤ k := Nat.cast_le.mpr hh
    nlinarith only [cube,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith only [kr]) (sq_nonneg (k:ℝ))]
  let x := ((n:ℝ)-2*k)/n
  have xpos : 0 ≤ x := div_nonneg (sub_nonneg.mpr width) np.le
  have loss : (h:ℝ)*(1-x) ≤ 1/2 := by
    have eq : 1-x = 2*(k:ℝ)/n := by unfold x; field_simp; ring
    rw [eq,← mul_div_assoc,div_le_iff₀ np]
    linarith only [keep]
  have bern := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [xpos]) h
  rw [add_sub_cancel] at bern
  have half : (1:ℝ)/2 ≤ x^h := by linarith only [bern,loss]
  unfold x at half
  rw [div_pow,le_div_iff₀ (by positivity),one_div,inv_mul_eq_div] at half
  have low : (n:ℝ)-2*k ≤ ((n-p+1-h:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ (n-p+1-h)+2*k by omega)
  refine half.trans ((pow_le_pow_left₀ (sub_nonneg.mpr width) low h).trans ?_)
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial (n-p) h

/-- The price of a list (z,Tz,z',Tz') containing h distinct letters. -/
theorem arrow_factor (hn : 1 ≤ n) (hk : 25 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hp : p ≤ k)
    (lo : q ≤ h) (hi : h ≤ 4*q) :
    (h.factorial:ℝ) / slots (n-p) h ≤
      2 * (4*(q:ℝ))^(4*q) * (n:ℝ)^(-(1/100:ℝ)*q) * (n:ℝ)^(-(99/100:ℝ)*h) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have fact : (h.factorial:ℝ) ≤ (4*(q:ℝ))^(4*q) := by
    exact_mod_cast ((Nat.factorial_le hi).trans (Nat.factorial_le_pow _))
  have den := arrow_slots hn hk small hp (show h ≤ k by omega)
  calc
    _ ≤ (h.factorial:ℝ) / ((n:ℝ)^h / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) den
    _ ≤ (4*(q:ℝ))^(4*q) / ((n:ℝ)^h / 2) := div_le_div_of_nonneg_right fact (by positivity)
    _ = 2 * (4*(q:ℝ))^(4*q) * (n:ℝ)^(-(h:ℝ)) := by
      rw [Real.rpow_neg np.le,Real.rpow_natCast,div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      rw [mul_assoc (2 * (4*(q:ℝ))^(4*q)),← rpow_add np]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
          (by linarith only [show (q:ℝ) ≤ h from Nat.cast_le.mpr lo])) (by positivity)

/-- Section 10, the complete numerical bound off the diagonal.
Summing absolute values of *conditional means* suffices after cancellation. -/
theorem arrow_off_diagonal (hn : 1 ≤ n) (hk : 25 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hp : p ≤ k)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      let h := (arrowLabels T z ∪ arrowLabels T z').card
      (h.factorial:ℝ) / slots (n-p) h) ≤ (n:ℝ)^(-(9/1000:ℝ)*q) := by
  have pair (z z' : Tuples n q) :=
    arrow_factor hn hk hq small hp (arrow_pair_card T z z').1 (arrow_pair_card T z z').2
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => pair z z').trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted_arrows T q hn hfix) (by positivity)).trans ?_
  rw [mul_right_comm]
  exact arrow_price hn hk hq small

/-- The constants in the weighted Cauchy--Schwarz step of §10.
The diagonal term is averaged through the reciprocal fibre size. -/
theorem arrow_transfer_price {E : ℝ} (hn : 1 ≤ n) (hk : 200 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (vol : log (slots n k) ≤ E) :
    √(4 * (4 * (exp (-E/2) + (n:ℝ)^(-(9/1000:ℝ)*q)) +
      (n:ℝ)^((q:ℝ) - (125/1000:ℝ)*k))) ≤ (n:ℝ)^(-(3/1000:ℝ)*q) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have kr : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  have qr : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have qk : 25*(q:ℝ) ≤ k := by exact_mod_cast (by omega : 25*q ≤ k)
  have big := small.trans (Real.rpow_le_self_of_one_le one (by norm_num))
  have count : (n:ℝ)^q ≤ slots n k := by
    calc
      _ ≤ (n:ℝ)^(q+1)/2 := by
        rw [pow_succ, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (by linarith only [kr,big]) (by positivity)
      _ ≤ (n:ℝ)^k/2 :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ one (by omega)) (by norm_num)
      _ ≤ _ := by
        simpa only [Nat.sub_zero] using arrow_slots hn (show 25 ≤ k by omega) small
          (Nat.zero_le k) (le_refl k)
  have diagonal : exp (-E/2) ≤ (n:ℝ)^(-(9/1000:ℝ)*q) := by
    have a := (log_le_log (by positivity) count).trans vol
    rw [Real.log_pow] at a
    rw [Real.rpow_def_of_pos np, Real.exp_le_exp]
    linarith only [a, mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (log_nonneg one)]
  have transfer : (n:ℝ)^((q:ℝ) - (125/1000:ℝ)*k) ≤ (n:ℝ)^(-(9/1000:ℝ)*q) :=
    rpow_le_rpow_of_exponent_le one (by linarith only [qr,qk])
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 36 * (n:ℝ)^(-(9/1000:ℝ)*q) := by linarith only [diagonal,transfer]
    _ ≤ (n:ℝ)^(1/1000000:ℝ) * (n:ℝ)^(-(9/1000:ℝ)*q) :=
      mul_le_mul_of_nonneg_right (by linarith only [small,kr]) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add np,← rpow_mul_natCast np.le]
      apply rpow_le_rpow_of_exponent_le one
      push_cast
      linarith only [qr]

end Babai.Alt.Reading
end

/- Reduction/ReadArrowPair.lean -/
/-! §10. Keep the prefix prescription in the expectation, so no division
by the probability of an individual prescription is needed. -/
open Finset
namespace Babai.Alt.Reading.Arrow

variable {n k p q : ℕ} {C : Finset (A n)} {ν : Law C} {u : Tuples n q → ℝ}

/-- Lemma 10.2, multiplied by the probability of the prescribed prefix. -/
theorem factorial_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (u (v • z') * u (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((m.factorial : ℝ) / slots (n-p) m) := by
  obtain ⟨X,f,small,avoids,act⟩ := signed T z z' hu norm off
  have fit := (Nat.add_le_add_left (arrow_pair_card T z z').2 p).trans room
  have bound := uniform exacts big P R X f avoids fit
  simp_rw [act] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right small (by unfold slots; positivity)) (ν.prob_nonneg _))

/-- Off-diagonal estimate in Lemma 10.3 for a single permutation T.
The sum of the terms is bounded only after averaging each signed product. -/
theorem pair (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : p ≤ k) (hq : q = k/25) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
    ν.prob (fun v => v • R = P) * (n:ℝ)^(-(9/1000:ℝ)*q) := by
  let g (z : Tuples n q) (v : A n) := u (v • z) * u (v • (T • z))
  let f (z z' : Tuples n q) (v : A n) := bit (v • R = P) * (g z v * g z' v)
  have expand (v : A n) :
      bit (v • R = P) * (∑ z, g z v)^2 = ∑ z, ∑ z', f z z' v := by
    rw [sq, sum_mul]
    simp only [f, mul_sum]
  have room : p+4*q ≤ 2*k := by omega
  change ν.mean (fun v => bit (v • R = P) * (∑ z, g z v)^2) ≤ _
  simp_rw [expand]
  rw [ν.linear_sum univ (fun z v => ∑ z', f z z' v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (arrow_off_diagonal (by omega : 1 ≤ n) (by omega : 25 ≤ k) hq small hp T hfix)
    (ν.prob_nonneg (fun v => v • R = P)))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [ν.linear_sum univ (f z), mul_sum]
  exact sum_le_sum fun z' _ => (le_abs_self _).trans
    (factorial_bound exacts big room P R hu norm off T z z')

end Babai.Alt.Reading.Arrow

/- Faster/Arrow.lean -/
/-!
# The off-diagonal term of the fourth moment in §6

We use the cancellation and sequential exposure lemmas of the reading
draft. Keeping the actual number of distinct labels in the factorial
bound gives the saving needed for the longer suffix.
-/

open Finset Real
namespace Babai.Alt.Reading.Arrow

variable {n k p h q : ℕ} {C : Finset (A n)} {ν : Law C} {u : Tuples n q → ℝ}

/-- Even with p letters already prescribed, losing half of n^h is sufficient.
The same bound applies with p = 0 at the original tuple level. -/
theorem arrow_slots13 (hn : 1 ≤ n) (hk : 25 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hp : p ≤ k) (hh : h ≤ k) :
    (n:ℝ)^h / 2 ≤ slots (n-p) h := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have kr : 25 ≤ (k:ℝ) := by exact_mod_cast hk
  have cube : (k:ℝ)^3 ≤ n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans ?_
    rw [← rpow_mul_natCast np.le]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  have width : 2*(k:ℝ) ≤ n := by
    nlinarith only [kr,cube,mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith only [kr])
      (sq_nonneg (k:ℝ)),sq_nonneg ((k:ℝ)-1)]
  have keep : 4*(h:ℝ)*k ≤ n := by
    have hr : (h:ℝ) ≤ k := Nat.cast_le.mpr hh
    nlinarith only [cube,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith only [kr]) (sq_nonneg (k:ℝ))]
  let x := ((n:ℝ)-2*k)/n
  have xpos : 0 ≤ x := div_nonneg (sub_nonneg.mpr width) np.le
  have loss : (h:ℝ)*(1-x) ≤ 1/2 := by
    have eq : 1-x = 2*(k:ℝ)/n := by unfold x; field_simp; ring
    rw [eq,← mul_div_assoc,div_le_iff₀ np]
    linarith only [keep]
  have bern := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [xpos]) h
  rw [add_sub_cancel] at bern
  have half : (1:ℝ)/2 ≤ x^h := by linarith only [bern,loss]
  unfold x at half
  rw [div_pow,le_div_iff₀ (by positivity),one_div,inv_mul_eq_div] at half
  have low : (n:ℝ)-2*k ≤ ((n-p+1-h:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ (n-p+1-h)+2*k by omega)
  refine half.trans ((pow_le_pow_left₀ (sub_nonneg.mpr width) low h).trans ?_)
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial (n-p) h

private theorem weighted_arrows13 (T : Equiv.Perm (Fin n)) (q : ℕ) (hn : 1 ≤ n)
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      (n:ℝ)^(-(804/1000:ℝ)*((arrowLabels T z ∪ arrowLabels T z').card:ℝ))) ≤
      (8*(q:ℝ)+2)^(2*q) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  simp_rw [rpow_mul_natCast np.le]
  refine arrows T q (by positivity) ?_ ?_ ?_
  · exact (rpow_le_rpow_of_exponent_le one (by norm_num : -(804/1000:ℝ) ≤ 0)).trans_eq
      (rpow_zero _)
  · refine (mul_le_mul_of_nonneg_left hfix (by positivity)).trans ?_
    rw [← rpow_add np,neg_add_cancel,rpow_zero]
  · rw [sq,← rpow_add np]
    calc
      _ = (n:ℝ)^(-(804/1000:ℝ) + -(804/1000:ℝ) + 1) := by
        rw [rpow_add np _ (1:ℝ),rpow_one]
      _ ≤ (n:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le one (by norm_num)
      _ = 1 := rpow_zero _

/-- If there are h distinct letters, the factorial costs at most n^(2h/1000). -/
private theorem factor13 (hn : 1 ≤ n) (hk : 10000 ≤ k)
    (hq : q = (146*k + 999)/1000) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hp : p ≤ k)
    (lo : q ≤ h) (hi : h ≤ 4*q) :
    (h.factorial:ℝ) / slots (n-p) h ≤
      2 * (n:ℝ)^(-(194/1000:ℝ)*q) * (n:ℝ)^(-(804/1000:ℝ)*h) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : h ≤ k := by omega
  have fact : (h.factorial:ℝ) ≤ ((n:ℝ)^(2/1000:ℝ))^h := by
    have base : (h.factorial:ℝ) ≤ (h:ℝ)^h := by exact_mod_cast Nat.factorial_le_pow h
    exact base.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr hh).trans small) h)
  have den := arrow_slots13 hn (by omega : 25 ≤ k) small hp hh
  calc
    _ ≤ (h.factorial:ℝ) / ((n:ℝ)^h / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) den
    _ ≤ ((n:ℝ)^(2/1000:ℝ))^h / ((n:ℝ)^h / 2) :=
      div_le_div_of_nonneg_right fact (by positivity)
    _ = 2 * ((n:ℝ)^(2/1000:ℝ))^h * (n:ℝ)^(-(h:ℝ)) := by
      rw [Real.rpow_neg np.le,Real.rpow_natCast,div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← rpow_mul_natCast np.le,
        ← rpow_add np,← rpow_add np]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
          (by linarith only [show (q:ℝ) ≤ h from Nat.cast_le.mpr lo])) (by norm_num)

/-- The 2q exposures cost at most n^(44q/10000). -/
private theorem off_diagonal13 (hn : 1 ≤ n) (hk : 10000 ≤ k)
    (hq : q = (146*k + 999)/1000) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hp : p ≤ k)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      let h := (arrowLabels T z ∪ arrowLabels T z').card
      (h.factorial:ℝ) / slots (n-p) h) ≤ 2 * (n:ℝ)^(-(1896/10000:ℝ)*q) := by
  have point (z z' : Tuples n q) :=
    factor13 hn hk hq small hp (arrow_pair_card T z z').1 (arrow_pair_card T z z').2
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => point z z').trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted_arrows13 T q hn hfix) (by positivity)).trans ?_
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have two : 2 ≤ (n:ℝ)^(22/10000-2/1000:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
    rw [← rpow_mul_natCast np.le, show ((22/10000-2/1000:ℝ)*(↑(10:ℕ):ℝ)) = 2/1000 by norm_num]
    exact le_trans (by norm_num; exact_mod_cast (by omega : 1024 ≤ k)) small
  have bound : 8*(q:ℝ)+2 ≤ (n:ℝ)^(22/10000:ℝ) := by
    refine (le_trans (by exact_mod_cast (by omega : 8*q+2 ≤ 2*k) : 8*(q:ℝ)+2 ≤ 2*k)
      (mul_le_mul two small (by positivity) (by positivity))).trans_eq ?_
    rw [← rpow_add np, sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound (2*q))
    (by positivity)).trans_eq ?_
  rw [mul_assoc (2:ℝ),← rpow_mul_natCast np.le,← rpow_add np]
  apply congrArg (fun t : ℝ => 2 * (n:ℝ)^t)
  push_cast
  ring

/-- The conditional off-diagonal estimate, multiplied by the probability
of the prefix prescription. -/
theorem pair13 (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 10000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : p ≤ k) (hq : q = (146*k + 999)/1000) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
    ν.prob (fun v => v • R = P) * (2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) := by
  let g (z : Tuples n q) (v : A n) := u (v • z) * u (v • (T • z))
  let f (z z' : Tuples n q) (v : A n) := bit (v • R = P) * (g z v * g z' v)
  have expand (v : A n) :
      bit (v • R = P) * (∑ z, g z v)^2 = ∑ z, ∑ z', f z z' v := by
    rw [sq, sum_mul]
    simp only [f, mul_sum]
  have room : p+4*q ≤ 2*k := by omega
  change ν.mean (fun v => bit (v • R = P) * (∑ z, g z v)^2) ≤ _
  simp_rw [expand]
  rw [ν.linear_sum univ (fun z v => ∑ z', f z z' v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (off_diagonal13 (by omega : 1 ≤ n) hk hq small hp T hfix)
    (ν.prob_nonneg (fun v => v • R = P)))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [ν.linear_sum univ (f z), mul_sum]
  exact sum_le_sum fun z' _ => (le_abs_self _).trans
    (factorial_bound exacts big room P R hu norm off T z z')

end Babai.Alt.Reading.Arrow

/- Six/MomentArrow.lean -/
/-!
# Exposing the remaining arrows after the common fixed letters have been removed

Paper, lines 391–424. This variant of `Reduction.ReadArrows` avoids indexing equality
patterns. A fresh moving endpoint has weight n^(-1/2), a fresh fixed endpoint has
weight n^(-.677). No fixed endpoint can be shared by the two remaining tuples.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
namespace Six.MomentArrow

variable {n q h p : ℕ} (T : Equiv.Perm (Fin n))

def loops (D : Finset (Fin n)) := D.filter (fun x => T x = x)

def cost (D : Finset (Fin n)) : ℝ :=
  -(D.card : ℝ) / 2 - (177/1000 : ℝ) * (loops T D).card

def weight (D : Finset (Fin n)) : ℝ := (n : ℝ) ^ cost T D

lemma weight_nn (D : Finset (Fin n)) : 0 ≤ weight T D :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma cost_anti {D D' : Finset (Fin n)} (sub : D ⊆ D') :
    cost T D' ≤ cost T D := by
  have sub' : loops T D ⊆ loops T D' := filter_subset_filter _ sub
  unfold cost
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub')]

lemma step (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (D : Finset (Fin n)) :
    (∑ x, weight T (insert x (insert (T x) D))) ≤ weight T D * (2 * D.card + 2) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  let U (x : Fin n) := insert x (insert (T x) D)
  let b (x : Fin n) := (n:ℝ) ^ (cost T (U x) - cost T D)
  let w := (n:ℝ) ^ (-(677/1000:ℝ))
  have point (x : Fin n) :
      b x ≤ bit (x ∈ D) + bit (T x ∈ D) + w * bit (T x = x) + (n:ℝ)⁻¹ := by
    have hlo := mul_nonneg (show 0 ≤ w by unfold w; positivity) (bit_pos (T x = x))
    have sub : D ⊆ U x := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    have bound (a : ℝ) (le : cost T (U x) - cost T D ≤ a) :
        b x ≤ (n:ℝ)^a := rpow_le_rpow_of_exponent_le one le
    have low : b x ≤ 1 := (bound 0 (sub_nonpos.mpr (cost_anti T sub))).trans_eq (rpow_zero _)
    by_cases hx : x ∈ D
    · rw [bit_yes hx]
      exact low.trans (((le_add_of_nonneg_right (bit_pos _)).trans
        (le_add_of_nonneg_right hlo)).trans (le_add_of_nonneg_right (by positivity)))
    rw [bit_no hx, zero_add]
    by_cases ht : T x ∈ D
    · rw [bit_yes ht]
      exact low.trans ((le_add_of_nonneg_right hlo).trans (le_add_of_nonneg_right (by positivity)))
    rw [bit_no ht, zero_add]
    by_cases he : T x = x
    · rw [bit_yes he, mul_one]
      refine (bound (-(677/1000:ℝ)) ?_).trans (le_add_of_nonneg_right (by positivity))
      have eq : U x = insert x D := by simp [U, he]
      have hf : loops T (U x) = insert x (loops T D) := by
        simp [eq,loops,filter_insert,he]
      have hm : x ∉ loops T D := fun h => hx (mem_filter.mp h).1
      unfold cost
      rw [hf,eq,card_insert_of_notMem hm,card_insert_of_notMem hx]
      push_cast
      linarith
    have hf : x ∉ insert (T x) D := by simp [hx, Ne.symm he]
    refine (bound (-1) ?_).trans ((rpow_neg_one _).le.trans (le_add_of_nonneg_left hlo))
    have sub' : loops T D ⊆ loops T (U x) := filter_subset_filter _ sub
    have eq : (U x).card = D.card + 1 + 1 := by
      rw [show U x = insert x (insert (T x) D) from rfl,card_insert_of_notMem hf,
        card_insert_of_notMem ht]
    unfold cost
    rw [eq]
    push_cast
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub')]
  have split (x : Fin n) : weight T (U x) = weight T D * b x := by
    unfold weight b
    rw [← rpow_add np, add_sub_cancel]
  have old : (∑ x, bit (x ∈ D)) = (D.card : ℝ) := by
    rw [bit_sum, show univ.filter (fun x => x ∈ D) = D by ext; simp]
  have fixed : w * ((loops T univ).card:ℝ) ≤ 1 := by
    unfold w
    refine (mul_le_mul_of_nonneg_left hfix (by positivity)).trans_eq ?_
    rw [← rpow_add np,neg_add_cancel,rpow_zero]
  change (∑ x, weight T (U x)) ≤ _
  simp_rw [split]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => point x).trans ?_) (weight_nn T D)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    Equiv.sum_comp T (fun x => bit (x ∈ D)),old,← mul_sum,bit_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ np.ne']
  unfold loops at fixed
  linarith only [fixed]


private def touched (z : Fin h → Fin n) : Finset (Fin n) :=
  univ.image z ∪ univ.image (T ∘ z)

private lemma touched_cons (D : Finset (Fin n)) (x : Fin n) (z : Fin h → Fin n) :
    D ∪ touched T (Fin.cons x z) = insert x (insert (T x) D) ∪ touched T z := by
  ext y
  simp only [touched,mem_union,mem_insert,mem_image,mem_univ,true_and,Fin.exists_fin_succ,
    Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
  grind

private lemma lists (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (h : ℕ) (D : Finset (Fin n)) (room : D.card + 2*h ≤ 4*q) :
    (∑ z : Fin h → Fin n, weight T (D ∪ touched T z)) ≤
      weight T D * (8*(q:ℝ)+2)^h := by
  induction h generalizing D with
  | zero =>
    have empty (z : Fin 0 → Fin n) : touched T z = ∅ := by ext i; simp [touched]
    simp only [empty,union_empty,Fintype.sum_unique,pow_zero,mul_one,le_refl]
  | succ h ih =>
    let U (x : Fin n) := insert x (insert (T x) D)
    have more : (∑ x, weight T (U x)) ≤ weight T D * (8*(q:ℝ)+2) := by
      refine (step T hn hfix D).trans (mul_le_mul_of_nonneg_left ?_ (weight_nn T D))
      have dc : (D.card:ℝ) ≤ 4*q := by exact_mod_cast (show D.card ≤ 4*q by omega)
      linarith only [dc]
    rw [Tails.sum_cons]
    calc
      _ ≤ ∑ x, weight T (U x) * (8*(q:ℝ)+2)^h := by
        refine sum_le_sum fun x _ => ?_
        simp_rw [touched_cons]
        refine ih (U x) ?_
        have a := card_insert_le (T x) D
        have b := card_insert_le x (insert (T x) D)
        unfold U
        omega
      _ ≤ _ := by
        rw [← sum_mul,pow_succ' (8*(q:ℝ)+2),← mul_assoc]
        exact mul_le_mul_of_nonneg_right more (by positivity)

private lemma tuples (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (D : Finset (Fin n)) (room : D.card ≤ 2*q) :
    (∑ z : Tuples n q, weight T (D ∪ arrowLabels T z)) ≤
      weight T D * (8*(q:ℝ)+2)^q :=
  (Tails.sum_embedded (f:=fun z : Fin q → Fin n => weight T (D ∪ touched T z))
    (fun _ => weight_nn T _)).trans (lists T hn hfix q D (by omega))

theorem weighted (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      weight T (arrowLabels T z ∪ arrowLabels T z')) ≤ (8*(q:ℝ)+2)^(2*q) := by
  have a := tuples T (q:=q) hn hfix ∅ (by simp)
  have empty : weight T ∅ = 1 := by simp [weight,cost,loops]
  simp only [empty_union,empty,one_mul] at a
  refine (sum_le_sum (fun z _ =>
    tuples T hn hfix (arrowLabels T z) (arrowLabels_card T z).2)).trans ?_
  rw [← sum_mul,two_mul q,pow_add]
  exact mul_le_mul_of_nonneg_right a (by positivity)

/-- A common source has to be a non-loop. Count it at most twice. -/
theorem fresh_card (z z' : Tuples n q)
    (fresh : ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x) :
    let D := arrowLabels T z ∪ arrowLabels T z'
    2*q + (loops T D).card ≤ 2*D.card := by
  intro D
  have sub : univ.image z ∪ univ.image z' ⊆ D := union_subset_union
    subset_union_left subset_union_left
  have sub' : univ.image z ∩ univ.image z' ⊆ D.filter (fun x => ¬ T x = x) := by
    intro x hx
    exact mem_filter.mpr ⟨sub (mem_union_left _ (mem_inter.mp hx).1),fresh x hx⟩
  have a := card_le_card sub
  have b := card_le_card sub'
  have c := card_filter_add_card_filter_not (s:=D) (fun x => T x = x)
  have e := card_union_add_card_inter (univ.image z) (univ.image z')
  rw [card_image_of_injective _ z.injective,card_image_of_injective _ z'.injective,
    card_univ,Fintype.card_fin] at e
  unfold loops
  omega

/-- The finite size conditions used for the fourth moment. -/
structure Scale (n p q : ℕ) : Prop where
  hn : 1 ≤ n
  large : 10 ≤ (n:ℝ)^(1/100:ℝ)
  prefixSize : (p:ℝ) ≤ 2 * (n:ℝ)^(87/10000:ℝ)
  length : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)

lemma slot_bound (size : Scale n p q) (hh : h ≤ 4*q) :
    (n:ℝ)^h / 2 ≤ slots (n-p) h := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr size.hn
  have np := zero_lt_one.trans_le one
  let x := (n:ℝ)^(87/10000:ℝ)
  have hx : 1 ≤ x := one_le_rpow one (by norm_num)
  have hl : (h:ℝ) ≤ 4 * x := by
    have : (h:ℝ) ≤ 4*q := by exact_mod_cast hh
    linarith only [this,size.length]
  have hp : (p:ℝ) ≤ 2 * x := size.prefixSize
  have big : (100:ℝ) * x ^ 2 ≤ n := by
    refine (mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ ((n:ℝ)^(1/100:ℝ))^2 by
      nlinarith only [size.large, sq_nonneg ((n:ℝ)^(1/100:ℝ)-10)]) (sq_nonneg x)).trans ?_
    unfold x
    rw [sq,sq,← rpow_add np,← rpow_add np,← rpow_add np]
    exact rpow_le_self_of_one_le one (by norm_num)
  have width : 6*x ≤ (n:ℝ) := by nlinarith
  have keep : 12*(h:ℝ)*x ≤ n := by nlinarith only [big,hx,hl,sq_nonneg x]

  let v := ((n:ℝ)-6*x)/n
  have vpos : 0 ≤ v := div_nonneg (sub_nonneg.mpr width) np.le
  have loss : (h:ℝ)*(1-v) ≤ 1/2 := by
    have eq : 1-v = 6*x/n := by unfold v; field_simp; ring
    rw [eq,← mul_div_assoc,div_le_iff₀ np]
    linarith only [keep]
  have bern := one_add_mul_le_pow (show -2 ≤ v-1 by linarith only [vpos]) h
  rw [add_sub_cancel] at bern
  have half : (1:ℝ)/2 ≤ v^h := by linarith only [bern,loss]
  unfold v at half
  rw [div_pow,le_div_iff₀ (by positivity),one_div,inv_mul_eq_div] at half
  have low : (n:ℝ)-6*x ≤ ((n-p+1-h:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    have hn : n ≤ (n-p+1-h)+(p+h) := by omega
    have hn' : (n:ℝ) ≤ ↑(n-p+1-h) + ((p:ℝ)+h) := by exact_mod_cast hn
    linarith only [hn',hp,hl]
  refine half.trans ((pow_le_pow_left₀ (sub_nonneg.mpr width) low h).trans ?_)
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial (n-p) h


lemma exposure_size (size : Scale n p q) :
    8*(q:ℝ)+2 ≤ (n:ℝ)^(187/10000:ℝ) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have hx : 1 ≤ (n:ℝ)^(87/10000:ℝ) := one_le_rpow (Nat.one_le_cast.mpr size.hn) (by norm_num)
  have bound := mul_le_mul_of_nonneg_right size.large (zero_le_one.trans hx)
  rw [← rpow_add np, show (1/100 + 87/10000:ℝ) = 187/10000 by norm_num] at bound
  linarith only [size.length,bound,hx]

def price (p : ℕ) (z z' : Tuples n q) :=
  let m := (arrowLabels T z ∪ arrowLabels T z').card
  (m.factorial : ℝ) / slots (n-p) m

lemma factor (size : Scale n p q) (z z' : Tuples n q)
    (fresh : ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x) :
    price T p z z' ≤ 2 * (n:ℝ)^(-(48/100:ℝ)*q) *
      weight T (arrowLabels T z ∪ arrowLabels T z') := by
  let D := arrowLabels T z ∪ arrowLabels T z'
  let m := D.card
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have hi : m ≤ 4*q := (arrow_pair_card T z z').2
  have hm : (m:ℝ) ≤ 4*q := by exact_mod_cast hi
  have base : (m:ℝ) ≤ (n:ℝ)^(187/10000:ℝ) := by
    linarith only [hm,exposure_size size,Nat.cast_nonneg (α:=ℝ) q]
  have fact : (m.factorial:ℝ) ≤ ((n:ℝ)^(187/10000:ℝ))^m :=
    le_trans (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial:ℝ) ≤ (m:ℝ)^m)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) base m)
  have den := slot_bound size hi
  have ef : 2*(q:ℝ) + (loops T D).card ≤ 2*(m:ℝ) := by exact_mod_cast fresh_card T z z' fresh
  calc
    _ ≤ (m.factorial:ℝ) / ((n:ℝ)^m / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) den
    _ ≤ ((n:ℝ)^(187/10000:ℝ))^m / ((n:ℝ)^m / 2) :=
      div_le_div_of_nonneg_right fact (by positivity)
    _ = 2 * ((n:ℝ)^(187/10000:ℝ))^m * (n:ℝ)^(-(m:ℝ)) := by
      rw [Real.rpow_neg np.le,Real.rpow_natCast,div_div_eq_mul_div]
      ring
    _ ≤ 2 * (n:ℝ)^(-(48/100:ℝ)*q) * weight T D := by
      unfold weight
      rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← rpow_mul_natCast np.le,
        ← rpow_add np,← rpow_add np]
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr size.hn) ?_) (by norm_num)
      change _ ≤ _ + (-(m:ℝ)/2 - (177/1000:ℝ)*(loops T D).card)
      linarith only [ef,Nat.cast_nonneg (α:=ℝ) (loops T D).card,Nat.cast_nonneg (α:=ℝ) m]

open scoped Classical in
/-- Summing the signed-product prices of the remaining two tuples. -/
theorem sum_price (size : Scale n p q)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      if ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x then price T p z z' else 0) ≤
      (n:ℝ)^(-(43/100:ℝ)*q) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr size.hn
  by_cases hq : q = 0
  · subst q
    have empty (z : Tuples n 0) : arrowLabels T z = ∅ := by simp [arrowLabels]
    simp [price,empty,slots]
  have point (z z' : Tuples n q) :
      (if ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x then price T p z z' else 0) ≤
        2 * (n:ℝ)^(-(48/100:ℝ)*q) * weight T (arrowLabels T z ∪ arrowLabels T z') := by
    split
    · exact factor T size _ _ (by assumption)
    · exact mul_nonneg (by positivity) (weight_nn T _)
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => point z z').trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted T size.hn hfix) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (exposure_size size) (2*q)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ)^(1/100:ℝ) by linarith only [size.large])
      (by positivity)) (by positivity)).trans ?_
  rw [← rpow_add np,← rpow_mul_natCast np.le,← rpow_add np]
  apply rpow_le_rpow_of_exponent_le one
  push_cast
  linarith only [show (1:ℝ) ≤ q by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq]

end Six.MomentArrow
end

/- Six/MomentRefine.lean -/
/-!
# Counting only the deletions of singleton letters

Paper lines 1066–1086 and 2502–2505. We use the mixed double-cover estimate
and deletion proof of Six.MomentSigned, tracking a fixed subset of letters
which already occur in two factors. They survive every contraction.
The proof below includes the local norm and cancellation lemmas so it can be
used directly in place of the factorial argument.
-/
noncomputable section
open Real Finset Classical Babai Babai.Alt
namespace Six.MomentRefine

variable {I J G X Y : Type}

/-- Sum over one coordinate. Use the square sums for two factors,
and the pointwise bounds for all the others. -/
private lemma two_factors (T : Finset X) (D : Finset J)
    (v : X → J → ℝ) (w : J → ℝ)
    (hv : ∀ x j, 0 ≤ v x j) (hw : ∀ j, 0 ≤ w j)
    (le : ∀ x j, v x j ≤ w j)
    {a b : J} (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b)
    (A : ∑ x ∈ T, (v x a)^2 ≤ (w a)^2) (B : ∑ x ∈ T, (v x b)^2 ≤ (w b)^2) :
    ∑ x ∈ T, ∏ j ∈ D, v x j ≤ ∏ j ∈ D, w j := by
  have cs : ∑ x ∈ T, v x a * v x b ≤ w a * w b := by
    apply le_of_sq_le_sq _ (mul_nonneg (hw a) (hw b))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq T (fun x => v x a) (fun x => v x b)).trans
      (mul_le_mul A B (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  let R := (D.erase a).erase b
  have split (f : J → ℝ) :
      ∏ j ∈ D, f j = f a * f b * ∏ j ∈ R, f j := by
    rw [← mul_prod_erase _ f ha, ← mul_prod_erase _ f (mem_erase.mpr ⟨ne.symm,hb⟩),
      ← mul_assoc]
  simp_rw [split]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cs
    (prod_nonneg (s:=R) (fun j _ => hw j)))
  rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => hv x j) (fun j _ => le x j))
    (mul_nonneg (hv x a) (hv x b))

private def size (u : Y → ℝ) (p : G → Y) (S : Finset G) :=
  √(∑ y ∈ S.image p, u y ^ 2)

private lemma size_mono (u : Y → ℝ) (p : G → Y) {S T : Finset G} (h : S ⊆ T) :
    size u p S ≤ size u p T :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (image_mono p h)
    (fun _ _ _ => sq_nonneg _))

private lemma size_sq (u : Y → ℝ) (p : G → Y) (S : Finset G) :
    size u p S ^ 2 = ∑ y ∈ S.image p, u y ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- An incident projection determines the chosen coordinate. Thus
each of its values contributes to at most one of the square sums. -/
private lemma disjoint_squares (u : Y → ℝ) (p : G → Y) (z : G → X)
    (S : Finset G) (T : Finset X)
    (same : ∀ x ∈ S, ∀ y ∈ S, p x = p y → z x = z y) :
    ∑ t ∈ T, size u p (S.filter fun x => z x = t) ^ 2 ≤ size u p S ^ 2 := by
  let L := fun t => (S.filter fun x => z x = t).image p
  have dis : Set.PairwiseDisjoint (↑T) L := by
    intro s _ t _ ne
    apply disjoint_left.mpr
    intro e hs ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,eq⟩ := mem_image.mp ht
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact ne (ex.symm.trans ((same x hx y hy eq.symm).trans ey))
  have sub : T.biUnion L ⊆ S.image p := by
    intro y hy
    obtain ⟨t,_,e⟩ := mem_biUnion.mp hy
    exact image_mono p (filter_subset (fun x => z x = t) S) e
  simp_rw [size_sq]
  rw [← sum_biUnion dis]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

/-- Induction on the coordinates which still distinguish the assignments
in S. Each factor pays only for its projected values on the current set. -/
private lemma cover (z : I → G → X) (D : Finset J) (r : J → Finset I)
    (p : J → G → Y) (u : J → Y → ℝ)
    (h : ∀ i, 2 ≤ ∑ j ∈ D, bit (i ∈ r j))
    (L : Finset I) (S : Finset G)
    (inj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ L, z i x = z i y) → x = y)
    (same : ∀ j ∈ D, ∀ x ∈ S, ∀ y ∈ S, p j x = p j y → ∀ i ∈ r j, z i x = z i y) :
    ∑ x ∈ S, ∏ j ∈ D, |u j (p j x)| ≤ ∏ j ∈ D, size (u j) (p j) S := by
  induction L using Finset.induction_on generalizing S with
  | empty =>
    rcases S.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · rw [e,sum_empty]
      exact prod_nonneg (fun _ _ => sqrt_nonneg _)
    have e : S = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (inj y hy x hx (by simp)),
        fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
    simp [e,size,Real.sqrt_sq_eq_abs]
  | @insert i L _ ih =>
    have hits := h i
    rw [bit_sum] at hits
    have many : 1 < (D.filter fun j => i ∈ r j).card := by exact_mod_cast hits
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨hb,ib⟩ := mem_filter.mp hb
    let T := S.image (z i)
    let F (t : X) := S.filter fun x => z i x = t
    have sub (t) : F t ⊆ S := filter_subset _ _
    have step (t) : ∑ x ∈ F t, ∏ j ∈ D, |u j (p j x)| ≤ ∏ j ∈ D, size (u j) (p j) (F t) := by
      refine ih (F t) ?_ (fun j hj x hx y hy => same j hj x (sub t hx) y (sub t hy))
      intro x hx y hy eq
      apply inj x (sub t hx) y (sub t hy)
      intro l hl
      rcases mem_insert.mp hl with rfl | e
      · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact eq l e
    have sq (j) (hj : j ∈ D) (ij : i ∈ r j) :
        ∑ t ∈ T, size (u j) (p j) (F t) ^ 2 ≤ size (u j) (p j) S ^ 2 :=
      disjoint_squares (u j) (p j) (z i) S T
        (fun x hx y hy e => same j hj x hx y hy e i ij)
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (z i) hx)
      (fun x => ∏ j ∈ D, |u j (p j x)|)]
    refine (sum_le_sum (s:=T) (fun t _ => step t)).trans ?_
    exact two_factors T D (fun t j => size (u j) (p j) (F t)) (fun j => size (u j) (p j) S)
      (fun _ _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
      (fun t j => size_mono (u j) (p j) (sub t)) ha hb ne (sq a ha ia) (sq b hb ib)

open Incidence Deletion

variable {n q : ℕ} [Fintype I] [Fintype J]

private def integrand (a : J → Fin q → I) (u : J → Tuples n q → ℝ) (x : I → Fin n) :=
  ∏ j, padded (u j) (x ∘ a j)

private theorem regular (a : J → Fin q → I) (u : J → Tuples n q → ℝ)
    (h : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)) :
    |∑ x : I ↪ Fin n, integrand a u x| ≤ ∏ j, √(energy (u j)) := by
  let p (j : J) (x : I ↪ Fin n) := x ∘ a j
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [integrand,abs_prod]
  have b := cover (fun i (x : I ↪ Fin n) => x i) univ (letters a) p (fun j => padded (u j))
    h univ univ (fun _ _ _ _ e => Function.Embedding.ext (fun i => e i (mem_univ i)))
    (by
      intro j _ x _ y _ e i hi
      obtain ⟨k,rfl⟩ := (mem_letters a i j).mp hi
      exact congrFun e k)
  refine b.trans (prod_le_prod₀ (fun _ _ => sqrt_nonneg _) ?_)
  intro j _
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (energy_padded (u j)).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [Fintype I] in
private lemma cancel (a : J → Fin q → I) (i : I) (u : J → Tuples n q → ℝ)
    (hu : ∀ j, Harmonic (u j)) {j : J} (hit : i ∈ letters a j)
    (unique : ∀ k, k ≠ j → i ∉ letters a k) (x : Rest i ↪ Fin n) :
    ∑ y, integrand a u (put i x y) = 0 := by
  obtain ⟨k,hk⟩ := (mem_letters _ _ _).mp hit
  have z : ∑ y, padded (u j) (put i x y ∘ a j) = 0 := by
    by_cases inj : Function.Injective (a j)
    · apply (hu j).vary k
      · intro y
        simp [hk]
      intro y t l hl
      have he : a j l ≠ i := by rw [← hk];exact inj.ne hl
      simp [put_other he]
    exact sum_eq_zero fun _ _ => padded_bad _ _
      (fun e => inj (Function.Injective.of_comp e))
  let f (y : Fin n) (l : J) := padded (u l) (put i x y ∘ a l)
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp
  | inr h =>
    obtain ⟨d⟩ := h
    have e (y : Fin n) : integrand a u (put i x y) = f y j * ∏ l ∈ univ.erase j, f d l := by
      change ∏ l, f y l = _
      rw [← mul_prod_erase _ (f y) (mem_univ j)]
      congr 1
      apply prod_congr rfl
      intro l hl
      apply congrArg (padded (u l))
      funext t
      have he : a l t ≠ i := fun eq => unique _ (mem_erase.mp hl).1
        ((mem_letters _ _ _).mpr ⟨_,eq⟩)
      simp [put_other he]
    simp_rw [e,← sum_mul]
    rw [show ∑ y, f y j = 0 from z,zero_mul]



omit [Fintype I] [Fintype J] in
def Double (a : J → Fin q → I) (i : I) : Prop :=
  ∃ j k, j ≠ k ∧ i ∈ letters a j ∧ i ∈ letters a k

omit [Fintype I] [Fintype J] in
lemma keep_double (a : J → Fin q → I) (i : I) (t r : Rest i) (h : Double a t.val) :
    Double (fun j => put i id r ∘ a j) t := by
  obtain ⟨j,k,ne,hj,hk⟩ := h
  have retain (l) (hl : t.val ∈ letters a l) :
      t ∈ letters (fun j => put i id r ∘ a j) l := by
    obtain ⟨b,hb⟩ := (mem_letters _ _ _).mp hl
    exact (mem_letters _ _ _).mpr ⟨b,by simp only [Function.comp_apply,hb,put_rest,id]⟩
  exact ⟨j,k,ne,retain j hj,retain k hk⟩

theorem signed [Fintype G] (a : J → Fin q → I) (u : J → Tuples n q → ℝ)
    (hu : ∀ j, Harmonic (u j)) (h : Incidence.covers a)
    (e : G ↪ I) (he : ∀ t, Double a (e t))
    {K : ℝ} (hk : 1 ≤ K) (hI : (Fintype.card I:ℝ) ≤ K) :
    |∑ x : I ↪ Fin n, ∏ j, padded (u j) (x ∘ a j)| ≤
      K^(Fintype.card I - Fintype.card G) * ∏ j, √(energy (u j)) := by
  change |∑ x : I ↪ Fin n, integrand a u x| ≤ _
  have pos : 0 ≤ ∏ j, √(energy (u j)) := prod_nonneg (fun _ _ => sqrt_nonneg _)
  generalize hd : Fintype.card I = d at hI ⊢
  induction d generalizing I with
  | zero =>
    have no := Fintype.card_eq_zero_iff.mp hd
    simpa only [Nat.zero_sub,pow_zero,one_mul] using
      regular a u (fun i => isEmptyElim i)
  | succ d ih =>
    by_cases good : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)
    · exact (regular a u good).trans (le_mul_of_one_le_left pos (one_le_pow₀ hk))
    obtain ⟨i,j,hit,uniq⟩ := Incidence.singleton a h good
    have sz : Fintype.card (Rest i) = d := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun x => x = i),hd]
      simp
    have ne (t : G) : e t ≠ i := by
      intro bad
      obtain ⟨b,c,nb,hb,hc⟩ := he t
      rw [bad] at hb hc
      exact nb ((by_contra fun hn => uniq b hn hb : b = j).trans
        (by_contra fun hn => uniq c hn hc : c = j).symm)
    let e' : G ↪ Rest i := ⟨fun t => ⟨e t,ne t⟩,
      fun _ _ heq => e.injective (congrArg Subtype.val heq)⟩
    have small : Fintype.card G ≤ d := (Fintype.card_le_of_injective e' e'.injective).trans_eq sz
    have hd' : (d:ℝ) ≤ K := (Nat.cast_le.mpr (Nat.le_succ d)).trans hI
    rw [Deletion.remove i (integrand a u) (cancel a i u hu hit uniq),abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have part (r : Rest i) (_ : r ∈ univ) :
        |∑ x : Rest i ↪ Fin n, integrand a u (x ∘ put i id r)| ≤
          K^(d-Fintype.card G) * ∏ j, √(energy (u j)) :=
      ih (fun j => put i id r ∘ a j) (Incidence.collapse a i h r) e'
        (fun t => keep_double a i (e' t) r (he t)) sz hd'
    refine (sum_le_sum part).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,sz,
      show d+1-Fintype.card G = d-Fintype.card G + 1 by omega,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right hd' (mul_nonneg (pow_nonneg (zero_le_one.trans hk) _) pos)

end Six.MomentRefine
end
