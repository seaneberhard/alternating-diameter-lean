import Six.MomentPlacement
import Reduction.Records
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum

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
