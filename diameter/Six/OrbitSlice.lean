import Six.OrbitRoots
import Mathlib.Data.Fin.Tuple.Embedding

/-! The second candidate moment, paper.tex lines 957–966. Split on the
occupied letters of the first path. A second path can be stopped at its
first visit to the occupied set or at its terminal loop. -/

noncomputable section
open Equiv Finset Classical
namespace Six.OrbitSlice
open OrbitFreshPath OrbitExpose OrbitRoots NestChain

variable {n j : ℕ} {h : Perm (Fin n)} {g g' : Pair n} {x y : Fin n}
  {S : Finset (Fin n)}

def Ends (h : Perm (Fin n)) (g : Pair n) : List Letter → Fin n → Finset (Fin n) → Prop
  | [], x, _ => (g.1⁻¹ * h * g.1) x = x
  | l :: w, x, S =>
    let y := act (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) l x
    y ∈ S ∨ (y ≠ x ∧ y ∉ S ∧ Ends h g w y (insert x S))

def slice (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (S : Finset (Fin n)) (g : Pair n) :=
  goodRaw h g j x ∧ usedRaw h g j x = S

private theorem ends_of_steps (w : List Letter) (P : Fin (w.length+1) ↪ Fin n)
    (step : ∀ i : Fin w.length,
      act (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) (w.get i) (P i.castSucc) = P i.succ)
    (last : (g.1⁻¹ * h * g.1) (P (Fin.last w.length)) = P (Fin.last w.length))
    (S : Finset (Fin n)) : Ends h g w (P 0) S := by
  induction w generalizing S with
  | nil => exact last
  | cons a w ih =>
    let i : Fin (a :: w).length := ⟨0, by simp⟩
    have he : act (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) a (P 0) = P i.succ := step i
    simp only [Ends, he]
    by_cases hs : P i.succ ∈ S
    · exact Or.inl hs
    refine Or.inr ⟨?_, hs, ?_⟩
    · intro e
      have bad : 1 = (0 : ℕ) := congrArg Fin.val (P.injective e)
      omega
    · exact ih (Fin.Embedding.tail P) (fun k => step k.succ) last (insert (P 0) S)

/-- Every second candidate outside the first path passes the stopped test. -/
theorem ends (hy : goodRaw h g j y) (_hys : y ∉ S) :
    (g.1⁻¹ * h * g.1) y = y ∧ Ends h g (expand j false) y S := by
  obtain ⟨P, rfl, hp⟩ := hy
  exact ⟨hp.start, ends_of_steps _ P hp.step hp.finish S⟩

theorem stable (h₁ : ∀ z ∈ S, g.1 z = g'.1 z) (h₂ : ∀ z ∈ S, g.2 z = g'.2 z)
    (hs : slice h j x S g) : slice h j x S g' := by
  obtain ⟨⟨P,h0,hp⟩,hu⟩ := hs
  rw [usedRaw_eq h g j x h0 hp] at hu
  have hm (i) : P i ∈ S := hu ▸ mem_image_of_mem P (mem_univ i)
  have hp' := Path.transfer (g := g) (g' := g') hp (fun i => h₁ _ (hm i)) (fun i => h₂ _ (hm i))
  exact ⟨⟨P,h0,hp'⟩,(usedRaw_eq h g' j x h0 hp').trans hu⟩

theorem card (hs : slice h j x S g) : S.card = (expand j false).length + 1 := by
  obtain ⟨⟨P,h0,hp⟩,hu⟩ := hs
  rw [← hu, usedRaw_eq h g j x h0 hp, card_image_of_injective _ P.injective,
    card_univ, Fintype.card_fin]

/-- Sum an event over the fibres of any observed finite datum. -/
theorem split_by {I : Type*} [Fintype I] (E : Pair n → Prop) (read : Pair n → I) :
    uniform E = ∑ i, uniform (fun g => E g ∧ read g = i) := by
  unfold uniform OrbitCount.event
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro g _
  rw [sum_eq_single_of_mem (read g) (mem_univ _)]
  · simp
  · intro i _ hi
    exact ite_eq_right fun h => hi h.2.symm

theorem uniform_mono {E F : Pair n → Prop} (he : ∀ g, E g → F g) :
    uniform E ≤ uniform F := by
  unfold uniform OrbitCount.event
  apply sum_le_sum
  intro g _
  by_cases hg : E g
  · rw [ite_eq_left hg, ite_eq_left (he g hg)]
  · rw [ite_eq_right hg]
    split <;> positivity

theorem join (h : Perm (Fin n)) (j : ℕ) (x y : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ S : Finset (Fin n), S.card = (expand j false).length+1 → y ∉ S →
      uniform (fun g => slice h j x S g ∧ (g.1⁻¹ * h * g.1) y = y ∧
        Ends h g (expand j false) y S) ≤ C * uniform (slice h j x S)) :
    uniform (exterior h j x y) ≤ C * uniform (root h j x) := by
  let read (g : Pair n) := usedRaw h g j x
  rw [split_by (exterior h j x y) read, split_by (root h j x) read, mul_sum]
  refine sum_le_sum fun R _ => ?_
  change uniform (fun g => exterior h j x y g ∧ read g = R) ≤ C * uniform (slice h j x R)
  by_cases hs : ∃ g, exterior h j x y g ∧ read g = R
  · obtain ⟨g,⟨hx,hy,hout⟩,hr⟩ := hs
    have hR : slice h j x R g := ⟨hx,hr⟩
    have hyR : y ∉ R := hr ▸ hout
    apply le_trans _ (bound R (card hR) hyR)
    exact uniform_mono fun g' t => ⟨⟨t.1.1,t.2⟩,ends t.1.2.1 hyR⟩
  · have h0 : uniform (fun g => exterior h j x y g ∧ read g = R) = 0 := by
      unfold uniform OrbitCount.event
      exact sum_eq_zero fun g _ => ite_eq_right fun he => hs ⟨g,he⟩
    rw [h0]
    apply mul_nonneg hC
    unfold uniform OrbitCount.event
    exact sum_nonneg fun _ _ => by split <;> positivity

end Six.OrbitSlice
