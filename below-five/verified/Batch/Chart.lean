import Batch.Ledger
import Vacancy.Consequence
import Merge.Find

/-!
# Actions on blocks and the displacement ball

A key for each block is one of its points. Pinning the key keeps the
block invariant. A longer list of at most e points forces pointwise
fixation. In all uses, the ambient action on blocks is only assumed
inside K.
-/
open Finset Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law
open scoped Classical
noncomputable section
namespace Pinned
variable {n e : ℕ} {α : Type} {d : Gauge (A n)} {t : ℝ}
  {B : α → Set (Fin n)} {K : Subgroup (A n)} {f : K →* Perm α}
  {W : Set (A n)} {X Y : Finset (Fin n)} {x y : α} {g : A n}

structure Chart (B : α → Set (Fin n)) (K : Subgroup (A n)) (f : K →* Perm α) (e : ℕ) where
  key : α → Fin n
  within : ∀ a, key a ∈ B a
  separate : ∀ a b, a ≠ b → Disjoint (B a) (B b)
  correct : ∀ u : K, ∀ a, sends B u.val a (f u a)
  localBasis : ∀ a, ∃ T : Finset (Fin n), T.card ≤ e ∧ ∀ u ∈ K, fixes u T → fixes u (B a)

theorem moves_sub (sub : X ⊆ Y) : moves d t Y ⊆ moves d t X :=
  fun _ h => ⟨h.1,fun a ha => h.2 a (sub ha)⟩

namespace Chart
variable (C : Chart B K f e)
include C

theorem same {a b : α} {z : Fin n} (i : z ∈ B a) (j : z ∈ B b) : a=b :=
  Classical.byContradiction fun ne => Set.disjoint_left.mp (C.separate _ _ ne) i j

theorem unique (u : K) (h : sends B u.val x y) : f u x=y :=
  C.same ((C.correct u x _).mp (C.within x)) ((h _).mp (C.within x))

theorem act (sub : W ⊆ K) : action B W := by
  intro u hu x
  have t := (Subgroup.closure_le K).mpr sub hu
  exact ⟨_,C.correct ⟨u,t⟩ x⟩

theorem keys (u : K) (Z : Finset α) (h : fixes u.val (Z.image C.key)) :
    JoinActions.Fixes f u Z := by
  intro x hx
  have mem := (C.correct u x _).mp (C.within x)
  rw [h _ (mem_image_of_mem _ hx)] at mem
  exact C.same mem (C.within x)

theorem lock (Z : Finset α) :
    ∃ T : Finset (Fin n), T.card ≤ Z.card*e ∧ ∀ u ∈ K, fixes u T → fixes u (letters B Z) := by
  choose p size valid using C.localBasis
  refine ⟨Z.biUnion p,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s:=Z) fun i _ => size i)
  · intro u hu fix z hz
    obtain ⟨a,ha,b⟩ := hz
    exact valid a u hu (fun x hx => fix _ (mem_biUnion.mpr ⟨a,ha,hx⟩)) z b

end Chart

theorem lower_bound {v : ℝ} (small : v ≤ t) : moves d v X ⊆ moves d t X :=
  fun _ h => ⟨h.1.trans small,h.2⟩

#print axioms Chart.lock
end Pinned
end
