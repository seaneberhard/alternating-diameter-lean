import Batch.Chart

/-!
# The vacancy bound for metric balls on blocks

Every two points in a child ball can be joined at twice its radius.
The corresponding group element fixes all old and new pins. Pinning
one representative per block therefore implements the vacancy rule.
-/
open Finset Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law
open scoped Classical
noncomputable section
namespace Pinned
variable {n e h i r : ℕ} {α : Type} [Fintype α] {d : Gauge (A n)} {t : ℝ}
  {B : α → Set (Fin n)} {K : Subgroup (A n)} {f : K →* Perm α}
  {X : Finset (Fin n)} {P T : Finset α} {y : α}

namespace Chart
variable (C : Chart B K f e)

theorem disk_clique (sub : moves d t X ⊆ K) (base : P.image C.key ⊆ X)
    (added : T.image C.key ⊆ X) (pos : 0 ≤ t) (price : 2*(i:ℝ)*t ≤ Vacancy.radius n) :
    Vacancy.Clique f (Vacancy.limit d K) P T (Vacancy.radius n) (disk B (moves d t X) y i) := by
  intro a ha b hb ne
  obtain ⟨u,p,s⟩ := disk_mem.mp ha
  obtain ⟨v,q,w⟩ := disk_mem.mp hb
  have path := q.append (p.reverse (moves_rev _ _ _))
  have mem : v*u⁻¹ ∈ K := (Subgroup.closure_le K).mpr sub path.mem
  let g : K := ⟨_,mem⟩
  have pin : fixes g.val X := liftFix (S:=moves d t X) _ (fun _ m => m.2) path.mem
  have cost : d.dist g.val ≤ Vacancy.radius n := by
    refine (path.cost (D:=d) (fun _ m => m.1) pos).trans ?_
    rw [Nat.cast_add,← two_mul]
    exact price
  exact ⟨ne,g,cost,C.keys g P (fun _ m => pin _ (base m)),
    C.keys g T (fun _ m => pin _ (added m)),C.unique g (s.back.next w)⟩

theorem refine_disk (sub : moves d t X ⊆ K) (base : P.image C.key ⊆ X)
    (pos : 0 ≤ t) (price : 2*(h:ℝ)*t ≤ Vacancy.radius n)
    (split : Vacancy.Split f (Vacancy.limit d K) n r P) (Y : Finset α) :
    ∃ Z : Finset (Fin n), Z.card ≤ Vacancy.width n ∧
      ∀ y i, i ≤ h → disk B (moves d t (X ∪ Z)) y i ⊆ Y →
        (disk B (moves d t (X ∪ Z)) y i).card ≤ 1 ∨
        r*(disk B (moves d t (X ∪ Z)) y i).card ≤ Y.card := by
  obtain ⟨T,_,size,valid⟩ := split Y
  refine ⟨T.image C.key,card_image_le.trans size,?_⟩
  intro y i hi inside
  have bound : 2*(i:ℝ)*t ≤ Vacancy.radius n := le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by norm_num)) pos) price
  exact valid _ inside (C.disk_clique ((moves_sub subset_union_left).trans sub)
    (base.trans subset_union_left) subset_union_right pos bound)

#print axioms refine_disk
end Chart
end Pinned
end
