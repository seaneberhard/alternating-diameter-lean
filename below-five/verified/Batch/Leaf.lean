import Batch.Chart

/-!
# Seeds for a bounded list of blocks

The old pin list and a separate list fixing the requested blocks
pointwise are counted together. The abundant small ball supplies a
nonidentity element even after these point constraints.
-/
open Finset Equiv Real Ten.LocalBreak ShortNormal WeightedTree Ten.Law
open scoped Classical
noncomputable section
namespace Pinned
variable {n e q j M : ℕ} {α : Type} {d : Gauge (A n)} {t v small R U : ℝ}
  {B : α → Set (Fin n)} {K : Subgroup (A n)} {f : K →* Perm α}
  {S : Finset (A n)} {X Y : Finset (Fin n)}

namespace Ledger
variable (L : Ledger S d small t v q j)
include L

theorem order : v ≤ t := by
  have p := (zero_le_one.trans L.first).trans L.inner
  have h : 1 ≤ (radix n:ℝ) := by exact_mod_cast (radix_pos (n:=n))
  exact (le_mul_of_one_le_left p (one_le_pow₀ h)).trans L.cost

theorem nontrivial (high : 1 < num n 3.998) (X : Finset (Fin n))
    (cost : (X.card:ℝ) ≤ log (n:ℝ)^(2.996:ℝ)) :
    ∃ g ∈ moves d v X, g ≠ 1 := by
  have big : num n 3.998 ≤ (Fintype.card (moves d v X):ℝ) :=
    L.rich _ cost (points X) _ (fun g hg pin =>
      ⟨(L.baseBound g hg).trans L.inner,lists.mp pin⟩)
  by_contra! all
  have h : Fintype.card (moves d v X) ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro u w
    exact Subtype.ext ((all u.val u.property).trans (all w.val w.property).symm)
  exact (high.trans_le big).not_ge (by exact_mod_cast h)

theorem leaf (C : Chart B K f e) (high : 1 < num n 3.998)
    (cap : (j:ℝ)*q+(2:ℝ)*M*e ≤ log (n:ℝ)^(2.996:ℝ))
    (price : t + 2*R ≤ U) (i : Entry n q j)
    (sub : moves d t (allPins i.val) ⊆ K) (Z : Finset α) (size : Z.card ≤ 2*M) :
    available (Subgroup.closure (words d v i)) d R U (letters B Z) := by
  obtain ⟨Y,c,ok⟩ := C.lock Z
  let X := allPins i.val
  have x : X.card ≤ j*q := i.property.2.card.trans (Nat.mul_le_mul_right q i.property.1)
  have y : Y.card ≤ 2*M*e := c.trans (Nat.mul_le_mul_right e size)
  have cost : ((X ∪ Y).card:ℝ) ≤ log (n:ℝ)^(2.996:ℝ) := by
    have le := (card_union_le X Y).trans (Nat.add_le_add x y)
    exact le_trans (by exact_mod_cast le) cap
  obtain ⟨g,hg,ne⟩ := L.nontrivial high _ cost
  have mem : g ∈ moves d v X := moves_sub subset_union_left hg
  have top : g ∈ moves d t X := lower_bound L.order mem
  exact ⟨g,Subgroup.subset_closure ((L.sandwich i).1 mem),ne,
    ok _ (sub top) (fun z hz => hg.2 z (mem_union_right X hz)),
    (add_le_add top.1 le_rfl).trans price⟩

#print axioms leaf
end Ledger
end Pinned
end
