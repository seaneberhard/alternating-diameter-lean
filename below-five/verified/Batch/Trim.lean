import Batch.Book
import Batch.Ledger

/-!
# Keeping the number of pins through a first failure

The first failure can occur before all the prescribed pins have been
entered. Passing to a predecessor never increases the size of the
union of the pins. We track that union in addition to batch capacity.
-/
open Finset Equiv Real Ten.LocalBreak ShortNormal WeightedTree Ten.Law
open scoped Classical
noncomputable section
namespace Pinned
variable {n a q j M D F : ℕ} {d : Gauge (A n)} {t v small : ℝ}
  {S : Finset (A n)} {X : Finset (Fin n)}

abbrev Kept (n q j F : ℕ) := {i : Entry n q j // (allPins i.val).card ≤ F}

def trimmed (L : Ledger S d small t v q j) (F : ℕ) :
    Chain (Kept n q j F) d small where
  alphabet := fun i => words d v i.val
  rank := fun i => i.val.val.length
  symmetric := fun i => (history L).symmetric i.val
  cost := fun i => (history L).cost i.val
  diff := fun i => (history L).diff i.val
  previous := by
    rintro ⟨⟨I,le,fit⟩,cap⟩
    cases I with
    | nil => exact Or.inl L.generate
    | cons X I =>
      rw [List.length_cons] at le
      let i : Entry n q j := ⟨I,by omega,fit.tail⟩
      have count : (X.card:ℝ) ≤ q := by exact_mod_cast (fit X (by simp))
      have few : (allPins I).card ≤ F := (card_le_card (subset_union_right (s₁:=X))).trans cap
      refine Or.inr ⟨⟨i,few⟩,Nat.lt_succ_self _,Pinned.lower X I,L.enough i,
        X.card,count.trans L.size,points X,?_⟩
      exact (fibre_eq (S:=baseSet d v) (c:=radix n) X I).subset

abbrev Keyed (X : Finset (Fin n)) (a q M D : ℕ) :=
  {p : Node n a q M D // X ⊆ p.constraints ∧ p.constraints.card ≤ X.card + p.level*M}

def index (budget : a*q+2*D*M < j*(q-M)) (p : Keyed X a q M D) :
    Kept n q j (X.card+2*D*M) :=
  ⟨⟨p.val.entries,p.val.count budget,p.val.fits⟩,
    p.property.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right M p.val.height) _)⟩

theorem beginKeyed (X : Finset (Fin n)) (room : X.card ≤ a*q) :
    ∃ p : Keyed X a q M D, p.val.level=0 := by
  obtain ⟨p,zero,eq⟩ := Node.beginAt (D:=D) (M:=M) X room
  exact ⟨⟨p,by rw [eq],by rw [eq,zero]; simp⟩,zero⟩

theorem newKeyed (d : Gauge (A n)) (v : ℝ) (p : Keyed X a q M D)
    (h : p.val.level < 2*D) (sm : M ≤ q) (Y : Finset (Fin n)) (size : Y.card ≤ M) :
    ∃ z : Keyed X a q M D, z.val.level = p.val.level+1 ∧
      z.val.constraints = p.val.constraints ∪ Y ∧
      Subgroup.closure (alpha (baseSet d v) (radix n) z.val.entries) ≤
        Subgroup.closure (alpha (baseSet d v) (radix n) p.val.entries) := by
  obtain ⟨z,eq,all,sub⟩ := Node.add (baseSet d v) (radix n) p.val h sm Y size
  have keep : X ⊆ z.constraints := by rw [all]; exact p.property.1.trans subset_union_left
  have paid : z.constraints.card ≤ X.card + z.level*M := by
    rw [all,eq,Nat.succ_mul]
    have c := card_union_le p.val.constraints Y
    have q := p.property.2
    omega
  exact ⟨⟨z,keep,paid⟩,eq,all,sub⟩

#print axioms trimmed
#print axioms newKeyed
end Pinned
end
