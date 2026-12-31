import Families.Clash

/-!
# A uniform noncommutation test on short families
-/
open Real Finset Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n m q : ℕ} {H K J : Subgroup (A n)} {X : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v : A n} {d : Gauge (A n)} {B R L : ℝ}
local notation "O" => Ten.LocalBreak.orbit

open Copies

theorem compare (m q x : ℕ) (big : q*(q+1) < x)
    (pos : 0 < B) (need : B ≤ (m:ℝ)*q) : (q:ℝ)*(B+1) < (m:ℝ)*x := by
  have p : 0 < m := Nat.cast_pos.mp (pos_of_mul_pos_left (pos.trans_le need)
    (Nat.cast_nonneg _))
  have h : (1:ℝ) ≤ m := by exact_mod_cast p
  calc
    _ ≤ (q:ℝ)*((m:ℝ)*q+m) :=
      mul_le_mul_of_nonneg_left (add_le_add need h) (Nat.cast_nonneg _)
    _ = (m:ℝ)*(q*(q+1:ℝ)) := by ring
    _ < _ := mul_lt_mul_of_pos_left (by exact_mod_cast big) (by exact_mod_cast p)

theorem clash (s : Sample H K m q B X) (pos : 0 < B)
    (u : acts U H) (v : acts V H) (a : n < U.card) (b : n < V.card)
    (low : few U B) (low' : few V B)
    (comm : ∀ a ∈ U, ∀ b ∈ V, a*b = b*a) : False := by
  let J := Subgroup.closure (U:Set (A n))
  have sub : J ≤ H := (Subgroup.closure_le _).mpr (fun _ h => u _ h)
  have inside := cover s u v b low' comm
  have top := s.copies.test _ (invariant s.across sub q)
  rw [inter_eq_left.mpr inside] at top
  have lower : m*X.card ≤ (little J q).card := top.trans (card_le_card inter_subset_right)
  have positive : 0 < (q:ℝ) := pos_of_mul_pos_right (pos.trans_le s.need) (Nat.cast_nonneg _)
  have mem : acts U J := fun _ h => Subgroup.subset_closure h
  have cost := countSmall positive mem low pos.le a
  have qty := compare m q X.card s.space pos s.need
  rw [← Nat.cast_mul] at qty
  exact qty.not_ge ((Nat.cast_le.mpr lower).trans cost)

def Cheap (H : Subgroup (A n)) (d : Gauge (A n)) (R : ℝ) (U : Finset (A n)) :=
  acts U H ∧ ∀ u ∈ U, d.dist u ≤ R

def Exclusion (H : Subgroup (A n)) (d : Gauge (A n)) (R : ℝ) :=
  ∀ U V, Cheap H d R U → Cheap H d R V → n < U.card → n < V.card →
    (∀ u ∈ U, ∀ v ∈ V, u*v=v*u) → False

theorem exclude (s : Sample H K m q B X) (pos : 0 < B)
    (bound : ∀ g, d.dist g ≤ 2*R → g ≠ 1 → F g < B) : Exclusion H d R := by
  have f (V : Finset (A n)) (v : Cheap H d R V) : few V B := by
    intro a ha b hb ne
    apply bound _ _ (fun eq => ne (inv_mul_eq_one.mp eq))
    exact (d.triangle _ _).trans (by rw [d.rev,two_mul]; exact add_le_add (v.2 a ha) (v.2 b hb))
  intro U V u v a b
  exact clash s pos u.1 v.1 a b (f _ u) (f _ v)

#print axioms clash
#print axioms exclude
end Families
end
