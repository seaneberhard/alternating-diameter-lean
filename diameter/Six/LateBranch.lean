import Six.NestEncoding
import Six.NestSaturated
import Six.LateCatalogue
import Six.NestRotate
import Six.NestFlat
import Six.NestUnitSize

/-! Count positive-excess diagrams. Rotate each tour to remove one
double jump at the root. In the equality case every remaining double
jump can be replaced by a unit jump on the same two letters. -/
noncomputable section
open Classical Finset
namespace Six.LateBranch
open NestPattern NestGraph NestBranch NestRotate NestUnitSize

def extra {q : ℕ} [NeZero q] (s : Script q) (r : ℕ) :=
  (univ.filter (fun x : Pos r q => x.2 ≠ 0 ∧
    ¬(jump s x = 1 ∨ jump s x = -1))).card

lemma flat_extra {q : ℕ} [NeZero q] (s : Script q) (r : ℕ) :
    extra (NestFlat.flat s) r = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  exact (mem_filter.mp hx).2.2 (NestFlat.units s (prev x).2)

def Bound : Prop :=
  ∀ {q r b : ℕ} [NeZero q] (s : Script q), r ≤ 2 → 0 < b → ∀ T : Finset (Pattern r q),
    (∀ P ∈ T, Realised s P ∧
      (first s P).card + r + extra s r ≤ E P + 6*b) → T.card ≤ (4*q)^(12*b)

def Flatten : Prop :=
  ∀ {q r : ℕ} [NeZero q] (s : Script q) (P : Pattern r q), Realised s P →
    (first s P).card = E P + 3 * excess s P → Realised (NestFlat.flat s) P

lemma branch (count : Bound) (flat : Flatten) : LateCatalogue.Branch := by
  intro q r inst s _ hr hs b hb T good
  let A := T.image shift
  let full (P : Pattern r q) :=
    (first (rot s) P).card = E P + 3 * excess (rot s) P
  have ok (P : Pattern r q) (hP : P ∈ A) :
      Realised (rot s) P ∧ excess (rot s) P = b := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hP
    exact ⟨NestRotate.real (good p hp).1,(NestRotate.excess_eq s p).trans (good p hp).2⟩
  have high : (A.filter full).card ≤ (4*q)^(12*b) := by
    apply count (NestFlat.flat (rot s)) hr hb
    intro P hP
    obtain ⟨hP,hf⟩ := mem_filter.mp hP
    obtain ⟨real,eq⟩ := ok P hP
    have fl := flat (rot s) P real hf
    have h := first_size (NestFlat.flat (rot s)) P fl
    rw [NestFlat.excess_eq,eq] at h
    refine ⟨fl,?_⟩
    rw [flat_extra]
    omega
  have low : (A.filter fun P => ¬ full P).card ≤ (4*q)^(12*b) := by
    apply count (rot s) hr hb
    intro P hP
    obtain ⟨hP,hf⟩ := mem_filter.mp hP
    obtain ⟨real,eq⟩ := ok P hP
    have h := first_size (rot s) P real
    have hd : extra (rot s) r ≤ r := doubles s hs r
    refine ⟨real,?_⟩
    unfold full at hf
    omega
  calc
    _ = A.card := (card_image_of_injective T (NestRotate.inj r q)).symm
    _ = _ := (card_filter_add_card_filter_not (s := A) full).symm
    _ ≤ (4*q)^(12*b) + (4*q)^(12*b) := Nat.add_le_add high low
    _ ≤ (8*q)^(12*b) := by
      rw [← two_mul, show 8*q = 2*(4*q) by ring, mul_pow 2 (4*q)]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : 12*b ≠ 0) 2)

theorem sharp : LateCatalogue.Branch :=
  branch (fun s hr hb T h => NestEncoding.count s hr hb T h)
    (fun s P real sat => NestSaturated.flat_real s P real sat)

end Six.LateBranch
#print axioms Six.LateBranch.sharp
