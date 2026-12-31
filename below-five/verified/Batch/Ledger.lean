import Batch.Alphabet
import Merge.History

/-!
# Verifying the preceding-alphabet hypotheses

Each batch of pins costs one enlargement by a factor c. The larger
geometric radius t can be used for all the nodes simultaneously.
The initial alphabet is a displacement ball. This retains the full
smaller ball after pinning, as needed for any subsequent restart.
-/
open Real Finset Ten.LocalBreak ShortNormal WeightedTree Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Pinned
variable {n q j : ℕ} {S : Finset (A n)} {d : Ten.Law.Gauge (A n)}
    {small t v : ℝ}

def radix (n : ℕ) := 2*(1+reach n)
theorem radix_pos : 1 ≤ radix n := by unfold radix; omega

abbrev Entry (n q j : ℕ) := {I : Slots n // I.length ≤ j ∧ Fits q I}

def baseSet (d : Ten.Law.Gauge (A n)) (v : ℝ) := {g | d.dist g ≤ v}

def moves (d : Ten.Law.Gauge (A n)) (v : ℝ) (X : Finset (Fin n)) :=
  {g | d.dist g ≤ v ∧ fixes g X}

theorem moves_rev (d : Ten.Law.Gauge (A n)) (v : ℝ) (X : Finset (Fin n)) :
    ∀ g ∈ moves d v X, g⁻¹ ∈ moves d v X := by
  intro g hg
  refine ⟨(d.rev _).le.trans hg.1,?_⟩
  intro a ha
  change g.val.symm a = a
  rw [Equiv.symm_apply_eq]
  exact (hg.2 _ ha).symm

def words (d : Ten.Law.Gauge (A n)) (v : ℝ) (i : Entry n q j) := alpha (baseSet d v) (radix n) i.val

structure Ledger (S : Finset (A n)) (d : Ten.Law.Gauge (A n)) (small t v : ℝ) (q j : ℕ) : Prop where
  gen : Subgroup.closure (S : Set (A n)) = ⊤
  unit : ∀ g ∈ S, d.dist g ≤ 1
  first : 1 ≤ ShortNormal.lower n
  inner : ShortNormal.lower n ≤ v
  rich : RichAt S
  size : (q:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ)
  total : (j:ℝ)*q ≤ log (n:ℝ)^(2.996:ℝ)
  cost : (radix n:ℝ)^j * v ≤ t
  cap : t ≤ (n:ℝ)^(1.055:ℝ)
  tiny : 2*t ≤ small

namespace Ledger
variable (L : Ledger S d small t v q j)
include L

theorem baseBound : ∀ g ∈ ball S (ShortNormal.lower n), d.dist g ≤ ShortNormal.lower n := by
  intro g hg
  obtain ⟨w,a,b,rfl⟩ := (mem_ball_iff (zero_le_one.trans L.first)).mp hg
  refine le_trans ?_ b
  clear b hg
  induction w with
  | nil => simp [d.unit]
  | cons x w ih =>
    rw [List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    apply (d.triangle x _).trans
    refine add_le_add ?_ (ih (fun u hu => a u (List.mem_cons_of_mem _ hu)))
    rcases a x (by simp) with e|e
    · exact L.unit x e
    · exact (d.rev x) ▸ L.unit x⁻¹ e

theorem generate : Subgroup.closure (baseSet d v) = ⊤ := by
  apply top_unique
  rw [← L.gen]
  exact Subgroup.closure_mono (fun g hg => (L.unit g hg).trans (L.first.trans L.inner))

theorem short (i : Entry n q j) : ∀ g ∈ words d v i, d.dist g ≤ t := by
  intro g hg
  have lo := (zero_le_one.trans L.first).trans L.inner
  have h : 1 ≤ (radix n:ℝ) := by exact_mod_cast (radix_pos (n:=n))
  exact (bounded (d:=d) lo (fun _ h => h) hg).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h i.property.1) lo).trans L.cost)

theorem enough (i : Entry n q j) : num n 3.998 ≤ (Fintype.card (words d v i):ℝ) := by
  have c := i.property.2.card.trans (Nat.mul_le_mul_right q i.property.1)
  have a : ((allPins i.val).card:ℝ) ≤ (j:ℝ)*q := by exact_mod_cast c
  apply L.rich _ (a.trans L.total) (points (allPins i.val))
  exact fun _ hg hp => oneLetter radix_pos ((L.baseBound _ hg).trans L.inner) (lists.mp hp)

theorem nonnegative : 0 ≤ t := le_trans
  (mul_nonneg (by positivity) ((zero_le_one.trans L.first).trans L.inner)) L.cost

theorem sandwich (i : Entry n q j) :
    moves d v (allPins i.val) ⊆ words d v i ∧
    words d v i ⊆ moves d t (allPins i.val) :=
  ⟨fun _ h => oneLetter radix_pos h.1 h.2,fun _ h => ⟨L.short i _ h,fixesAll h⟩⟩

end Ledger

def history (L : Ledger S d small t v q j) : WeightedTree.Chain (Entry n q j) d small where
  alphabet := words d v
  rank := fun i => i.val.length
  symmetric := fun i => reverse (fun _ hg => (d.rev _).le.trans hg) i.val
  cost := fun i x hx => (L.short i x hx).trans L.cap
  diff := by
    intro i u hu v hv
    have e := d.triangle u⁻¹ v
    rw [d.rev] at e
    linarith only [e,L.short i u hu,L.short i v hv,L.tiny]
  previous := by
    rintro ⟨I,le,fit⟩
    cases I with
    | nil => exact Or.inl L.generate
    | cons X I =>
      rw [List.length_cons] at le
      let i : Entry n q j := ⟨I,by omega,fit.tail⟩
      have count : (X.card:ℝ) ≤ q := by exact_mod_cast (fit X (by simp))
      refine Or.inr ⟨i,Nat.lt_succ_self _,Pinned.lower X I,L.enough i,
        X.card,count.trans L.size,points X,?_⟩
      exact (fibre_eq (S:=baseSet d v) (c:=radix n) X I).subset

#print axioms history
end Pinned
end

