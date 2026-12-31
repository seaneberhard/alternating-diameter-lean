import Actions.Zones

/-!
# Batches and their prefixes

The definitions allow repetitions and overlaps. Only the later
construction of the shifts will use disjointness of the batches.
-/
open Finset Equiv Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P : Finset Ω} {R T : ℝ} {L b : ℕ}

def span (B : ℕ → Finset Ω) (a : ℕ) : ℕ → Finset Ω
  | 0 => ∅
  | j+1 => span B a j ∪ B (a+j)

def front (B : ℕ → Finset Ω) (j : ℕ) := span B 0 j

variable (B : ℕ → Finset Ω)

theorem next (a : ℕ) : front B (a+1) = front B a ∪ B a := by
  rw [front,span,zero_add,front]

theorem combine (a j : ℕ) : front B a ∪ span B a j = front B (a+j) := by
  induction j with
  | zero => simp [span]
  | succ j ih =>
    rw [span,← union_assoc,ih,← Nat.add_assoc,next]

theorem span_card (sizes : ∀ i < L, (B i).card ≤ b) {a j : ℕ} (h : a+j ≤ L) :
    (span B a j).card ≤ j*b := by
  induction j with
  | zero => simp [span]
  | succ j ih =>
    rw [span,Nat.succ_mul]
    exact (card_union_le _ _).trans (add_le_add (ih (by omega)) (sizes _ (by omega)))

def Shifts (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω)
    (B : ℕ → Finset Ω) (L : ℕ) (R : ℝ) :=
  ∀ i, i+1 < L → ∃ s ∈ H f d R P (front B i), ∀ z ∈ B (i+1), ∃ a ∈ B i, f s a = z

theorem shifts_up (h : Shifts f d P B L R) (le : R ≤ T) : Shifts f d P B L T := by
  intro i hi
  obtain ⟨s,hs,all⟩ := h _ hi
  exact ⟨s,hsub le hs,all⟩

#print axioms combine
#print axioms shifts_up
end JoinActions
end
