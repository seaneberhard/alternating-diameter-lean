import Actions.Loss

/-!
# Adding a block at the end of its stages

The previous word fixes the new block pointwise. The next word fixes
the old union pointwise and induces any of the supplied records on
the new block. Their product remembers both records.
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω]
    {f : G →* Perm Ω} {d : Gauge G} {P Z : Finset Ω} {B : ℕ → Finset Ω}
    {n b r w N D : ℕ} {R A : ℝ}

def supply (f : G →* Perm Ω) (d : Gauge G) (R : ℝ) (P Z : Finset Ω) :=
  {g | d.dist g ≤ R ∧ Fixes f g P ∧ Keeps f g Z}

theorem append_block (hw : 1 ≤ w) (hr : 0 ≤ R)
    (offer : A ≤ score f (supply f d R P Z) Z)
    (x : ℝ) (le : R ≤ x) :
    C f d P Z x + A ≤ C f d (P ∪ Z) ∅ (factor w*x) := by
  have ne : (supply f d R P Z).Nonempty :=
    ⟨1,d.unit.le.trans hr,Fixes.id _ _,Keeps.id _ _⟩
  have enough : x+R ≤ factor w*x := by
    have ex := mul_le_mul_of_nonneg_right (factor_low hw) (hr.trans le)
    linarith
  refine (add_le_add le_rfl offer).trans
    (add_lower (jne _ _ _ _ (hr.trans le)) ne ?_ (fun _ hy => hy.2.1) Z)
  intro u hu v hv
  exact ⟨(d.triangle _ _).trans ((add_le_add hu.1 hv.1).trans enough),
    (hu.2.1.merge hu.2.2.keeps).mul (hv.2.1.keeps.merge hv.2.2),Fixes.nil _ _⟩

theorem gross (hw : 1 ≤ w) (hr : 0 ≤ R) (hnn : 1 ≤ N) (room : (P ∪ Z).card ≤ N)
    (D : ℕ) (offer : A ≤ score f (supply f d R P Z) Z) :
    total w D R (C f d P Z) + D*A ≤ total w D R (C f d (P ∪ Z) ∅) + ceiling N := by
  have s := total_mono hw hr D (f:=fun x => C f d P Z x + A)
    (g:=fun x => C f d (P ∪ Z) ∅ (factor w*x)) (append_block hw hr offer)
  have e := shift_cost w D R (C f d (P ∪ Z) ∅) (nonneg _ _ _)
    (c_limit _ _ _ (hr.trans (first hw hr D)) hnn room)
  rw [← total_const w D R A]
  unfold total at *
  rw [sum_add_distrib] at s
  exact s.trans e

def net (n b r w N D : ℕ) (A : ℝ) :=
  D*A - D*((b:ℝ)*log (n:ℝ)) - r*fee n b w N - ceiling N

structure Block (f : G →* Perm Ω) (d : Gauge G) (R : ℝ) (P Z : Finset Ω)
    (b r w : ℕ) (A : ℝ) : Prop where
  shifts : ∃ B : ℕ → Finset Ω, front B (r*w) = Z ∧
    (∀ i < r*w, (B i).card ≤ b) ∧ Shifts f d P B (r*w) R
  actions : A ≤ score f (supply f d R P Z) Z

theorem gain (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R) (hw : 1 ≤ w)
    (hnn : 1 ≤ N) (room : (P ∪ Z).card ≤ N) (D : ℕ) (data : Block f d R P Z b r w A) :
    total w D R (C f d P ∅) + net n b r w N D A ≤ total w D R (C f d (P ∪ Z) ∅) := by
  have high := gross hw hr hnn room D data.actions
  obtain ⟨B,eq,sizes,shifts⟩ := data.shifts
  have low := through hn hn' hr hw hnn ((card_le_card subset_union_left).trans room)
    D r sizes shifts
  rw [eq] at low
  unfold net
  linarith only [low,high]

#print axioms gain
end JoinActions
end
