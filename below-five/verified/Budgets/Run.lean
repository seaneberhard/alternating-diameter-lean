import Budgets.Allowance

/-!
# A quantitative first failure on arbitrary disjoint blocks

No estimate about an action after an earlier failure is implicit
in this step. The acting group, the bases, the number of usable
blocks and the number of letters covered are explicit inputs.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree Pinned
open scoped Classical
noncomputable section
namespace BatchCost
variable {n : ℕ} {δ β σ C : ℝ}

variable {k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k} {τ : ℝ}
    {α : Type} [Fintype α] {B : α → Set (Fin n)} {K : Subgroup (A n)}
    {f : K →* Perm α} {X : Finset (Fin n)}

def Result (d : Gauge (A n)) (C δ σ τ : ℝ) :=
  Outcome d (C*scale n) ((n:ℝ)^(δ/2)) ((n:ℝ)^δ)
    ((n:ℝ)^(0.042:ℝ)) ((n:ℝ)^σ) ((n:ℝ)^τ)

theorem grow {d : Gauge (A n)} {x y v t small middle large : ℝ}
    (lo : x ≤ y) (h : Outcome d x v t small middle large) : Outcome d y v t small middle large := by
  obtain ⟨Y,U,g,w,b,rest⟩ := h
  exact ⟨Y,U,g,w,b.trans lo,rest⟩

theorem Sizes.square (s : Sizes n) : log (n:ℝ)^2 ≤ scale n := by
  rw [← rpow_natCast (log (n:ℝ)) 2]
  exact rpow_le_rpow_of_exponent_le s.far.large (by norm_num)

theorem Sizes.increase (s : Sizes n) (cost : (X.card:ℝ) ≤ C*scale n) :
    (X.card:ℝ)+10008*log (n:ℝ)^2+2*depth n*Vacancy.width n ≤ (C+10012)*scale n := by
  linarith only [s.square,s.extra,cost]

def Place (n : ℕ) (C : ℝ) := (C+10008)*scale n ≤ (a n:ℝ)*q n

theorem place (C : ℝ) : ∀ᶠ n : ℕ in atTop, Place n C := by
  filter_upwards [sizes,logShift (by norm_num : (2.9954:ℝ) < 2.9956) (2*(C+10008))]
    with n s h
  unfold Place scale
  linarith only [s.area.1,h]

theorem run (h : Allowed δ β σ τ) (s : Ready n δ β σ) (room : Place n C)
    (gen : Subgroup.closure S = ⊤) (bad : ShortCycles.Remaining S ξ)
    (all : Vacancy.Uniform (motion ξ) factor) (chart : Chart B K f (e n))
    (inside : moves (motion ξ) ((n:ℝ)^δ) X ⊆ K) (cost : (X.card:ℝ) ≤ C*scale n)
    (many : target n β ≤ Fintype.card α) (degree : Fintype.card α ≤ n)
    (size : weight B (target n β)) :
    Result (motion ξ) (C+10012) δ σ τ := by
  have r : (X.card:ℝ)+10008*log (n:ℝ)^2 ≤ (a n:ℝ)*q n := by
    unfold Place at room
    linarith only [room,cost,s.square]
  exact grow (s.increase cost)
    ((build h s).produce gen bad all chart inside r many degree size)

theorem blocks (h : Allowed δ β σ τ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k},
      Subgroup.closure S = ⊤ → ShortCycles.Remaining S ξ → Vacancy.Uniform (motion ξ) factor →
      ∀ {α : Type} [Fintype α] {B : α → Set (Fin n)} {K : Subgroup (A n)}
        {f : K →* Perm α} {X : Finset (Fin n)}, Chart B K f (e n) →
      moves (motion ξ) ((n:ℝ)^δ) X ⊆ K → (X.card:ℝ) ≤ C*scale n →
      target n β ≤ Fintype.card α → Fintype.card α ≤ n → weight B (target n β) →
      Result (motion ξ) (C+10012) δ σ τ := by
  filter_upwards [h.ready,place C] with n s room
  intro k S ξ gen bad all α _ B K f X
  exact run h s room gen bad all

#print axioms blocks
end BatchCost
end
