import FromWord.Reduction
import Lifting.ActualLift

/-!
# Changing the normalization of one fixed test vector
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace FromSeed
variable {β : ℝ} {n k : ℕ} {g : Babai.Alt.A n} {ξ : SumSpace (Babai.Alt.A n) k} {μ : Law (Babai.Alt.A n)}

abbrev motion (ξ : SumSpace (Babai.Alt.A n) k) := (combined (Babai.Alt.A n) k).gauge ξ

def scaled (β : ℝ) (ξ : SumSpace (Babai.Alt.A n) k) := ((n:ℝ)^(1.0005+β:ℝ))⁻¹ • ξ

theorem readMotion (ξ : SumSpace (Babai.Alt.A n) k) (a : Babai.Alt.A n) :
    (motion (scaled β ξ)).dist a = (motion ξ).dist a / (n:ℝ)^(1.0005+β:ℝ) := by
  change ‖(combined (Babai.Alt.A n) k).act a (scaled β ξ) - scaled β ξ‖ = ‖(combined (Babai.Alt.A n) k).act a ξ - ξ‖ / _
  rw [scaled,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv,mul_comm]

theorem readRadius (np : 0 < (n:ℝ)) {a : Babai.Alt.A n}
    (h : (motion (scaled β ξ)).dist a ≤ (n:ℝ)^(0.4643-β:ℝ)) :
    (motion ξ).dist a ≤ (n:ℝ)^(1.4648:ℝ) := by
  rw [readMotion,div_le_iff₀ (by positivity),← rpow_add np,
    show (0.4643-β:ℝ)+(1.0005+β)=1.4648 by ring] at h
  exact h

theorem sameFixed (a : Babai.Alt.A n) :
    Ten.Passage.Reduce.F a = ((fixed a).card:ℝ) := by
  have eq : Ten.Passage.Reduce.fixed a = fixed a := by
    ext i
    rw [Ten.Passage.Reduce.memFixed,mem_fixed]
  rw [Ten.Passage.Reduce.F,eq]

theorem readEarly (np : 0 < (n:ℝ)) {a : Babai.Alt.A n}
    (h : (motion (scaled β ξ)).dist a ≤ (n:ℝ)^(0.4474-β:ℝ)) :
    (motion ξ).dist a ≤ (n:ℝ)^(1.4479:ℝ) := by
  rw [readMotion,div_le_iff₀ (by positivity),← rpow_add np,
    show (0.4474-β:ℝ)+(1.0005+β)=1.4479 by ring] at h
  exact h

theorem noFixed (np : 0 < (n:ℝ)) (h : Ten.Passage.Chain.Short.AtPrice β (combined (Babai.Alt.A n) k) ξ g)
    {a : Babai.Alt.A n} (bound : (motion (scaled β ξ)).dist a ≤ (n:ℝ)^(0.4643-β:ℝ))
    (ne : a ≠ 1) :
    ((fixed a).card:ℝ) < (n:ℝ)^(0.545:ℝ) := by
  rw [← sameFixed]
  exact h.fixed a (readRadius np bound) ne

theorem inZone {L : Subgroup (Equiv.Perm (Fin n))} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Ten.Acting L E} {y : E} {t : L} {r : ℝ}
    (s : (a.gauge y).dist t ≤ r) : t ∈ Ten.Centres.zone a y r :=
  mem_filter.mpr ⟨mem_univ _,s⟩

theorem logLarger (np : 0 < (n:ℝ)) {B : Finset (Babai.Alt.A n)} (one : 1 ∈ B)
    (bound : ∀ a ∈ B, (motion (scaled β ξ)).dist a ≤ (n:ℝ)^(0.4643-β:ℝ)) :
    log (B.card:ℝ) ≤ log ((Ten.Centres.zone (combined (Babai.Alt.A n) k) ξ ((n:ℝ)^(1.4648:ℝ))).card:ℝ) := by
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨1,one⟩)) (Nat.cast_le.mpr _)
  apply card_le_card
  intro a ha
  exact inZone (readRadius np (bound a ha))

theorem logEarly (np : 0 < (n:ℝ)) {B : Finset (Babai.Alt.A n)} (one : 1 ∈ B)
    (bound : ∀ a ∈ B, (motion (scaled β ξ)).dist a ≤ (n:ℝ)^(0.4474-β:ℝ)) :
    log (B.card:ℝ) ≤ log ((Ten.Centres.zone (combined (Babai.Alt.A n) k) ξ ((n:ℝ)^(1.4479:ℝ))).card:ℝ) := by
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨1,one⟩)) (Nat.cast_le.mpr _)
  apply card_le_card
  intro a ha
  exact inZone (readEarly np (bound a ha))

theorem smallLog (np : 0 < (n:ℝ)) (h : Ten.Passage.Chain.Short.AtPrice β (combined (Babai.Alt.A n) k) ξ g)
    {B : Finset (Babai.Alt.A n)} (one : 1 ∈ B)
    (bound : ∀ a ∈ B, (motion (scaled β ξ)).dist a ≤ (n:ℝ)^(0.4474-β:ℝ)) :
    log (B.card:ℝ) < (n:ℝ)^(0.0241:ℝ) := by
  exact lt_of_le_of_lt (logEarly np one bound) h.volume.1

theorem canReadPowers (h : Ten.Passage.Chain.Short.AtPrice β (combined (Babai.Alt.A n) k) ξ g) (j : ℕ)
    (hj : 0 < j) (le : j ≤ 10000*n) :
    ((fixed (g^j)).card:ℝ) ≤ (n:ℝ)^(0.5265:ℝ) := by
  rw [← sameFixed]
  exact h.powers _ hj le

end FromSeed
end

/-!
## The norm and support estimates for the rescaled training law
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace FromSeed
variable {β : ℝ} {n k : ℕ} {g : Babai.Alt.A n} {ξ : SumSpace (Babai.Alt.A n) k} {μ : Law (Babai.Alt.A n)}

theorem powerCost (hn : Room n) (h : Ten.Passage.Chain.Short.AtPrice β (combined (Babai.Alt.A n) k) ξ g)
    {c : ℝ} (pos : 0 < c) (le : c ≤ (n:ℝ)^(0.56:ℝ)) (j : ℕ) :
    (motion (scaled β ξ)).dist (g^j) ≤ 6 * (1 + (j:ℝ) / c) := by
  have np := hn.pos
  rw [readMotion]
  have h₁ : (motion ξ).dist (g^j) ≤ (j:ℝ)*(n:ℝ)^(0.100:ℝ) :=
    (Ten.Centres.powGauge _ _ _).trans (mul_le_mul_of_nonneg_left h.short (by positivity))
  have h₂ : (motion ξ).dist (g^j) / (n:ℝ)^(1.0005+β:ℝ) ≤ (j:ℝ)/c := by
    rw [div_le_div_iff₀ (by positivity) pos]
    apply le_trans (mul_le_mul_of_nonneg_right h₁ pos.le)
    apply le_trans (mul_le_mul_of_nonneg_left le (by positivity))
    rw [mul_assoc,← rpow_add np]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [h.bank.1])) (by positivity)
  exact h₂.trans (by linarith only [show 0 ≤ (j:ℝ)/c by positivity])

theorem cheapLaw (hn : Room n)
    (s : μ.support ⊆ lettersAt (motion ξ) ((n:ℝ)^(1.0005+β:ℝ))) :
    (∑ a, μ.mass a * (motion (scaled β ξ)).dist a ^ 2) ≤ 4 := by
  calc
    _ ≤ ∑ a, μ.mass a := by
      apply sum_le_sum
      intro a _
      by_cases h : μ.mass a = 0
      · simp [h]
      apply mul_le_of_le_one_right (μ.mass_nonneg _) 
      have pos := hn.pos
      have left : 0 ≤ (motion (scaled β ξ)).dist a := norm_nonneg _
      have right : (motion (scaled β ξ)).dist a ≤ 1 := by
        rw [readMotion,div_le_iff₀ (by positivity),one_mul]
        exact (letterMember a).mp (s (Law.mem_support.mpr h))
      exact pow_le_one₀ left right
    _ = 1 := μ.sum_mass
    _ ≤ 4 := by norm_num

theorem allLetters (hn : Room n) {x : ℝ} (hx : 0 ≤ x) (a : Babai.Alt.A n) :
    a ∈ ball (univ : Finset (Babai.Alt.A n)) ((n:ℝ)^x) :=
  subset_ball (one_le_rpow hn.one.le hx) (mem_univ _)

theorem generateAll (n : ℕ) :
    Subgroup.closure ((univ : Finset (Babai.Alt.A n)) : Set (Babai.Alt.A n)) = ⊤ := by
  rw [Finset.coe_univ,Subgroup.closure_univ]

end FromSeed
end

/-!
## Returning to the undirected diameter with the new budget
-/
open Real Filter Ten.Test Ten.Terminal Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace FromSeed
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : Ten.Acting (Babai.Alt.A n) E} {ξ : E}

theorem readBudget {e : ℝ} (hn : 0 < n) (goal : Goal ρ ξ e) :
    InputAt ρ ξ 0.024 (2*e) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases goal with cycles|⟨y,lo,hi,tr⟩
  · left
    intro g h
    have c := cycles g h
    rw [capAdd np,capEq,show (2:ℝ)*(e+ -(1/2))=(2*e)-1 by ring] at c
    exact c
  right
  left
  refine ⟨y,lo,by linarith,?_⟩
  have upper : 1/2 ≤ -log y := Ten.Passage.Chain.half (by linarith) hi
  rw [one_div,log_inv,max_eq_right (by linarith : 1 ≤ 2*(-log y))]
  rw [capAdd np,capEq,show (2:ℝ)*(e+log y)=(2*e)-2*(-log y) by ring] at tr
  exact tr


def TrainingInput :=
  ∀ᶠ n : ℕ in atTop, ∀ k, ∀ ξ : SumSpace (Babai.Alt.A n) k, ∀ g : Babai.Alt.A n,
    ¬Ten.Passage.Chain.Short.Obstacle (combined (Babai.Alt.A n) k) ξ g

end FromSeed
end

#print axioms FromSeed.readMotion
#print axioms FromSeed.readRadius
#print axioms FromSeed.readEarly
#print axioms FromSeed.logLarger
#print axioms FromSeed.sameFixed
#print axioms FromSeed.noFixed
#print axioms FromSeed.logEarly
#print axioms FromSeed.smallLog
#print axioms FromSeed.canReadPowers
#print axioms FromSeed.powerCost
#print axioms FromSeed.cheapLaw
#print axioms FromSeed.allLetters
#print axioms FromSeed.generateAll
#print axioms FromSeed.readBudget
