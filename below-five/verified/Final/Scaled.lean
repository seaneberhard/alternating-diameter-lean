import Ten.TrainingReduction
import Lifting.ActualLift

/-!
# Changing the normalization of one fixed test vector
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace Conclude
variable {n k : ℕ} {g : Babai.Alt.A n} {ξ : SumSpace (Babai.Alt.A n) k} {μ : Law (Babai.Alt.A n)}

abbrev motion (ξ : SumSpace (Babai.Alt.A n) k) := (combined (Babai.Alt.A n) k).gauge ξ

def scaled (ξ : SumSpace (Babai.Alt.A n) k) := ((n:ℝ)^(1.572:ℝ))⁻¹ • ξ

theorem readMotion (ξ : SumSpace (Babai.Alt.A n) k) (a : Babai.Alt.A n) :
    (motion (scaled ξ)).dist a = (motion ξ).dist a / (n:ℝ)^(1.572:ℝ) := by
  change ‖(combined (Babai.Alt.A n) k).act a (scaled ξ) - scaled ξ‖ = ‖(combined (Babai.Alt.A n) k).act a ξ - ξ‖ / _
  rw [scaled,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv,mul_comm]

theorem readRadius (np : 0 < (n:ℝ)) {a : Babai.Alt.A n}
    (h : (motion (scaled ξ)).dist a ≤ (n:ℝ)^(0.51275:ℝ)) :
    (motion ξ).dist a ≤ (n:ℝ)^(2.08475:ℝ) := by
  rw [readMotion,div_le_iff₀ (by positivity),← rpow_add np,
    show (0.51275:ℝ)+1.572=2.08475 by norm_num] at h
  exact h

theorem sameFixed (a : Babai.Alt.A n) :
    Ten.Passage.Reduce.F a = ((fixed a).card:ℝ) := by
  have eq : Ten.Passage.Reduce.fixed a = fixed a := by
    ext i
    rw [Ten.Passage.Reduce.memFixed,mem_fixed]
  rw [Ten.Passage.Reduce.F,eq]

theorem readEarly (np : 0 < (n:ℝ)) {a : Babai.Alt.A n}
    (h : (motion (scaled ξ)).dist a ≤ (n:ℝ)^(0.47955:ℝ)) :
    (motion ξ).dist a ≤ (n:ℝ)^(2.05155:ℝ) := by
  rw [readMotion,div_le_iff₀ (by positivity),← rpow_add np,
    show (0.47955:ℝ)+1.572=2.05155 by norm_num] at h
  exact h

theorem noFixed (np : 0 < (n:ℝ)) (h : Obstacle (combined (Babai.Alt.A n) k) ξ g)
    {a : Babai.Alt.A n} (bound : (motion (scaled ξ)).dist a ≤ (n:ℝ)^(0.51275:ℝ))
    (good : Timely (combined (Babai.Alt.A n) k) ξ a) (ne : a ≠ 1) :
    ((fixed a).card:ℝ) < (n:ℝ)^(0.524:ℝ) := by
  rw [← sameFixed]
  exact h.fixed a (readRadius np bound) good ne

theorem inZone {L : Subgroup (Equiv.Perm (Fin n))} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Ten.Acting L E} {y : E} {t : L} {r : ℝ}
    (s : (a.gauge y).dist t ≤ r) : t ∈ Ten.Centres.zone a y r :=
  mem_filter.mpr ⟨mem_univ _,s⟩

theorem logLarger (np : 0 < (n:ℝ)) {B : Finset (Babai.Alt.A n)} (one : 1 ∈ B)
    (bound : ∀ a ∈ B, (motion (scaled ξ)).dist a ≤ (n:ℝ)^(0.51275:ℝ)) :
    log (B.card:ℝ) ≤ log ((Ten.Centres.zone (combined (Babai.Alt.A n) k) ξ ((n:ℝ)^(2.08475:ℝ))).card:ℝ) := by
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨1,one⟩)) (Nat.cast_le.mpr _)
  apply card_le_card
  intro a ha
  exact inZone (readRadius np (bound a ha))

theorem logEarly (np : 0 < (n:ℝ)) {B : Finset (Babai.Alt.A n)} (one : 1 ∈ B)
    (bound : ∀ a ∈ B, (motion (scaled ξ)).dist a ≤ (n:ℝ)^(0.47955:ℝ)) :
    log (B.card:ℝ) ≤ log ((Ten.Centres.zone (combined (Babai.Alt.A n) k) ξ ((n:ℝ)^(2.05155:ℝ))).card:ℝ) := by
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨1,one⟩)) (Nat.cast_le.mpr _)
  apply card_le_card
  intro a ha
  exact inZone (readEarly np (bound a ha))

theorem smallLog (np : 0 < (n:ℝ)) (h : Obstacle (combined (Babai.Alt.A n) k) ξ g)
    {B : Finset (Babai.Alt.A n)} (one : 1 ∈ B)
    (bound : ∀ a ∈ B, (motion (scaled ξ)).dist a ≤ (n:ℝ)^(0.47955:ℝ)) :
    log (B.card:ℝ) < (n:ℝ)^(0.0158:ℝ) := by
  exact lt_of_le_of_lt (logEarly np one bound) h.volume.1

theorem canReadPowers (h : Obstacle (combined (Babai.Alt.A n) k) ξ g) (j : ℕ)
    (hj : 0 < j) (le : j ≤ 10000*n) :
    ((fixed (g^j)).card:ℝ) ≤ (n:ℝ)^(0.5265:ℝ) := by
  rw [← sameFixed]
  exact h.powers _ hj le

end Conclude
end

/-!
## The norm and support estimates for the rescaled training law
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace Conclude
variable {n k : ℕ} {g : Babai.Alt.A n} {ξ : SumSpace (Babai.Alt.A n) k} {μ : Law (Babai.Alt.A n)}

theorem powerCost (hn : Room n) (h : Obstacle (combined (Babai.Alt.A n) k) ξ g)
    {c : ℝ} (pos : 0 < c) (le : c ≤ (n:ℝ)^(0.56:ℝ)) (j : ℕ) :
    (motion (scaled ξ)).dist (g^j) ≤ 6 * (1 + (j:ℝ) / c) := by
  have np := hn.pos
  rw [readMotion]
  have h₁ : (motion ξ).dist (g^j) ≤ (j:ℝ)*(n:ℝ)^(1.012:ℝ) :=
    (Ten.Centres.powGauge _ _ _).trans (mul_le_mul_of_nonneg_left h.short (by positivity))
  have h₂ : (motion ξ).dist (g^j) / (n:ℝ)^(1.572:ℝ) ≤ (j:ℝ)/c := by
    rw [div_le_div_iff₀ (by positivity) pos]
    apply le_trans (mul_le_mul_of_nonneg_right h₁ pos.le)
    apply le_trans (mul_le_mul_of_nonneg_left le (by positivity))
    rw [mul_assoc,← rpow_add np,show (1.012:ℝ)+0.56=1.572 by norm_num]
  exact h₂.trans (by linarith only [show 0 ≤ (j:ℝ)/c by positivity])

theorem cheapLaw (hn : Room n)
    (s : μ.support ⊆ lettersAt (motion ξ) ((n:ℝ)^(1.012:ℝ))) :
    (∑ a, μ.mass a * (motion (scaled ξ)).dist a ^ 2) ≤ 4 := by
  calc
    _ ≤ ∑ a, μ.mass a := by
      apply sum_le_sum
      intro a _
      by_cases h : μ.mass a = 0
      · simp [h]
      apply mul_le_of_le_one_right (μ.mass_nonneg _) 
      have pos := hn.pos
      have left : 0 ≤ (motion (scaled ξ)).dist a := norm_nonneg _
      have right : (motion (scaled ξ)).dist a ≤ 1 := by
        rw [readMotion,div_le_iff₀ (by positivity),one_mul]
        exact ((letterMember a).mp (s (Law.mem_support.mpr h))).trans
          (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
      exact pow_le_one₀ left right
    _ = 1 := μ.sum_mass
    _ ≤ 4 := by norm_num

theorem allLetters (hn : Room n) {x : ℝ} (hx : 0 ≤ x) (a : Babai.Alt.A n) :
    a ∈ ball (univ : Finset (Babai.Alt.A n)) ((n:ℝ)^x) :=
  subset_ball (one_le_rpow hn.one.le hx) (mem_univ _)

theorem generateAll (n : ℕ) :
    Subgroup.closure ((univ : Finset (Babai.Alt.A n)) : Set (Babai.Alt.A n)) = ⊤ := by
  rw [Finset.coe_univ,Subgroup.closure_univ]

end Conclude
end

/-!
## Returning to the undirected diameter with the new budget
-/
open Real Filter Ten.Test Ten.Terminal Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace Conclude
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


def OrderInput :=
  ∀ᶠ n : ℕ in atTop, ∀ (D : Ten.Law.Gauge (Babai.Alt.A n)), LargeOrder D

def TrainingInput :=
  ∀ᶠ n : ℕ in atTop, ∀ k, ∀ ξ : SumSpace (Babai.Alt.A n) k, ∀ g : Babai.Alt.A n,
    ¬Obstacle (combined (Babai.Alt.A n) k) ξ g

theorem fromTraining (growth : WordGrowth) (orders : OrderInput) (train : TrainingInput) :
    Ten.Terminal.ProvedFor 5.628 := by
  rw [show (5.628:ℝ)=(2*5.1279+1)/2+0.0001 by norm_num]
  apply toDiameter (c:=0.024) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,isolate growth StartLaw.upgrade.{0},orders,train]
    with n hn step order stop
  intro S gen k ξ small
  apply readBudget hn
  by_contra bad
  obtain ⟨g,obstacle⟩ := step (genOfUnit gen small) (order _) bad
  exact stop k ξ g obstacle

end Conclude
end

/-!
## Converting the order witness back into a displacement bound
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace Conclude
variable {n k : ℕ} {g : Babai.Alt.A n} {ξ : SumSpace (Babai.Alt.A n) k} {μ : Law (Babai.Alt.A n)}

theorem foundOrder (hn : Room n)
    (read : ∀ S : Finset (Babai.Alt.A n), Level S 1 (start n) → ∃ g ∈ ball S 1, n^3 < orderOf g)
    (D : Ten.Law.Gauge (Babai.Alt.A n)) : LargeOrder D := by
  intro R hr h
  have room : Ten.Start.first n+2 ≤ n := hn.toLarge.room le_rfl
  obtain ⟨a,ha,order⟩ := read _ (StartLaw.oneLetter h room)
  refine ⟨a,order,?_⟩
  have z := StartLaw.readWord (D:=D) hr zero_le_one (fun x hx => (letterMember _).mp hx) ha
  simpa only [one_mul] using z

end Conclude
end

#print axioms Conclude.readMotion
#print axioms Conclude.readRadius
#print axioms Conclude.readEarly
#print axioms Conclude.logLarger
#print axioms Conclude.sameFixed
#print axioms Conclude.noFixed
#print axioms Conclude.logEarly
#print axioms Conclude.smallLog
#print axioms Conclude.canReadPowers
#print axioms Conclude.powerCost
#print axioms Conclude.cheapLaw
#print axioms Conclude.allLetters
#print axioms Conclude.generateAll
#print axioms Conclude.readBudget
#print axioms Conclude.fromTraining
#print axioms Conclude.foundOrder
