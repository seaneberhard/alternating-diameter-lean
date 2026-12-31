import Copies.Supply
import Batch.Ledger

/-!
# Enough elements of the normal subgroup survive arbitrary pins
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}
open Ten.Passage.Reduce Ten.Law Vtlean.NonVN
variable {q : ℕ} {B p : ℝ} {d : Gauge (A n)} {S : Finset H}

open ShortNormal Pinned

def allowed (H : Subgroup (A n)) (d : Gauge (A n)) (p : ℝ) (P : Finset (Fin n)) :=
  {g | g ∈ H ∧ g ∈ moves d ((n:ℝ)^(p+0.0005)) P}

def Plenty (H : Subgroup (A n)) (d : Gauge (A n)) (p : ℝ) :=
  ∀ P : Finset (Fin n), (P.card:ℝ) ≤ (log (n:ℝ))^(2.996:ℝ) →
    num n 3.998 ≤ (Fintype.card (allowed H d p P):ℝ)

theorem abundance (hn : 1 ≤ n) (pos : 1 ≤ ShortNormal.low n)
    (cap : ShortNormal.low n + ShortNormal.low n ≤ (n:ℝ)^(0.0005:ℝ))
    (fast : Fast S d p) (rich : SeriesCost.Wealth S n) : Plenty H d p := by
  obtain ⟨W,c,t⟩ := initial_set hn fast pos cap
  intro P size
  let T := allowed H d p P
  have inc : ∀ v ∈ (W:Set (A n)), ∀ u ∈ (W:Set (A n)), pins (points P) (v⁻¹*u) → v⁻¹*u ∈ T := by
    intro v hv u hu pin
    refine ⟨H.mul_mem (H.inv_mem (t v hv).1) (t u hu).1,?_,lists.mp pin⟩
    have z := d.triangle v⁻¹ u
    rw [d.rev] at z
    linarith only [z,(t v hv).2.2,(t u hu).2.2]
  have step := countPoints (points P) inc
  have eq (U : Set (A n)) (e : (W:Set (A n)) = U) : W.card = Fintype.card U := by
    rw [← Fintype.card_coe W]
    exact Fintype.card_congr (Equiv.cast (congrArg (fun Z : Set (A n) => ↥Z) e))
  have le : (ball S (ShortNormal.low n)).card ≤ n^P.card * Fintype.card T :=
    c.ge.trans ((eq _ rfl).le.trans step)
  have le' : ((ball S (ShortNormal.low n)).card:ℝ) ≤ (n:ℝ)^P.card*(Fintype.card T:ℝ) :=
    by exact_mod_cast le
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^P.card by positivity)
  apply le_trans _ le'
  apply (log_le_log_iff (by unfold num; positivity) (Vtlean.NonVN.card_pos _ _)).mp
  rw [num,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  exact rich _ size

theorem plenty (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {H K : Subgroup (A n)} {m q : ℕ} {B p : ℝ}
      {X : Finset (Fin n)} {d : Gauge (A n)}, Sample H K m q B X →
      Tests d p B → Marking H d p → Plenty H d p := by
  filter_upwards [growth series,radii,subpower (by norm_num : (0:ℝ) < 0.0005),
    eventually_ge_atTop 1] with n supply u v hn
  intro H K m q B p X d sample tests mark
  have bound : ShortNormal.lower n ≤ num n 0.9999 := by
    rw [ShortNormal.lower,num,exp_le_exp]
    linarith only [rpow_nonneg (log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))) (0.9999:ℝ)]
  obtain ⟨S,fast,w⟩ := supply sample tests mark
  exact abundance hn u.1 (u.2.trans (bound.trans v)) fast w

#print axioms abundance
#print axioms plenty
end Copies
end
