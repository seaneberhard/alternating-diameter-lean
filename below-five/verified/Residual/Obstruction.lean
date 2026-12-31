import Residual.Cycles
import Residual.Later

/-!
# A simultaneous obstruction and a concrete sufficient condition

Every metric in this statement is measured on the original generating
set and its inverses. The radius in the test representation need not
be bounded from below by the word metric.
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250 SimpleGraph
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open scoped Classical
noncomputable section
namespace ShortCycles
open FromSeed (motion)

variable {n k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k}

structure Counterexample (S : Set (A n)) (ξ : SumSpace (A n) k) : Prop where
  unit : ∀ g ∈ S, (motion ξ).dist g ≤ 1
  tests : Basic (combined (A n) k) ξ
  laterTests : Later (combined (A n) k) ξ
  periods : ∀ g, (motion ξ).dist g ≤ (n:ℝ)^(0.100:ℝ) → Cycles g

theorem obstruction (growth : WordGrowth) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
    (n:ℝ)^(4.798:ℝ) < ((mulCayley S).diam : ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, Counterexample S ξ := by
  filter_upwards [Ten.Terminal.fromInput (c:=0.024) (ε:=0.0001) (by norm_num)
    (by norm_num) (by norm_num),eventually_gt_atTop 0,
    Ten.Passage.Chain.Short.isolate growth StartLaw.upgrade.{0},FromSeed.trainingInput,
    fromQuarter growth StartLaw.upgrade.{0},Residual.basic.{0},Residual.cycles.{0},Residual.later.{0},
    Residual.arrange.{0},Conclude.orderInput,StartLaw.upgrade.{0}]
    with n done hn step stop start test classify late aid order lift
  intro S gen large
  by_contra absent
  apply large.not_ge
  rw [show (4.798:ℝ)=(2*4.2979+1)/2+0.0001 by norm_num]
  refine done _ (by norm_num) S ?_
  intro k ξ small
  apply FromSeed.readBudget hn
  by_contra bad
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have generated := Ten.Terminal.genOfUnit gen small
  have hard : Hard (combined (A n) k) ξ := ⟨le_rfl,fun z => bad (z.raise np (by norm_num))⟩
  obtain ⟨mov,op⟩ := start generated hard
  obtain ⟨p,r⟩ := op.base.ready (s:=1.11) np (by norm_num)
  have smallBudget : ¬Goal (combined (A n) k) ξ 4.2978 := fun z => bad (z.raise np (by norm_num))
  have aux := aid le_rfl smallBudget (order _) (lift generated hard mov op.seed) r
  have fixed := test le_rfl smallBudget aux
  refine absent ⟨k,ξ,small,fixed,late le_rfl smallBudget bad op aux,?_⟩
  intro g near
  exact classify fixed (le_of_not_gt fun long => stop k ξ g (step generated long near bad)) near

/-- The test counts letters whose cycles have a specified property. -/
def Witness (S : Set (A n)) :=
  ∃ w : List (A n), (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
    (w.length:ℝ) ≤ (n:ℝ)^(0.100:ℝ) ∧
      (n < orderOf w.prod ∨ (n:ℝ)^(0.5331:ℝ) < ((except w.prod).card:ℝ) ∨
        (n:ℝ)^(0.5191:ℝ) < ((offHalf w.prod).card:ℝ))

theorem incompatible (bad : Counterexample S ξ) : ¬Witness S := by
  rintro ⟨w,letters,cost,fail⟩
  have near : (motion ξ).dist w.prod ≤ (n:ℝ)^(0.100:ℝ) := by
    apply wordsInside
    refine ⟨w,?_,cost,rfl⟩
    have inside (a : A n) (ha : a ∈ S) : a ∈ unitSet (motion ξ) := by
      rw [← Finset.mem_coe, unitSet_eq]
      exact bad.unit _ ha
    intro a ha
    rcases letters a ha with h|h
    · exact .inl (inside _ h)
    · exact .inr (inside _ h)
  have h := bad.periods _ near
  exact fail.elim h.order.not_gt (fun e => e.elim h.short.not_gt h.other.not_gt)

def ProvedFor (e : ℝ) :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (A n), Subgroup.closure S = ⊤ → Witness S →
    ((mulCayley S).diam:ℝ) ≤ (C:ℝ)*(n:ℝ)^e ∧
    ∀ g : A n, ∃ w : List (A n), (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      (w.length:ℝ) ≤ (C:ℝ)*(n:ℝ)^e ∧ w.prod = g

theorem allSizes {e : ℝ} (he : 0 ≤ e)
    (large : ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ → Witness S →
      ((mulCayley S).diam:ℝ) ≤ (n:ℝ)^e) : ProvedFor e := by
  obtain ⟨N,high⟩ := large.exists_forall_of_atTop
  let total (n : ℕ) := ∑ S : Set (A n), (mulCayley S).diam
  let C := (∑ n ∈ range N, total n)+1
  have c : (1:ℝ) ≤ C := by exact_mod_cast (Nat.succ_pos (∑ n ∈ range N, total n))
  refine ⟨C,fun n S gen has => ?_⟩
  have result : ((mulCayley S).diam:ℝ) ≤ (C:ℝ)*(n:ℝ)^e := by
    by_cases h : N ≤ n
    · exact (high n h S gen has).trans (le_mul_of_one_le_left (by positivity) c)
    rcases n.eq_zero_or_pos with eq|pos
    · subst n
      have z : (mulCayley S).diam = 0 := diam_eq_zero.mpr (Or.inr inferInstance)
      rw [z,Nat.cast_zero]
      positivity
    have u : (mulCayley S).diam ≤ total n :=
      single_le_sum (f:=fun T : Set (A n) => (mulCayley T).diam)
        (fun _ _ => Nat.zero_le _) (mem_univ S)
    have t : total n ≤ ∑ j ∈ range N, total j :=
      single_le_sum (f:=total) (fun _ _ => Nat.zero_le _) (mem_range.mpr (not_le.mp h))
    have d : (mulCayley S).diam ≤ C := (u.trans t).trans (Nat.le_succ _)
    exact (Nat.cast_le.mpr d).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_rpow (by exact_mod_cast (show 1 ≤ n from pos)) he))
  refine ⟨result,fun g => ?_⟩
  obtain ⟨w,ok,len,prod⟩ := shortWord gen g
  exact ⟨w,ok,(Nat.cast_le.mpr len).trans result,prod⟩


theorem diameter (growth : WordGrowth) : ProvedFor 4.798 := by
  apply allSizes (by norm_num)
  filter_upwards [obstruction growth] with n force
  intro S gen has
  by_contra! high
  obtain ⟨k,ξ,bad⟩ := force S gen high
  exact incompatible bad has

end ShortCycles
end
#print axioms ShortCycles.obstruction
#print axioms ShortCycles.diameter
