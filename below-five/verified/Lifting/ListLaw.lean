import Lifting.WalkSupport
import Ten.TransportCosts
import Subset.Step14

/-!
# At any input level, a fixed gap suffices after charging every draw
-/
open Real Equiv Filter Finset Babai.Alt Vtlean.NonVN
open Ten.Passage.Chain
open Diameter250.Faster.Independent
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k t j : ℕ} {R S H δ : ℝ} {D : Ten.Law.Gauge (A n)}
    {p : Ten.Law (A n)} {μ ν : Law (A n)} {Z B : Finset (A n)} {g : A n}

open PowerBase

def GapCost (n : ℕ) (δ : ℝ) :=
  2*(walkReps n:ℝ) ≤ listCost n ∧
    ∀ k ≤ Ten.Start.first n, 11*(k:ℝ)*log (n:ℝ) ≤ (walkReps n:ℝ)*(δ/2)

theorem lawOfGap (hn : 1 ≤ n) (fin : Ten.Start.first n ≤ n) (hk : k ≤ Ten.Start.first n)
    (r : 0 ≤ R) (one : δ ≤ 1) (price : GapCost n δ)
    (u : μ.support ⊆ lettersAt D (2*R))
    (gap : Gap (BuildWalk.step μ) (Tuples n k) δ) :
    Tuned D (listCost n*R) k := by
  let W := BuildWalk.step μ
  have rev : PowerBase.Symm W := BuildWalk.reversible μ
  have half : Gap (M W W) (Tuples n k) (δ/2) := by
    intro f hf
    rw [PowerMix.D_M]
    have g : δ * Babai.energy f ≤ PowerBase.D W f := gap f hf
    linarith only [g]
  have upper : δ/2 ≤ 1 := by linarith only [one]
  have decay := PowerBridge.damps (PowerMix.M_symm rev rev) (PowerMix.M_pos W W) upper half
  have law := PowerRepeat.repeat_mixes hn (hk.trans fin) upper decay (price.2 k hk)
  have s := stepLetters (by positivity) u
  refine ⟨_,tableSupport (widenLetters (walkLetters
    (lazyLetters (by positivity) s) (walkReps n)) ?_),tableMix law⟩
  rw [show (walkReps n:ℝ)*(2*R) = 2*(walkReps n:ℝ)*R by ring]
  exact mul_le_mul_of_nonneg_right price.1 r

theorem manyLists :
    ∀ᶠ n : ℕ in atTop, ∀ D : Ten.Law.Gauge (A n), FromLists D := by
  filter_upwards [eventually_ge_atTop 672,Ten.Start.firstSize,
    walkBound (by norm_num : (0:ℝ)<1/896)] with n hn fit z
  intro D k R H Z r list jump tuned
  obtain ⟨hk,kt,m,η,tm,big,matchSize,price,ratio⟩ := jump
  obtain ⟨b,s,atom,motion⟩ := drawList list
  obtain ⟨V,v,law⟩ := pointwise tuned
  have gap := WeightedGap.gap_law hn hk (by omega) kt tm big matchSize atom motion
    price ratio law
  apply lawOfGap (by omega) fit.2.1 le_rfl r (by norm_num : (1:ℝ)/896 ≤ 1) z _ gap
  rw [two_mul]
  exact productLetters s v

end StartLaw
end

#print axioms StartLaw.lawOfGap
#print axioms StartLaw.manyLists

/-!
## From arbitrary pair laws to the fixed degree and the growing degree
-/
open Real Equiv Filter Finset Babai.Alt Vtlean.NonVN
open Ten.Passage.Chain
open Diameter250.Faster.Independent
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k t j : ℕ} {R S H δ : ℝ} {D : Ten.Law.Gauge (A n)}
    {p : Ten.Law (A n)} {μ ν : Law (A n)} {Z B : Finset (A n)} {g : A n}

open PowerBase

def settings : ShortTest.Settings where
  power := 0.00000001
  motion := 1/5
  pos := by norm_num
  moved := by norm_num
  bound := by norm_num

theorem shortLists :
    ∀ᶠ n : ℕ in atTop, ∀ D : Ten.Law.Gauge (A n), FromPairs D := by
  obtain ⟨δ,pos,one,good⟩ := ShortLists.fixed settings fixedK
  filter_upwards [eventually_ge_atTop 4,Ten.Start.firstSize,targetBelow,
    walkBound pos,good] with n hn fit t price step
  intro D R Z r list tuned
  obtain ⟨b,s,atom,motion⟩ := drawList list
  obtain ⟨V,v,law⟩ := pointwise tuned
  have gap : Gap (W₀ b V) (Tuples n fixedK) δ := by
    apply step
    refine ⟨fun g => (atom g).trans ?_,?_,law⟩
    · change exp (-(allowance n)) ≤ exp (-(allowance n)/10)
      apply exp_le_exp.mpr
      have h : 0 ≤ allowance n := by unfold allowance;positivity
      linarith only [h]
    intro g hg x hx ne
    change (1/5:ℝ) * n ≤ _
    linarith only [motion g hg x hx ne]
  apply lawOfGap (by omega) fit.2.1 t.2.le r one price _ gap
  exact widenLetters (BuildWalk.half_support s v) (by linarith only [r])

theorem volumes : ∀ᶠ n : ℕ in atTop, OnVolumes n := by
  filter_upwards [shortLists,manyLists] with n k g
  exact fun {D} _ => ⟨k D,g D⟩

end StartLaw
end

#print axioms StartLaw.shortLists
#print axioms StartLaw.volumes
