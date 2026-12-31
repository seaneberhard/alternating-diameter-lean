import Ten.TraceParameters
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Ten.MovingBalls
import Ten.InvolutionTrace

/-!
# Passing from separated volume back to a trace estimate

The family and the original law may depend on the vector. The
initial law need only have a bound in mean square.
-/

open Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n a t d : ℕ} {G E : Type*} [Fintype G] [Nonempty G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Subgroup (Perm (Fin n))}
    (ρ : Acting L E) (ξ : E) {R W : ℝ}
theorem reloadTrace (hn : 2 ≤ n) (pow : n ≤ 2^a) (ha : 1 ≤ a)
    (height : 102400*a^2 ≤ t) (td : t ≤ d) (small : 1000*d ≤ n) (few : 2*d^2 ≤ n)
    (P : Law L) (start : Twist.traceAt P.gram.w (fun g : L => g.val) t 1 ≤ 3)
    (old : ρ.rmsSq ξ P.gram ≤ W) (rms : R^2 ≤ W)
    (u : G → L) (close : ∀ i, (ρ.gauge ξ).dist (u i) ≤ R)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i).val (u j).val ≤ 55*n)
    (volume : (n:ℝ)^(3*d) ≤ Fintype.card G) :
    AtTrace ρ ξ d (stepFactor a t d * W) := by
  let _ : NeZero n := ⟨by omega⟩
  have s := fitSetup hn pow ha height td (by omega : d ≤ n)
  have c := s.verify volume small few blockFits
  let p := oldTime a
  let m := newTime d (blockCount a t)
  refine ⟨(mixedLaw u (P.gram.power p)).halfLaw m,?_⟩
  rw [Law.halfGram,Law.powerTrace]
  exact ⟨reused P u (by omega) start moves c,
    (newCost ρ ξ P u close old p m).trans (stepBound s height rms)⟩

theorem reloadFromTwo (hn : 2 ≤ n) (pow : n ≤ 2^a) (ha : 1 ≤ a)
    (height : 102400*a^2 ≤ t) (td : t ≤ d) (small : 1000*d ≤ n) (few : 2*d^2 ≤ n)
    (start : AtTrace ρ ξ t W) (rms : R^2 ≤ W)
    (u : G → L) (close : ∀ i, (ρ.gauge ξ).dist (u i) ≤ R)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i).val (u j).val ≤ 55*n)
    (volume : (n:ℝ)^(3*d) ≤ Fintype.card G) :
    AtTrace ρ ξ d (stepFactor a t d * W) := by
  obtain ⟨P,tr,old⟩ := start
  exact reloadTrace ρ ξ hn pow ha height td small few P
    (tr.trans (by norm_num)) old rms u close moves volume

end Ten.Reload
end

/-!
## The initial trace length and the polylogarithmic factor
-/

noncomputable section
namespace Ten.Reload

variable {a b c d i m n p t : ℕ} {x y : ℝ} {k l j : ℤ}
open Real

def digits (n : ℕ) := Nat.log 2 n + 1

theorem covers (n : ℕ) : n ≤ 2 ^ digits n := (Nat.lt_pow_succ_log_self (by decide) n).le

theorem cheapLog : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem highLog (hn : 4 ≤ n) : 1 ≤ log n := by
  have le : (2:ℝ)^2 ≤ n := by norm_num; exact_mod_cast hn
  have e := log_le_log (by norm_num) le
  rw [log_pow] at e
  norm_num at e
  linarith only [e,cheapLog]

theorem digitsLe (hn : 4 ≤ n) : (digits n:ℝ) ≤ 3*log n := by
  have h0 : n ≠ 0 := by omega
  have le : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 h0
  have e := log_le_log (by positivity) le
  rw [log_pow] at e
  rw [digits,Nat.cast_add,Nat.cast_one]
  linarith only [e,highLog hn,mul_le_mul_of_nonneg_left cheapLog
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

theorem initialSize (hn : 4 ≤ n) (start : (1000*log n)^2 ≤ t) :
    102400 * digits n ^ 2 ≤ t := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (digitsLe hn) 2
  have q : 102400*(digits n:ℝ)^2 ≤ t := by
    nlinarith only [start,h,sq_nonneg (log n)]
  exact_mod_cast q

theorem priceLog (hn : 4 ≤ n) :
    stepFactor (digits n) t d ≤ 10^13 * (log n)^5*d/t := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (digitsLe hn) 5
  have l : 0 ≤ (log n)^5 := pow_nonneg (zero_le_one.trans (highLog hn)) _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [h,l]

end Ten.Reload
end

/-!
## When volume is supplied by short displacements

Failure of separation gives a nonidentity element moving strictly
less than 45 percent of the letters at twice the radius.
-/

open Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n a t d : ℕ} {G E : Type*} [Fintype G] [Nonempty G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Subgroup (Perm (Fin n))}
    (ρ : Acting L E) (ξ : E) {R W : ℝ}
open Ten.Involution

def SmallAt (D : Law.Gauge L) (R : ℝ) :=
  ∃ g : L, g ≠ 1 ∧ D.dist g ≤ R ∧ 55*n < 100*fixedCount (Fin n) g

theorem agreement (g h : L) :
    agreeCount g.val h.val = fixedCount (Fin n) (h⁻¹*g) := by
  unfold agreeCount fixedCount
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  exact Ten.Involution.eq_iff h g x

omit [Fintype G] [Nonempty G] in
theorem separated {D : Law.Gauge L} (no : ¬SmallAt D (2*R))
    (u : G → L) (inj : Function.Injective u) (close : ∀ i, D.dist (u i) ≤ R)
    (i j : G) (ne : i ≠ j) : 100*agreeCount (u i).val (u j).val ≤ 55*n := by
  rw [agreement]
  by_contra! too
  apply no
  refine ⟨_,fun h => ne (inj (inv_mul_eq_one.mp h).symm),?_,too⟩
  apply (D.triangle _ _).trans
  rw [D.rev,two_mul]
  exact add_le_add (close _) (close _)

end Ten.Reload
end

/-!
## The finite volume-to-trace implication

The displacement cost is stated in mean square. No limit or
asymptotic notation is required for this form of the estimate.
-/

open Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n a t d : ℕ} {G E : Type*} [Fintype G] [Nonempty G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Subgroup (Perm (Fin n))}
    (ρ : Acting L E) (ξ : E) {R W : ℝ}
open Real Ten.Centres

def overhead (n t d : ℕ) := 10^13 * (log n)^5*d/t

theorem withVolume (hn : 4 ≤ n) (base : (1000*log n)^2 ≤ t)
    (td : t ≤ d) (small : 1000*d ≤ n) (few : 2*d^2 ≤ n)
    (P : Law L) (start : Twist.traceAt P.gram.w (fun g : L => g.val) t 1 ≤ 3)
    (old : ρ.rmsSq ξ P.gram ≤ W) (rms : R^2 ≤ W)
    (V : Finset L) (close : ∀ g ∈ V, (ρ.gauge ξ).dist g ≤ R)
    (volume : (n:ℝ)^(3*d) ≤ V.card) (no : ¬SmallAt (ρ.gauge ξ) (2*R)) :
    AtTrace ρ ξ d (overhead n t d * W) := by
  have pn : 0 < n := by omega
  have pv : (0:ℝ) < V.card := lt_of_lt_of_le (by positivity) volume
  let _ : Nonempty ↥V := (card_pos.mp (Nat.cast_pos.mp pv)).to_subtype
  have c (i : ↥V) : (ρ.gauge ξ).dist i.val ≤ R := close _ i.property
  refine AtTrace.weaken (reloadTrace ρ ξ (by omega) (covers n) (Nat.succ_pos _)
    (initialSize hn base) td small few P start old rms (fun i : ↥V => i.val) c
    (separated no _ Subtype.val_injective c) (by simpa using volume)) ?_
  exact mul_le_mul_of_nonneg_right (priceLog hn) ((sq_nonneg R).trans rms)

theorem fromVolume (hn : 4 ≤ n) (base : (1000*log n)^2 ≤ t)
    (td : t ≤ d) (small : 1000*d ≤ n) (few : 2*d^2 ≤ n)
    (start : AtTrace ρ ξ t W) (rms : R^2 ≤ W)
    (V : Finset L) (close : ∀ g ∈ V, (ρ.gauge ξ).dist g ≤ R)
    (volume : (n:ℝ)^(3*d) ≤ V.card) :
    SmallAt (ρ.gauge ξ) (2*R) ∨ AtTrace ρ ξ d (overhead n t d * W) := by
  obtain ⟨P,tr,old⟩ := start
  exact or_iff_not_imp_left.mpr fun no => withVolume ρ ξ hn base td small few P
    (tr.trans (by norm_num)) old rms V close volume no

theorem fromZone (hn : 4 ≤ n) (base : (1000*log n)^2 ≤ t)
    (td : t ≤ d) (small : 1000*d ≤ n) (few : 2*d^2 ≤ n)
    (start : AtTrace ρ ξ t W) (rms : R^2 ≤ W)
    (volume : (n:ℝ)^(3*d) ≤ (zone ρ ξ R).card) :
    SmallAt (ρ.gauge ξ) (2*R) ∨ AtTrace ρ ξ d (overhead n t d * W) :=
  fromVolume ρ ξ hn base td small few start rms (zone ρ ξ R)
    (fun _ h => (mem_filter.mp h).2) volume

end Ten.Reload
end

#print axioms Ten.Reload.reloadTrace
#print axioms Ten.Reload.reloadFromTwo
#print axioms Ten.Reload.covers
#print axioms Ten.Reload.digitsLe
#print axioms Ten.Reload.initialSize
#print axioms Ten.Reload.priceLog
#print axioms Ten.Reload.agreement
#print axioms Ten.Reload.separated
#print axioms Ten.Reload.withVolume
#print axioms Ten.Reload.fromVolume
#print axioms Ten.Reload.fromZone
