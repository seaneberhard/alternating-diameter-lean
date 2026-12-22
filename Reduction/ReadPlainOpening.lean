import Reduction.ReadPlainLogRun
import Reduction.ReadPlainDistance
import Reduction.ReadPlainPinBridge
import Reduction.ReadPlainVariance
import Reduction.ReadPlainSupport
import Reduction.ReadLiftFirst

/-!
§§3–4. For arbitrary permutation generators, pass from a transitive
action on a billion letters at a time to the logarithmic law. The initial
radius pays for pinning. At each new level we use the current law for the
grid, variance, and final row tests. No hypothesis about a sparse relation remains.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.LogRun
open Classical
open Slot (Listing flat flat_mean)
open Babai.Alt.Reading.LogRun (height jump travel tall jump_bounds jump_room)

variable {n k t a : ℕ} {S : Finset (Perms n)} {R r d : ℝ} {μ : Law (ball S r)}

private lemma height_left (n k : ℕ) : 100000 * height n k ≤ (k:ℝ) := by
  unfold height
  linarith only [min_le_left (k:ℝ) (log (n:ℝ))]

private lemma height_right (n k : ℕ) : 100000 * height n k ≤ log (n:ℝ) := by
  unfold height
  linarith only [min_le_right (k:ℝ) (log (n:ℝ))]

private lemma jump_height (n k K : ℕ) (h : 10000 ≤ height n k) :
    (jump n K k:ℝ) ≤ height n k :=
  (Nat.cast_le.mpr (min_le_left ⌊height n k⌋₊ (K-k))).trans
    (Nat.floor_le (by linarith only [h]))

section
variable [NeZero n]

/-- Convert the variance estimate for injective lists to the decay
estimate on the previous marginal. -/
private lemma prior_deviation [Nonempty (Tuples n t)] (h : Plain.Arena S R r k μ)
    (hk : 1000000000 ≤ k) (short : k < Boot.first n)
    (atMost : t ≤ k + jump n (Boot.first n) k)
    (hc : ¬ Concentration S r (levelEta k t (height n k) (log (n:ℝ))) t)
    (g : Tuples n t → ℝ)
    (hg : Admissible S r (levelEta k t (height n k) (log (n:ℝ))) g) :
    (flat (Tuples n t)).mean (fun y => |g y - 1|) ≤ exp (-19*height n k) := by
  have hh := tall h.toLarge hk
  obtain ⟨_,top,rat⟩ := jump_bounds h.toLarge hk short
  have size := (Nat.cast_le.mpr atMost).trans (jump_room h.toLarge hk short
    (Boot.first_stage h.toLarge).top)
  refine Plain.noConcentration_L1 hh (by linarith only [h.toLarge.L]) hc ?_ g hg
  intro f unit stable
  simp only [flat_mean]
  apply Plain.variance_small h (atMost.trans top) (by norm_num; exact hh)
    (height_left n k) (by omega) size f unit
  intro w hw X
  rw [abs_sub_comm]
  exact stable w hw X

/-- At any level in this jump, the column construction and final
separation test use a valid number of pins. -/
private lemma no_trimmed (h : Plain.Arena S R r k μ) (hk : 1000000000 ≤ k)
    (short : k < Boot.first n) (lo : k < t) (hi : t ≤ k + jump n (Boot.first n) k)
    {G U : Listing n t → Prop} (trim : Trimmed S r G U d) : False := by
  obtain ⟨a,rfl⟩ : ∃ a, t = a+2 := ⟨t-2,by omega⟩
  have hh := tall h.toLarge hk
  obtain ⟨_,top,rat⟩ := jump_bounds h.toLarge hk short
  have hstep := jump_height n k (Boot.first n) hh
  have reach : min (a:ℝ) (log (n:ℝ)) ≤ 100002 * height n k := by
    have aa : (a:ℝ) ≤ k + (jump n (Boot.first n) k:ℝ) := by
      rw [←Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)
    rcases le_total (k:ℝ) (log (n:ℝ)) with small|large
    · have eq : 100000 * height n k = (k:ℝ) := by
        rw [height,min_eq_left small]
        ring
      linarith only [aa,eq,hstep,hh,min_le_left (a:ℝ) (log (n:ℝ))]
    have eq : 100000 * height n k = log (n:ℝ) := by
      rw [height,min_eq_right large]
      ring
    linarith only [eq,hh,min_le_right (a:ℝ) (log (n:ℝ))]
  exact Plain.impossible_trim h lo (hi.trans top) (by omega) hh (height_left n k)
    (height_right n k) reach trim

/-- A first concentration would give a trimmed relation and therefore
contradict row separation. Apply the distance estimate at the target. -/
theorem next_transport (h : Plain.Arena S R r k μ) (hk : 1000000000 ≤ k)
    (short : k < Boot.first n) :
    Plain.Reach S (travel n k * r) (k + jump n (Boot.first n) k) := by
  let j := jump n (Boot.first n) k
  have hn := h.toLarge
  have hh := tall hn hk
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have hr := zero_le_one.trans h.rad
  have size : ((k+j:ℕ):ℝ) ≤ exp (height n k / 10) :=
    jump_room hn hk short (Boot.first_stage hn).top
  have room : k+j+2 ≤ n :=
    hn.room ((jump_bounds hn hk short).2.1.trans (Boot.first_stage hn).top)
  have ne : Nonempty (Tuples n (k+j)) := ⟨Fin.castLEEmb (by omega)⟩
  have no : ¬ Concentration S r (levelEta k (k+j) (height n k) (log (n:ℝ))) (k+j) := by
    intro bad
    have seed := Plain.via_law h.level (by omega)
    obtain ⟨t,kt,tj,_,ht,ht1,hc,f,u,p,witness⟩ :=
      Plain.firstCubicWitness (j:=j) room hh hl hr seed ⟨k+j,by omega,le_rfl,ne,bad⟩
    have hL : height n k ≤ log (n:ℝ) := by linarith only [hh,height_right n k]
    have sz := (Nat.cast_le.mpr tj).trans size
    obtain ⟨_,d,_,_,trim⟩ := Plain.Pruning.first_level kt hh hL sz witness
      (prior_deviation h hk short (Nat.le_of_succ_le tj) hc)
    exact no_trimmed h hk short (by omega : k < t+1) tj trim
  exact Plain.distance_transport (k:=k) (j:=j) hr hh hl
    (jump_height n k (Boot.first n) hh) size
    (prior_deviation h hk short le_rfl no)

end

#print axioms next_transport

end Babai.Alt.Reading.Plain.LogRun
end
