import Reduction.AgreeFixed
import Reduction.OverlapScale
import Reduction.OverlapLocal

/-! The agreement gap need only pay for the lists and the quotient records.
It is allowed to be a vanishing fraction of the volume. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

open Decoder Overlap
variable {k : ℕ} {η γ D₀ : ℝ} {g : A n}

def expense (S : Finset (A n)) (r : ℝ) (k : ℕ) :=
  (k:ℝ)*log n + (volume S (36*r) - volume S r)

/-- At fixed ρ = .02 the proof uses 801 independent tests. -/
def testRate (a : ℝ) := exponent (a/3204) (2/100)

def listCost (η : ℝ) := 1000 * ((times (η/40):ℝ))^2 / (η/40)
def gapCost (η : ℝ) := (32*801)*listCost η

theorem gap_pos (ep : 0 < η) : 0 < gapCost η := by
  have p := times_pos (show 0 < η/40 by positivity)
  unfold gapCost listCost
  positivity

private lemma pays {D : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a)
    (cap : ClusterBound (ball S r) ((n:ℝ)^(1-a)) (exp (volume S r - D))) :
    D ≤ volume S r := by
  have f : close ((n:ℝ)^(1-a)) (1 : A n) 1 := by
    unfold close
    simp only [filter_true,card_univ,Fintype.card_fin]
    exact (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (show 1-a ≤ 1 by linarith)).trans_eq (rpow_one _)
  have small : ({1} : Finset (A n)) ⊆ ball S r := singleton_subset_iff.mpr (one_ball _ _)
  have t := cap _ small (by simpa only [mem_singleton,forall_eq] using f)
  rw [card_singleton,Nat.cast_one,one_le_exp_iff] at t
  exact sub_nonneg.mp t

/-- No separate slow growth assumption is needed if the gap is measured
in units of k log n plus the logarithmic growth. -/
theorem funded_by_gap (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : 1 ≤ log (n:ℝ))
    (hr : 0 ≤ r) (ha : 0 ≤ a) (ep : 0 < η) (tiny : 160000*η ≤ 1)
    (cap : ClusterBound (ball S r) ((n:ℝ)^(1-a))
      (exp (volume S r - gapCost η * expense S r k))) :
    ∃ θ, 0 < θ ∧ Funded S r k η θ ∧
      ClusterBound (ball S r) ((n:ℝ)^(1-a)) (exp ((1-32*801*θ)*volume S r)) := by
  have dg : 0 ≤ volume S (36*r) - volume S r :=
    sub_nonneg.mpr (volume_le (ball_mono (by linarith)))
  have pos : 0 < expense S r k :=
    add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hk) (zero_lt_one.trans_le hl)) dg
  have vol := (mul_pos (gap_pos ep) pos).trans_le (pays hn ha cap)
  let θ := listCost η * expense S r k / volume S r
  have len := times_pos (show 0 < η/40 by positivity)
  have lc : 0 < listCost η := by unfold listCost; positivity
  have eq : θ * volume S r = listCost η * expense S r k := div_mul_cancel₀ _ vol.ne'
  refine ⟨θ,by unfold θ; positivity,
    ⟨len,hk,by positivity,by linarith,hl,dg,?_⟩,?_⟩
  · rw [eq,listCost,← mul_assoc,mul_div_cancel₀ _ (show η/40 ≠ 0 by positivity)]
    exact le_rfl
  · rw [show (1-32*801*θ)*volume S r = volume S r - gapCost η * expense S r k by
      unfold gapCost
      linarith only [eq]]
    exact cap

theorem gap_step (hn : 4 ≤ n) (hk : 72 ≤ k) (hl : 1 ≤ log (n:ℝ))
    (hr : 0 ≤ r) (ha : 0 < a) (ha1 : a ≤ 1)
    (ep : 0 < η) (tiny : 160000*η ≤ 1) (gain : 640*η ≤ testRate a)
    (room : 8 ≤ (n:ℝ)^((a/3204)*(2/100)/2))
    (cfg : Setup n k (k/4) η γ (tailRate (2/100)) (tailRate γ)) (start : start n ≤ k)
    (lists : ListData S r g) (base : Level S r k)
    (cap : ClusterBound (ball S r) ((n:ℝ)^(1-a))
      (exp (volume S r - gapCost η * expense S r k))) :
    Level S ((Overlap.repetitions (η/4):ℝ)*(2*(Overlap.repetitions (η/4):ℝ)+1)*r) (2*k) := by
  obtain ⟨θ,pt,funds,small⟩ := funded_by_gap cfg.one (by omega) hl hr ha.le ep tiny cap
  obtain ⟨i,peak⟩ := peak_exists g cfg.one
  obtain ⟨f⟩ := list_forecast cfg start hr lists funds peak
  have hf := peak.many (size_room cfg start funds.scale).2
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one) (by linarith [cfg.base]))
  refine from_forecast hk hr cfg.one ep tiny gain pt.le cfg.room hf f ?_ base
  obtain ⟨kn,μ,hm⟩ := base
  have mix := (marginal hm kn (show 2 ≤ k by omega)).weaken (half_precision kn (by omega))
  have v : volume S (4*r) ≤ volume S (36*r) := volume_le (ball_mono (by linarith))
  have z := mul_nonneg pt.le (volume_nonneg S r)
  intro h lo hi J sub big hj
  refine fixed_tail (m:=800) hn hr ha ha1 mix small (by norm_num) (by norm_num)
    (by norm_num) (by push_cast; ring) room (by positivity) (by push_cast; linarith)
    (by linarith [funds.tail.1]) (by omega) (by omega) ?_ sub hj big
  have al := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (show h ≤ k by omega))
    (zero_le_one.trans hl)
  linarith only [funds.tail.2,al,z]

end Babai.Alt.Agreement
end
