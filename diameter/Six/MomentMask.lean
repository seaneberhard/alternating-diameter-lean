import Six.MomentPayment
import Six.TrainingLayers

/-!
# The actual unrestricted mask for a training row

Paper lines 1504–1515 and 3102–3151. When p=1/2 the first draw also
uses the original law. The second draw is always from the original law.
-/

noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.Training Six.RouteExitKernel.RandomPrefix
open Six.MomentCheapRow (eps)
open scoped Classical
namespace Six.MomentMask
variable {n d k i N : ℕ} {x : OnAlt.Vector n d} {ord : WalkState.Ordinary (A n)}
  {μ ν : Law (A n)} {r b c s p out : ℝ}

def prior (p : ℝ) (μ ν : Law (A n)) := if p = 0.5 then μ else ν
def mask (p : ℝ) (μ ν : Law (A n)) := asMean (prior p μ ν * μ)
def radius (p s : ℝ) := if p = 0.5 then 1 else s

theorem product {ε : ℝ} (mix : (asMean ν).Mixes (Tuples n i) ε) (μ : Law (A n)) :
    (asMean (ν*μ)).Mixes (Tuples n i) ε := by
  intro f hf a
  let g (y : A n) := (asMean ν).mean (fun u => f (u • (y • a)))
  have eq : (asMean (ν*μ)).mean (fun v => f (v • a)) = (asMean μ).mean g := by
    exact congrFun (AmplifyPower.act_mul ν μ f) a
  have up (y : A n) : g y ≤ ε * Babai.unif f + Babai.unif f :=
    sub_le_iff_le_add.mp (abs_le.mp (mix f hf (y • a))).2
  have lo (y : A n) : -(ε * Babai.unif f) + Babai.unif f ≤ g y :=
    le_sub_iff_add_le.mp (abs_le.mp (mix f hf (y • a))).1
  refine le_trans (le_of_eq (congrArg (fun y => |y - Babai.unif f|) eq)) ?_
  rw [abs_le,sub_le_iff_le_add,le_sub_iff_add_le]
  exact ⟨(asMean μ).lower _ _ (fun y _ => lo y),(asMean μ).cap _ _ (fun y _ => up y)⟩

theorem bounds (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊) :
    i ≤ k ∧ 2*i ≤ ⌊b*k⌋₊ ∧ k ≤ ⌊b*k⌋₊ ∧ ⌊b*k⌋₊ ≤ 2*k := by
  have pp : 0 ≤ p := by linarith only [row.p_low]
  have pb : 0 ≤ b := by linarith only [row.two_p_le,pp]
  have ik : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have kp := Nat.cast_nonneg (α:=ℝ) k
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp ?_,Nat.le_floor ?_,Nat.le_floor ?_,
    Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  · exact ik.trans (mul_le_of_le_one_left kp
      (by linarith only [row.two_p_le,row.b_le_c,row.c_sub_p]))
  · push_cast
    linarith only [ik,mul_le_mul_of_nonneg_right row.two_p_le kp]
  · exact le_mul_of_one_le_left kp (by linarith only [row.p_low,row.two_p_le])
  · push_cast
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right
      (by linarith only [row.two_p_le,row.b_le_c,row.c_sub_p]) kp)

theorem prior_mixes (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν) :
    (asMean (prior p μ ν)).Mixes (Tuples n (2*i)) (eps n k) := by
  obtain ⟨_,two,low,hi⟩ := bounds row ip
  have bk := MomentPayment.big hn hk
  have room := (MomentPayment.room hn small).1
  by_cases he : p = 0.5
  · rw [show prior p μ ν = μ from ite_eq_left he]
    have ik : (i:ℝ) ≤ p*k := by rw [ip,he]; exact Nat.floor_le (by positivity)
    exact marginal orig.2.2.2 (by omega)
      (by exact_mod_cast (show 2*(i:ℝ) ≤ k by rw [he] at ik; linarith only [ik]))
  rw [show prior p μ ν = ν from ite_eq_right he]
  refine (marginal prev.2.2.2 (by omega) two).weaken ?_
  exact rpow_le_rpow_of_exponent_le hn.one.le
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr low) (by norm_num))

theorem mixes (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν) :
    (mask p μ ν).Mixes (Tuples n (2*i)) (eps n k) :=
  product (prior_mixes hn hk small row ip orig prev) μ

#print axioms mixes
end Six.MomentMask
end
