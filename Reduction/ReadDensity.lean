import Reduction.ReadWitness

/-! The weak cubic bound for densities on injective tuples (§3). -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Slot

variable {n k s : ℕ} [Nonempty (Tuples n s)] {S : Finset (A n)} {r H L ε : ℝ}

/-- The change bound for the logarithm controls the clipped density.
Use the inverse word for the other sign. -/
lemma Admissible.clip_change {f : Tuples n s → ℝ} (hf : Admissible S r ε f)
    {T : ℝ} (ht : 0 < T) (he : 0 ≤ ε) (w : A n) (hw : w ∈ ball S (3*r))
    (x : Tuples n s) : |clip T (f (w • x)) - clip T (f x)| ≤ ε := by
  have h := hf.change w⁻¹ (mem_ball_inv hw) (w • x)
  have e : w⁻¹ • (w • x) = x := by
    ext i
    exact congrArg Fin.val (w.val.symm_apply_apply (x i))
  rw [e] at h
  exact abs_le.mpr ⟨by linarith only [clip_delta ht (hf.pos _).le he h],
    clip_delta ht (hf.pos _).le he (hf.change w hw x)⟩

/-- At any level before the first cubic witness, all admissible
densities are close to one in mean absolute deviation. -/
theorem noConcentration_L1 (hh : 10000 ≤ H) (hl : 1 ≤ L)
    (hc : ¬ Concentration S r (levelEta k s H L) s)
    (vary : ∀ g : Tuples n s → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      (∀ w ∈ ball S (3*r), ∀ x, |g (w • x)-g x| ≤ exp (-200*H)) →
      (flat (Tuples n s)).mean (fun x => (g x - (flat (Tuples n s)).mean g)^2) ≤ exp (-100*H))
    (f : Tuples n s → ℝ) (hf : Admissible S r (levelEta k s H L) f) :
    (flat (Tuples n s)).mean (fun y => |f y - 1|) ≤ exp (-19*H) := by
  have lp : 0 < L := zero_lt_one.trans_le hl
  have he : 0 ≤ levelEta k s H L := by unfold levelEta; positivity
  have bound : levelEta k s H L ≤ exp (-200*H) := by
    unfold levelEta
    refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans ?_
    exact (div_le_self (exp_pos _).le (one_le_pow₀ hl)).trans
      (exp_le_exp.mpr (by linarith only [hh]))
  apply weakCubicL1 _ f hh hf.mean (noConcentration_tail hc hf)
  exact vary _ (fun x => clip_unit (exp_pos _) (hf.pos x).le)
    (fun w hw x => (hf.clip_change (exp_pos _) he w hw x).trans bound)

end Babai.Alt.Reading
end
