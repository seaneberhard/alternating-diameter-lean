import Reduction.ReadPlainWitness
import Reduction.ReadSlice

/-! §3 for arbitrary permutations. The fibre and its normalised sum depend
only on the tuple spaces, so we retain the same slice definitions and tower
identity as ReadSlice. Both changes of variables use the actual word action. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
open Slot Classical

section Density
variable {n k s : ℕ} [Nonempty (Tuples n s)] {S : Finset (Perms n)} {r H L ε : ℝ}

/-- The single multiplicative inequality used by the proof is equivalent to
the two-sided log bound in the definition of the paper's density class. -/
theorem admissible_iff_log (f : Tuples n s → ℝ) :
    Admissible S r ε f ↔
      (∀ x, 0 < f x) ∧ (flat (Tuples n s)).mean f = 1 ∧
      ∀ w ∈ ball S (3*r), ∀ x, |log (f (w • x)) - log (f x)| ≤ ε := by
  have ratio (hp : ∀ x, 0 < f x) (x y : Tuples n s) :
      f x ≤ exp ε * f y ↔ log (f x) - log (f y) ≤ ε := by
    rw [← Real.log_le_log_iff (hp x) (mul_pos (exp_pos _) (hp y)),
      Real.log_mul (exp_pos _).ne' (hp y).ne', Real.log_exp, sub_le_iff_le_add]
  constructor
  · intro hf
    refine ⟨hf.pos,hf.mean,?_⟩
    intro w hw x
    have rev := (ratio hf.pos _ _).mp (hf.change w⁻¹ (mem_ball_inv hw) (w • x))
    rw [inv_smul_smul] at rev
    exact abs_le.mpr ⟨by linarith only [rev],(ratio hf.pos _ _).mp (hf.change w hw x)⟩
  · rintro ⟨hp,hm,h⟩
    exact ⟨hp,hm,fun w hw x => (ratio hp _ _).mpr (abs_le.mp (h w hw x)).2⟩

/-- The change bound for the logarithm controls the clipped density.
Use the inverse word for the other sign. -/
lemma Admissible.clip_change {f : Tuples n s → ℝ} (hf : Admissible S r ε f)
    {T : ℝ} (ht : 0 < T) (he : 0 ≤ ε) (w : Perms n) (hw : w ∈ ball S (3*r))
    (x : Tuples n s) : |clip T (f (w • x)) - clip T (f x)| ≤ ε := by
  have h := hf.change w⁻¹ (mem_ball_inv hw) (w • x)
  rw [inv_smul_smul] at h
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

end Density

variable {n t : ℕ} {S : Finset (Perms n)} {r ε H L u p : ℝ}

@[simp] theorem sliceDrop_smul (i : Fin (t+1)) (w : Perms n) (x : Tuples n (t+1)) :
    sliceDrop i (w • x) = w • sliceDrop i x := rfl

theorem slice_change (i : Fin (t+1)) {Z : Tuples n (t+1) → ℝ} {w : Perms n} {C : ℝ}
    (h : ∀ x, Z (w • x) ≤ C * Z x) (y : Tuples n t) :
    sliceMean i Z (w • y) ≤ C * sliceMean i Z y := by
  have change : (∑ x ∈ sliceFibre i y, Z (w • x)) = ∑ x ∈ sliceFibre i (w • y), Z x := by
    apply sum_bij (fun x _ => w • x)
    · intro x hx
      rw [mem_sliceFibre, sliceDrop_smul,mem_sliceFibre.mp hx]
    · intro x _ z _ he
      exact (MulAction.toPerm w : Equiv.Perm (Tuples n (t+1))).injective he
    · intro z hz
      refine ⟨w⁻¹ • z, ?_, smul_inv_smul w z⟩
      rw [mem_sliceFibre,sliceDrop_smul,mem_sliceFibre.mp hz]
      exact inv_smul_smul w y
    · exact fun _ _ => rfl
  have scale : C * ∑ x ∈ sliceFibre i y, Z x = ∑ x ∈ sliceFibre i y, C * Z x := by
    rw [Finset.mul_sum]
  rw [sliceMean,sliceMean,← change,mul_left_comm C,scale]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

variable [Nonempty (Tuples n (t+1))] [Nonempty (Tuples n t)]

omit [Nonempty (Tuples n t)] in
theorem softFourth_change {f : Tuples n (t+1) → ℝ} (hf : Admissible S r ε f)
    (he : 0 ≤ ε) (hu : 0 < u) {w : Perms n} (hw : w ∈ ball S (3*r)) (x : Tuples n (t+1)) :
    softFourth f u (w • x) ≤ exp (4*ε) * softFourth f u x := by
  have h : f (w • x) / u ≤ exp ε * (f x / u) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.change w hw x) hu.le
  unfold softFourth
  rw [mul_min_of_nonneg _ _ (exp_pos _).le, mul_one]
  refine le_min ((min_le_left _ _).trans (one_le_exp_iff.mpr (by positivity))) ?_
  have a := pow_le_pow_left₀ (div_pos (hf.pos _) hu).le h 4
  rw [mul_pow, ← exp_nat_mul,Nat.cast_ofNat] at a
  exact (min_le_right _ _).trans a

/-- Normalising the marginal does not change its ratio bound. The fourth power
uses exactly the allowed factor of four between consecutive levels. -/
theorem slice_admissible {k : ℕ} {f : Tuples n (t+1) → ℝ}
    (i : Fin (t+1)) (kt : k ≤ t)
    (hf : CubicWitness S r (levelEta k (t+1) H L) f u p) :
    Admissible S r (levelEta k t H L)
      (fun y => ((flat (Tuples n (t+1))).mean (softFourth f u))⁻¹ *
        sliceMean i (softFourth f u) y) := by
  let m := (flat (Tuples n (t+1))).mean (softFourth f u)
  have mp : 0 < m := lt_of_lt_of_le hf.ppos hf.lower
  have he : 0 ≤ levelEta k (t+1) H L := by unfold levelEta; positivity
  refine ⟨?_,?_,?_⟩
  · intro y
    refine mul_pos (inv_pos.mpr mp) (slice_positive i (fun x => ?_) y)
    exact lt_min zero_lt_one (pow_pos (div_pos (hf.pos x) hf.upos) _)
  · rw [Law.scale,slice_total,inv_mul_cancel₀ mp.ne']
  · intro w hw y
    have h := slice_change i (softFourth_change hf.toAdmissible he hf.upos hw) y
    rw [slice_eta_step kt] at h
    rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left h (inv_pos.mpr mp).le

/-- At the first concentrating level, the preceding level L1 estimate applies
to the normalised marginal. The loss on removing the normalisation is at most
4p, independently of which letter was averaged out. -/
theorem slice_deviation {k : ℕ} {f : Tuples n (t+1) → ℝ}
    (i : Fin (t+1)) (kt : k ≤ t)
    (hf : CubicWitness S r (levelEta k (t+1) H L) f u p)
    (dev : ∀ g : Tuples n t → ℝ, Admissible S r (levelEta k t H L) g →
      (flat (Tuples n t)).mean (fun y => |g y - 1|) ≤ exp (-19*H)) :
    (flat (Tuples n t)).mean (fun y =>
      |sliceMean i (softFourth f u) y - (flat (Tuples n (t+1))).mean (softFourth f u)|)
      ≤ 4*p*exp (-19*H) := by
  let m := (flat (Tuples n (t+1))).mean (softFourth f u)
  let D := sliceMean i (softFourth f u)
  let μ := flat (Tuples n t)
  have mp : 0 < m := lt_of_lt_of_le hf.ppos hf.lower
  have bound := dev _ (slice_admissible i kt hf)
  calc
    μ.mean (fun y => |D y - m|) = μ.mean (fun y => m * |m⁻¹ * D y - 1|) := by
      apply Law.congr
      intro y _
      have eq : D y - m = m * (m⁻¹ * D y - 1) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ mp.ne', one_mul, mul_one]
      rw [eq, abs_mul, abs_of_pos mp]
    _ = m * μ.mean (fun y => |m⁻¹ * D y - 1|) := by rw [Law.scale]
    _ ≤ m * exp (-19*H) := mul_le_mul_of_nonneg_left bound mp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hf.upper (exp_pos _).le

/-- At the first concentration, the variance hypothesis at the preceding
level suffices directly for each of the required slice estimates. -/
theorem first_slice_deviation {k : ℕ} {f : Tuples n (t+1) → ℝ}
    (i : Fin (t+1)) (kt : k ≤ t)
    (hf : CubicWitness S r (levelEta k (t+1) H L) f u p)
    (hh : 10000 ≤ H) (hl : 1 ≤ L)
    (hc : ¬ Concentration S r (levelEta k t H L) t)
    (vary : ∀ g : Tuples n t → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      (∀ w ∈ ball S (3*r), ∀ x, |g (w • x)-g x| ≤ exp (-200*H)) →
      (flat (Tuples n t)).mean (fun x => (g x - (flat (Tuples n t)).mean g)^2) ≤ exp (-100*H)) :
    (flat (Tuples n t)).mean (fun y =>
      |sliceMean i (softFourth f u) y - (flat (Tuples n (t+1))).mean (softFourth f u)|)
      ≤ 4*p*exp (-19*H) :=
  slice_deviation i kt hf (noConcentration_L1 hh hl hc vary)

#print axioms admissible_iff_log
#print axioms noConcentration_L1
#print axioms first_slice_deviation
end Babai.Alt.Reading.Plain
end
