import Five
import EntryMix
import BallSizes
import GapChain

/-! The walk passed to the diameter theorem has the original radius.
Repetitions enter the collision exponent only. -/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN Finset
namespace Diameter250.Faster.Independent.FromGap
open BallSizes
variable {n k : ℕ} {B : Finset (A n)} {S : Finset (A n)} {δ : ℝ}

def reverseLaw (μ : Babai.Law B) : Babai.Law (univ : Finset (A n)) where
  mean := {
    toFun := fun f => μ.mean (fun g => f g⁻¹)
    map_add' := fun f h => map_add μ.mean (fun g => f g⁻¹) (fun g => h g⁻¹)
    map_smul' := fun c f => map_smul μ.mean c (fun g => f g⁻¹) }
  cap _ _ h := μ.cap _ _ (fun g _ => h g⁻¹ (mem_univ _))

lemma powers {a : ℝ} (ha : 0 ≤ a) {μ : Babai.Law B}
    (hd : μ.Damps (Tuples n k) a) (m : ℕ) :
    ∃ ν : Babai.Law (univ : Finset (A n)), liftLaw ν = symmetrize (liftLaw μ) ^ m ∧
      ν.Damps (Tuples n k) (a^m) := by
  have step : (reverseLaw μ).Damps (Tuples n k) 1 := by
    intro f _
    rw [one_mul]
    exact (reverseLaw μ).act_energy f
  let σ := (reverseLaw μ).product μ (fun _ _ _ _ => mem_univ _)
  have ds : σ.Damps (Tuples n k) a := by
    simpa only [mul_one] using (step.product hd ha (fun _ _ _ _ => mem_univ _))
  have lift : liftLaw σ = symmetrize (liftLaw μ) := rfl
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨Babai.Law.point (mem_univ (1 : A n)), rfl, ?_⟩
    intro f _
    rw [one_mul]
    have e : (Babai.Law.point (mem_univ (1 : A n))).act f = f := by
      funext x
      change f ((1 : A n) • x) = f x
      exact congrArg f (one_smul (A n) x)
    rw [e]
  | succ m ih =>
    obtain ⟨ν, e, h⟩ := ih
    rw [pow_succ, pow_succ', ← e, ← lift]
    exact ⟨ν.product σ (fun _ _ _ _ => mem_univ _), rfl,
      h.product ds ha (fun _ _ _ _ => mem_univ _)⟩

theorem collision (hn : 1 ≤ n) (hk : k ≤ n) (hδ : δ ≤ 1)
    {μ : Babai.Law B} (hd : μ.Damps (Tuples n k) ((1-δ)^2)) {m : ℕ}
    (budget : (k:ℝ)*log (n:ℝ) ≤ m*δ) :
    collisions k (symmetrize (liftLaw μ) ^ m) ≤ 2 := by
  obtain ⟨ν,e,h⟩ := powers (sq_nonneg _) hd m
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb hk⟩
  have hp : (0:ℝ) < Fintype.card (Tuples n k) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Fintype.card (Tuples n k):ℝ) ≤ (n:ℝ)^k := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n k
  rw [← e]
  refine (liftLaw_mixes hk le_rfl (h.mixes (by positivity) zero_le_one ?_)).collisions_le
  rw [← pow_mul, Nat.mul_comm, pow_mul, one_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hδ) _)
    ((EntryMix.rounds hn hδ budget).trans (inv_anti₀ hp hc)) _

lemma count (hn : Room n) (hδ : 0 < δ) (big : 4 / δ ≤ log (n:ℝ)) :
    (⌈(t n:ℝ)*log (n:ℝ)/δ⌉₊:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
  let x := (n:ℝ)^(49/100:ℝ)
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have x1 : 1 ≤ x := one_le_rpow hn.one.le (by norm_num)
  have lx := hn.plus
  have xp := zero_lt_one.trans_le x1
  have top : (t n:ℝ) ≤ 2*x :=
    (Nat.ceil_lt_add_one xp.le).le.trans (by linarith only [x1])
  have mult : (t n:ℝ)*log (n:ℝ)/δ ≤ log (n:ℝ)^2*x/2 := by
    rw [div_le_iff₀ hδ]
    have B := (div_le_iff₀ hδ).mp big
    linarith only [mul_le_mul_of_nonneg_right top lx.le,
      mul_le_mul_of_nonneg_right B (mul_nonneg lx.le xp.le)]
  have two : 2 ≤ log (n:ℝ)^2*x :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      ((le_self_pow₀ L (by decide : 2 ≠ (0:ℕ))).trans
        (le_mul_of_one_le_right (sq_nonneg _) x1))
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  apply le_trans _ (hn.power (by norm_num : (49:ℝ)/100 + 1/10^12 ≤ 1/2))
  have scale := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ L (by decide : 2 ≤ (10:ℕ))) xp.le
  change _ ≤ log (n:ℝ)^10*x
  linarith only [mult,two,scale]

theorem from_gap (hn : Room n) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (big : 4 / δ ≤ log (n:ℝ))
    (vol : √(n:ℝ) * log (n:ℝ)^2 ≤ volume S (radius n))
    {μ : Babai.Law (ball S ((n:ℝ)^(351/100:ℝ)))}
    (hd : μ.Damps (Tuples n (t n)) ((1-δ)^2)) :
    LargeCollision S := by
  have w := large_ball hn vol
  refine ⟨t n, ⌈(t n:ℝ)*log (n:ℝ)/δ⌉₊, liftLaw μ, w.threshold, w.tlog,
    count hn hδ big, fun _ hg => liftLaw_support μ hg, ?_⟩
  exact collision (by have := w.threshold.two_le; have := w.threshold.le; omega)
    w.threshold.le h1 hd ((div_le_iff₀ hδ).mp (Nat.le_ceil _))

end Diameter250.Faster.Independent.FromGap
end
