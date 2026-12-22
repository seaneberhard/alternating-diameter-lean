import Reduction.ReadPlainAllLog
import Reduction.ReadPlainTurn
import Reduction.ReadPlainSquareRoot
import Reduction.ReadPlainLift

/-! Proposition 5.1. At the smaller degree we use exactly the same theorem,
with radius one. Each generator lifts at cost 4r and b and A₀ stay fixed. -/
open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Reading.Plain

variable {n : ℕ} {S : Finset (Perms n)} {R A₀ : ℝ}

private lemma entry_degree (m : 1000000000 ≤ n) (ab : 1 ≤ A₀)
    (big : A₀ * log (n:ℝ)^2 ≤ volume S R) : A₀ ≤ n := by
  have L : 1 ≤ log (n:ℝ) := log_three.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)))
  have card : (ball S R).card ≤ n^n := by
    have h := card_le_univ (ball S R)
    change (ball S R).card ≤ Fintype.card (Equiv.Perm (Fin n)) at h
    rw [Fintype.card_perm, Fintype.card_fin] at h
    exact h.trans (Nat.factorial_le_pow _)
  have e := big.trans (Real.log_le_log (Vtlean.NonVN.card_pos S R) (Nat.cast_le.mpr card))
  rw [Nat.cast_pow, log_pow] at e
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le L)
  linarith only [e,mul_le_mul_of_nonneg_left L
    (show 0 ≤ A₀*log (n:ℝ) by positivity)]

def Entry (S : Finset (Perms n)) : Prop :=
  ∀ x y : Tuples n 1000000000, ∃ g ∈ Subgroup.closure (S : Set (Perms n)), g • x = y

/-- Proposition 5.1 for all permutation markings. The subgroup may be proper. -/
theorem proposition5_1 :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ n ≥ 1000000000, ∀ S : Finset (Perms n), Entry S →
      ∀ R ≥ (1:ℝ), A₀ * log (n:ℝ)^2 ≤ volume S R →
        Level S ((n:ℝ)^(10^38:ℝ)*R) (start n) := by
  obtain ⟨M,ready⟩ := eventually_large
  let c := max ((10:ℝ)^60) (M:ℝ)
  have one : 1 ≤ c := (by norm_num : (1:ℝ) ≤ 10^60).trans (le_max_left _ _)
  refine ⟨c,one,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro lo S gen R hr vol
    have hn := ready n (Nat.cast_le.mp ((le_max_right _ _).trans (entry_degree lo one vol)))
    have init := Plain.AllLog.first_transitive hn gen hr
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans vol)
    have up : R ≤ (n:ℝ)^(10^37:ℝ)*R :=
      le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_rpow hn.one.le (by positivity))
    rcases first_phase hn (hr.trans up) init with done | ⟨k,r,a,loR,cap,qk,kt,law,ha,ord,fix,hm,fail⟩
    · apply done.radius
      rw [← mul_assoc, ← Real.rpow_add hn.pos]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (zero_le_one.trans hr)
    have r1 := (hr.trans up).trans loR
    have rp := zero_lt_one.trans_le r1
    have sq : a^2 = 1 := by rw [← ord, pow_orderOf_eq_one]
    obtain ⟨m,e,T,space,low,high,many,lift,cross⟩ :=
      involutionSuborbit (b:=1000000000) (C:=10^26) (β:=1/10^12)
        (η:=1/10^18) (q:=Boot.first n) hn rp.le law ha sq (by omega) hm
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rfl qk kt.le fail (zero_le_one.trans one)
        (vol.trans (volume_le (ball_mono (by linarith only [up,loR,rp]))))
    have size : c*log (m:ℝ)^2 ≤ volume T 1 :=
      (le_add_of_nonneg_right (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans many
    have smaller : ∀ l < n, OrbitResult l 1000000000 c (10^38) := by
      intro l lt U big tr rich
      have trans : Entry U := by
        intro x y
        obtain ⟨g,hg,act⟩ := tr x y
        exact ⟨g,hg,Function.Embedding.ext act⟩
      have out := ih l lt big U trans 1 le_rfl rich
      rwa [mul_one] at out
    obtain ⟨w,hw,order⟩ := Plain.lift_orbit (S:=S) (e:=e) (by omega)
      (by linarith only [hn.log]) rp.le (by decide) space low high size lift cross smaller
    have mp : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (by omega)
    have larger : r ≤ (m:ℝ)^(10^38:ℝ)*(4*r) :=
      (by linarith only [rp] : r ≤ 4*r).trans
        (le_mul_of_one_le_left (by positivity) (one_le_rpow mp (by positivity)))
    have scale := advance_scale (C:=10^26) hn (by norm_num : (0:ℝ) < 1/10^18)
      (by norm_num) qk
    apply (Plain.finish_high_order hn (r1.trans larger) (law.radius larger)
      (by norm_num : (0:ℝ) < 1/10^18) (by norm_num) scale hw order).radius
    apply lift_budget (a:=(46:ℝ)+10^37) (by omega) (by omega) rp.le
      (zero_le_one.trans hr) (by norm_num) (by exact_mod_cast (by omega : 4 ≤ n))
      high _ (by positivity) (by norm_num)
    rw [← mul_assoc, ← Real.rpow_natCast (n:ℝ) 46, ← Real.rpow_add hn.pos] at cap
    exact_mod_cast cap

#print axioms proposition5_1

end Babai.Alt.Reading.Plain
end
