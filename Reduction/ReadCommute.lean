import Reduction.Compression
import Mathlib.Data.Nat.GCD.BigOperators

/-!
Section 8. A common inverse exponent on the good cycles, followed by descent
through the divisors of the given exponent. Only proper divisors must be short.
The inverse exponent itself is not used to produce a short word.
-/

noncomputable section
open Real Vtlean.NonVN

namespace Babai.Alt.Reading

variable {n a p N : ℕ} {S : Finset (A n)} {r s : ℝ} {g v : A n}

/-- Use the product of the good periods as a common multiple. One exponent
works simultaneously at every point whose period is prime to `p`. -/
theorem inverseOnCycles (g : A n) (hp : p.Prime) :
    ∃ b : ℕ, ∀ x ∉ multiples g p, ((g ^ p) ^ b).val x = g.val x := by
  let U := (multiples g p)ᶜ
  have hc : p.Coprime (∏ x ∈ U, period g x) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro x hx
    exact hp.coprime_iff_not_dvd.mpr (mt mem_multiples.mpr (Finset.mem_compl.mp hx))
  obtain ⟨a, ha, he⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨b, rfl⟩ := Nat.modEq_zero_iff_dvd.mp ha
  refine ⟨b, ?_⟩
  intro x hx
  have hd : period g x ∣ ∏ y ∈ U, period g y :=
    Finset.dvd_prod_of_mem _ (Finset.mem_compl.mpr hx)
  rw [← pow_mul, period_congr (he.of_dvd hd), pow_one]

/-- The only possible failures are on a bad cycle or its preimage under `v`. -/
theorem primeStepBound (hp : p.Prime) (hc : v * g ^ p = g ^ p * v) :
    (moved (switch v g)).card ≤ 2 * (multiples g p).card := by
  obtain ⟨b, hb⟩ := inverseOnCycles g hp
  let D := multiples g p
  have hs : moved (switch v g) ⊆ D ∪ D.map v.val.symm.toEmbedding := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm]
    by_contra! h
    have he := commutes_apply hc b x
    rw [hb x h.1, hb (v.val x) h.2] at he
    exact (switch_mem_iff.mp hx) he
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_map, two_mul]

/-- A divisor-local version of the centraliser reduction. It suffices to
assume sparsity for primes dividing `a` and a fixed-point bound of four fifths. -/
theorem commuteOfDivisors (ha : 0 < a) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hsparse : ∀ p : ℕ, p.Prime → p ∣ a → 10 * (multiples g p).card < n)
    (hshort : ∀ d : ℕ, d ∣ a → d < a → g ^ d ∈ ball S r)
    (hsep : ∀ w ∈ ball S (2*s + 2*r), w ≠ 1 → 5 * (fixed w).card ≤ 4*n)
    (hv : v ∈ ball S s) (hc : v * g ^ a = g ^ a * v) : v * g = g * v := by
  suffices ∀ d : ℕ, d ∣ a → v * g ^ d = g ^ d * v → v * g = g * v from
    this a dvd_rfl hc
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hcom
    by_cases h1 : d = 1
    · rwa [h1, pow_one] at hcom
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd ha
    have hq := Nat.div_pos (Nat.le_of_dvd hpos hpd) hp.pos
    have hlt := Nat.div_lt_self hpos hp.one_lt
    have hdiv : d / p ∣ a := (Nat.div_dvd_of_dvd hpd).trans hd
    apply ih _ hlt hdiv
    by_contra hne
    have hpow : v * (g ^ (d / p)) ^ p = (g ^ (d / p)) ^ p * v := by
      rwa [← pow_mul, Nat.div_mul_cancel hpd]
    have hm := primeStepBound hp hpow
    have hsub : multiples (g ^ (d / p)) p ⊆ multiples g p := fun x hx =>
      mem_multiples.mpr ((mem_multiples.mp hx).trans (period_pow_dvd g x hq))
    have hcard := Finset.card_le_card hsub
    have hbad := hsparse p hp (hpd.trans hd)
    have hlen := switch_length hs hr hv (hshort _ hdiv (hlt.trans_le (Nat.le_of_dvd ha hd)))
    have hf := hsep _ hlen (switch_nontrivial hne)
    have hsum := fixed_count (switch v (g ^ (d / p)))
    omega

/-- Section 8 with the paper's `6r`, `14r` and `36r` radii. -/
theorem commonCentraliser (hn : 0 < n) (hL : 25 ≤ log (n : ℝ))
    (hr : 0 ≤ r) (hg : Sparse g) (hpowers : ShortPowers S r g N)
    (hsep : Separated S (36*r)) (ha : 0 < a) (haN : a ≤ N) :
    commuters S (6*r) (g ^ a) = commuters S (6*r) g := by
  have np : (0 : ℝ) < n := by positivity
  have hbound : (5 : ℝ) / 4 ≤ (n : ℝ) ^ (1/100 : ℝ) := by
    rw [Real.rpow_def_of_pos np]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  have hfix : ∀ w ∈ ball S (2*(6*r) + 2*r), w ≠ 1 → 5 * (fixed w).card ≤ 4*n := by
    intro w hw hne
    have hw' := ball_mono (by linarith : 2*(6*r) + 2*r ≤ 36*r) hw
    have he := mul_le_mul hbound (hsep _ hw' hne).le
      (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add np, show (1/100 : ℝ) + 99/100 = 1 by norm_num, Real.rpow_one] at he
    have hb : (5 : ℝ) * (fixed w).card ≤ 4*(n : ℝ) := by linarith
    exact_mod_cast hb
  ext v
  rw [mem_commuters, mem_commuters]
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨hv, commuteOfDivisors ha hr (by positivity) (fun p hp _ => hg p hp)
      (fun d hd hlt => hpowers d (Nat.pos_of_dvd_of_pos hd ha) (hlt.le.trans haN))
      hfix hv hc⟩
  · rintro ⟨hv, hc⟩
    exact ⟨hv, (Commute.pow_right hc a).eq⟩

end Babai.Alt.Reading
end
