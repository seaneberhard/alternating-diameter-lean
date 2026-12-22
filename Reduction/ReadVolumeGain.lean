import Reduction.ReadFactorial
import Reduction.ReadForget
import Reduction.ReadOrbitCount

/-! Section 7. The permutations which fix P pointwise can be multiplied
on the left by one representative of each restriction to P. The input to
the count is a single P with many restrictions and many large endpoint
sets for the same short words. -/
noncomputable section
namespace Babai.Alt.Reading
open Real Finset Classical Vtlean.NonVN Nest Finish Paths

/-- Distinct lists of conjugates all take values in the pointwise
stabiliser in radius 8r. Taking logarithms extracts the gain per entry. -/
theorem volume_gain_explicit {n b : ℕ} {S : Finset (A n)} {r δ ε : ℝ}
    (hr : 0 ≤ r) (hb : 0 < b) (P : Finset (Fin n))
    (many : exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ))
    (lists : exp (δ*volume S r/8) ≤ (((pointwise S r P).card^(b+b):ℕ):ℝ)) :
    (1-6*ε+δ/(16*(b:ℝ))) * volume S r ≤ volume S (9*r) := by
  have keys := Real.log_le_log (exp_pos _) many
  rw [Real.log_exp] at keys
  have words := Real.log_le_log (exp_pos _) lists
  rw [Real.log_exp, Nat.cast_pow, Real.log_pow, Nat.cast_add] at words
  have per : δ/(16*(b:ℝ)) * volume S r ≤ log ((pointwise S r P).card:ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 16*(b:ℝ))]
    linarith only [words]
  have bound := Nat.cast_le (α:=ℝ) |>.mpr (pointwise_le (S:=S) hr P)
  rw [Nat.cast_mul] at bound
  have pos := (exp_pos _).trans_le many
  have fixed := pointwise_pos S r P
  have total := Real.log_le_log (mul_pos pos fixed) bound
  rw [Real.log_mul pos.ne' fixed.ne'] at total
  rw [add_mul]
  exact (add_le_add keys per).trans total

/-- The counting step of assertion (c), including the floor in the length
of P, the ceiling in the size of D, and the cost of the orbit markers. -/
theorem volume_gain {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Finset (A n)) (r ε γ : ℝ) (b L : ℕ)
      (P : Finset (Fin n)), 0 ≤ r → Far S r → (n:ℝ)^δ ≤ volume S r →
      0 < b → ε ≤ δ / (100000*(b:ℝ)) → γ ≤ ε →
      P.card = ⌊(1-ε)*volume S r/log (n:ℝ)⌋₊ →
      exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ) →
      ∀ Y : Fin (b+b) → A n, (∀ i, Y i ∈ ball S (4*r) ∧ Fixes P (Y i).val) →
      ∀ bad : Finset (Fin n), (bad.card:ℝ) ≤ (n:ℝ)/100 →
      (∀ x : Fin n, x ∉ P → x ∉ bad → (n:ℝ)^(1-δ/2) ≤
        ((Paths.endpoints (Babai.Alt.singleton x) L (Paths.produce Subtype.val Y)).card:ℝ)) →
      (1+γ)*volume S r < volume S (9*r) := by
  obtain ⟨N, cost⟩ := forgotten_record_lists hδ hδ'
  refine ⟨max 25 N, ?_⟩
  intro n hn S r ε γ b L P hr far hE hb hε hγ ht many Y ok bad small large
  obtain ⟨n25,nN⟩ := max_le_iff.mp hn
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have vpos := (Real.rpow_pos_of_pos np δ).trans_le hE
  have bp : 1 ≤ (b:ℝ) := Nat.one_le_cast.mpr hb
  have fee : ε ≤ δ / 100000 :=
    hε.trans (div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith only [bp]))
  have fit : ⌈(P.card:ℝ)/5⌉₊ ≤ P.card := by
    exact Nat.ceil_le.mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) P.card])
  obtain ⟨D, hD, size⟩ := exists_subset_card_eq fit
  obtain ⟨W, sub, _, keep, recs⟩ := partialRecord_fibre hD hr S
  have few := orbit_few n25 size bad small
  obtain ⟨s, hs, upper⟩ := orbit_count_endpoints (by omega) hr far hD sub keep Y ok bad few large
  have lists := (cost n nN S r ε P.card D.card _ W.card _ s fee hE ht size many recs upper hs).2
  have step := volume_gain_explicit hr hb P many lists
  have gap : γ + 6*ε < δ / (16*(b:ℝ)) := by
    apply (lt_div_iff₀ (by positivity : 0 < 16*(b:ℝ))).mpr
    have rate := (le_div_iff₀ (by positivity : 0 < 100000*(b:ℝ))).mp hε
    linarith only [rate, hδ, mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α:=ℝ) b)]
  exact (mul_lt_mul_of_pos_right (by linarith only [gap]) vpos).trans_le step

end Babai.Alt.Reading
end

