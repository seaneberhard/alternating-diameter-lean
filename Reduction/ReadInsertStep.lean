import Reduction.ReadPeak
import Reduction.ReadFullPieces
import Reduction.ReadInsertForecast
import Reduction.ReadInsertUpgrade

/-!
# The separated step for the reading proof

The ball in the list estimate is the current ball. The larger ball enters
only through the logarithmic volume difference and separation.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Decoder

/-- Proposition 11.3 with an explicit range and a fixed slow-growth constant. -/
def Step : Prop :=
  ∀ {n k : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n},
    1 < n → 10^20 ≤ log (n:ℝ) → 0 ≤ r → start n ≤ k →
    (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ) → Level S r k → Separated S (36*r) →
    ShortPowers S r g (n^4) →
    (∀ (s : ℕ) (T : Block n s) (d : ℕ),
      ((listImages S r T (colour g d)).card:ℝ) ≤ 2*exp (2*(volume S (36*r)-volume S r))) →
    10^14*(volume S (36*r)-volume S r) ≤ volume S r → Level S (2000000*r) (51*k/50)

/-- A one-letter marginal already forces at least n distinct words. -/
lemma log_le_volume {n k : ℕ} {S : Finset (A n)} {r : ℝ}
    (hn : 1 < n) (hk : 1 ≤ k) (base : Level S r k) :
    log (n:ℝ) ≤ volume S r := by
  have size : n ≤ (ball S r).card := by
    simpa only [Nat.descFactorial_one] using (base.restrict hk).card
  exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr size)

/-- Choose a single maximal colour and use the records for it. -/
theorem prop11_3 : Step := by
  intro n k S r g hn hL hr hk small base sep powers images slow
  have low : 400 ≤ k := by
    have h : (5:ℝ)^4 ≤ (k:ℝ) :=
      (pow_le_pow_left₀ (by norm_num) (show 5 ≤ log (n:ℝ) by linarith only [hL]) 4).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
    exact_mod_cast (show (400:ℝ) ≤ k by linarith only [h])
  obtain ⟨d,p,_,_,many,_⟩ := peak_exists_large g hn.le (by linarith only [hL])
  have vol := log_le_volume hn (by omega) base
  obtain ⟨f⟩ := Insert.forecast hn hr hL vol slow p powers (fun s T => images s T d)
  exact Insert.upgrade low small hr many f sep base

/-- If the volume fails to increase enough at the full radius,
it also pays the record cost at radius 36r. -/
theorem alternative_of_step (step : Step)
    {n k : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n}
    (hn : 1 < n) (hL : 10^20 ≤ log (n:ℝ)) (hr : 0 ≤ r) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (base : Level S r k)
    (sep : Separated S (2000000*r)) (powers : ShortPowers S r g (n^4))
    (images : ∀ (s : ℕ) (T : Block n s) (d : ℕ),
      ((listImages S r T (colour g d)).card:ℝ) ≤ 2*exp (2*(volume S (36*r)-volume S r))) :
    (1 + 1/10^14)*volume S r < volume S (2000000*r) ∨
      Level S (2000000*r) (51*k/50) := by
  have up : 36*r ≤ 2000000*r := by linarith
  rcases lt_or_ge ((1+1/10^14)*volume S r) (volume S (2000000*r)) with grow|slow
  · exact Or.inl grow
  have v : volume S (36*r) ≤ volume S (2000000*r) := volume_le (ball_mono up)
  exact Or.inr (step hn hL hr hk small base (sep.mono up) powers images
    (by linarith only [v,slow]))

/-- Assertion (iv) at every radius beyond the single polynomial
enlargement from Proposition 8.1. The same word g works at all such radii. -/
theorem assertion_iv
    {n : ℕ} {S : Finset (A n)} {R : ℝ}
    (hn : 1 < n) (hL : 10^20 ≤ log (n:ℝ)) (hr : 0 ≤ R)
    (opening : Level S R (start n)) :
    ∀ r ≥ (n:ℝ)^((10:ℕ)^12+10)*R, ∀ k : ℕ, start n ≤ k →
      (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ) → Level S r k → Separated S (2000000*r) →
      (1+1/10^14)*volume S r < volume S (2000000*r) ∨
        Level S (2000000*r) (51*k/50) := by
  have hl : 8*((↑((10:ℕ)^12):ℝ)+10) ≤ log (n:ℝ) := by
    exact le_trans (by norm_num : 8*((↑((10:ℕ)^12):ℝ)+10) ≤ 10^20) hL
  obtain ⟨g,powers,later⟩ := FullPieces.prop8_1 le_rfl (by omega) hl hr opening
  intro r large k hk small base sep
  have r0 : 0 ≤ r := le_trans (by positivity) large
  obtain ⟨_,images,_⟩ := later r large (sep.mono (by linarith only [r0]))
  exact alternative_of_step prop11_3 hn hL r0 hk small base sep (powers.mono large)
    (fun _ T d => images T d)

#print axioms prop11_3
#print axioms assertion_iv

end Babai.Alt.Reading.Insert
end
