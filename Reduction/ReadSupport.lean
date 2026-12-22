import Reduction.ReadSmallFinish
import Reduction.ReadConvert
import Reduction.Radii

/-!
# The two small-support exits in the reading proof

During the opening induction we already have a law on triples but may
not generate the full alternating group. In the diameter application we
have generators and must first construct the law. Keep the argument order
and the published radius allowance of the two existing interfaces.
-/

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Reading

/-- Same interface as Boot.small. The containment proof supplies the
opening level directly, without assuming that S generates A n. -/
theorem boot_small {n : ℕ} {S : Finset (A n)} {r : ℝ}
    (hn : Large n) {g : A n} (hr : 1 ≤ r) (hl : Level S r 3)
    (hw : g ∈ ball S r) (hne : g ≠ 1) (hc : 4*(moved g).card ≤ n) :
    Level S ((n:ℝ)^32*r) (start n) := by
  have hr0 := zero_le_one.trans hr
  have law := small_level hn.size hr0 hl hw hne hc (hn.room le_rfl)
  exact law.radius (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hn.one.le (by decide : 21 ≤ (32:ℕ))) hr0)

/-- A generated group supplies transport on triples in n³ steps. In
Lemma 2.3 use N=n³. The exponential-growth alternative exceeds the
group order, and the number of independent copies is at most n². -/
theorem support_three_level {n : ℕ} {S : Finset (A n)} (hn : 10000 ≤ n)
    (hS : Subgroup.closure (S : Set (A n)) = ⊤) :
    Level S ((n:ℝ)^8) 3 := by
  have hn' : 10000 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 ≤ log (n:ℝ) := log_nonneg (by linarith)
  have ln : log (n:ℝ) ≤ n := (Real.log_le_sub_one_of_pos np).trans (by linarith)
  have low : volume S (((n^3 : ℕ):ℝ)*(n:ℝ)^3) ≤ ((n^3 : ℕ):ℝ)*log 2 := by
    refine (volume_order _ _).trans ((order_log n).trans ?_)
    rw [Nat.cast_pow]
    have sq := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ n by linarith) (sq_nonneg (n:ℝ))
    linarith only [sq, mul_le_mul_of_nonneg_left ln np.le,
      mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ (n:ℝ)^3 by positivity)]
  have turn : 1 ≤ n^3 := one_le_pow₀ (by omega : 1 ≤ n)
  have law := (convert_level (by omega : 3+2 ≤ n) (by positivity) turn
    (fixed_transport hS 3)).resolve_left low.not_gt
  have copies : (⌈20*((3:ℕ):ℝ)*log (n:ℝ)⌉₊:ℝ) ≤ (n:ℝ)^2 := by
    have cnt := Nat.ceil_lt_add_one (show 0 ≤ 20*((3:ℕ):ℝ)*log (n:ℝ) by positivity)
    have high : 61*(n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    push_cast at cnt ⊢
    linarith only [high, cnt, ln, hn']
  apply law.radius
  rw [Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left copies (by positivity :
    0 ≤ (n:ℝ)^3 * (n:ℝ)^3)).trans (le_of_eq (by ring))

/-- The three-law and the input word both lie in the ball of radius
n⁸ r. The reduction therefore costs n²⁹ r before rounding up the budget. -/
theorem support_diameter {n : ℕ} {S : Finset (A n)} {r : ℝ} {w : A n}
    (hn : 10000 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^29*r := by
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hr0 := zero_le_one.trans hr
  have law := (support_three_level hn hS).radius
    (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)^8) hr)
  have up : r ≤ (n:ℝ)^8*r := le_mul_of_one_le_left hr0 (one_le_pow₀ hn')
  exact (small_alt_diameter hn (hr0.trans up) law hS (ball_mono up hw) hne hsmall).trans
    (le_of_eq (by ring))

/-- Same interface as Babai.Alt.small_support, including the radius n³² r. -/
theorem small_support {n : ℕ} {S : Finset (A n)} {r : ℝ} {w : A n}
    (hn : 10000 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^32*r := by
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  exact (support_diameter hn hS hr hw hne hsmall).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn' (by decide : 29 ≤ (32:ℕ)))
      (zero_le_one.trans hr))

#check @boot_small
#check @small_support
#check @Babai.Alt.small_support
#print axioms boot_small
#print axioms small_support

end Babai.Alt.Reading
end
