import Opening

/-!
The two uses of local mixing at consecutive radii in the last proof.
Use `shell` with k = 600000 and supply the transport implication from the
pinning argument.  Only the upper volume estimate at the next radius is
used here.  `of_budget` also allows a smaller choice of the volume exponent.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.EarlyShell

variable {n k : ℕ} {S : Finset (A n)}

private lemma price (hn : Room n) (hk : 1 ≤ k)
    (wide : 92 * (k : ℝ) ≤ log (n : ℝ)) {y a b : ℝ}
    (hy : 0 ≤ y) (slack : y + a + 1/10^12 ≤ b) :
    (2*(n : ℝ)^y+2)*(n : ℝ)^a ≤ (n : ℝ)^b ∧
    (repetitions n k : ℝ)*((2*(n : ℝ)^y+2)*(n : ℝ)^a) ≤ (n : ℝ)^b := by
  have hp := hn.pos
  have hl := hn.plus
  have lo : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have one : 1 ≤ (repetitions n k : ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have rep : 4*(repetitions n k : ℝ) ≤ log (n : ℝ)^10 := by
    have est := Nat.ceil_lt_add_one (show 0 ≤ 22*(k : ℝ)*log (n : ℝ) by positivity)
    have kl := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hk : 1 ≤ (k : ℝ)) lo
    have top : log (n : ℝ) ≤ log (n : ℝ)^9 := le_self_pow₀ lo (by decide)
    have h : 92 * (k : ℝ) * log (n : ℝ) ≤ log (n : ℝ)^10 :=
      (mul_le_mul_of_nonneg_right (wide.trans top) hl.le).trans_eq (pow_succ _ 9).symm
    unfold repetitions
    linarith only [est,kl,h]
  have scale : 2*(n : ℝ)^y+2 ≤ 4*(n : ℝ)^y := by
    linarith only [one_le_rpow hn.one.le hy]
  suffices h : (repetitions n k : ℝ)*((2*(n : ℝ)^y+2)*(n : ℝ)^a) ≤ (n : ℝ)^b from
    ⟨(le_mul_of_one_le_left (by positivity) one).trans h,h⟩
  calc
    _ ≤ (repetitions n k : ℝ)*(4*(n : ℝ)^y*(n : ℝ)^a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right scale (by positivity))
        (Nat.cast_nonneg _)
    _ = (4*(repetitions n k : ℝ))*(n : ℝ)^(y+a) := by rw [rpow_add hp]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right rep (by positivity)).trans (hn.power slack)

/-- The pair law uses exponent p, transport of k-tuples uses d, and
the resulting law uses c.  Each local averaging step pays the volume
exponent y once. -/
theorem of_budget (hn : Room n) (hk : 2 ≤ k) (fit : k+2 ≤ n)
    (wide : 92 * (k : ℝ) ≤ log (n : ℝ)) {y p d c : ℝ}
    (hy : 0 ≤ y) (first : y+2+1/10^12 ≤ p) (le : p ≤ c)
    (second : y+d+1/10^12 ≤ c)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (vol : volume S ((n : ℝ)^c) ≤ (n : ℝ)^y)
    (pins : Level S ((n : ℝ)^p) 2 → Babai.Reaches (ball S ((n : ℝ)^d)) (Tuples n k)) :
    Level S ((n : ℝ)^c) k := by
  have pair : 92 * ((2 : ℕ) : ℝ) ≤ log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by norm_num : (0 : ℝ) ≤ 92)).trans wide
  obtain ⟨cap₁,pay₁⟩ := price hn (by decide : 1 ≤ 2) pair hy first
  rw [rpow_ofNat] at cap₁ pay₁
  obtain ⟨cap₂,pay₂⟩ := price hn (by omega : 1 ≤ k) wide hy second
  have upper := cap₁.trans (rpow_le_rpow_of_exponent_le hn.one.le le)
  have law := Opening.slow_twice hn fit gen (rpow_pos_of_pos hn.pos y).le
    ((volume_le (ball_mono upper)).trans vol) (rpow_pos_of_pos hn.pos d)
    ((volume_le (ball_mono cap₂)).trans vol) (fun level => pins (level.radius pay₁))
  exact law.radius pay₂

/-- In particular this holds for every x between 0.110 and 0.260. -/
theorem shell (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    volume S ((n : ℝ)^(2+2*x+3/1000)) ≤ (n : ℝ)^(x+1/1000) →
    (Level S ((n : ℝ)^(2+x+12/10000)) 2 →
      Babai.Reaches (ball S ((n : ℝ)^(2+x+15/10000))) (Tuples n k)) →
    Level S ((n : ℝ)^(2+2*x+3/1000)) k := by
  filter_upwards [eventually_room, eventually_ge_atTop (k+2), eventually_log (92*(k : ℝ))]
    with n hn fit wide
  intro S gen vol pins
  exact of_budget hn hk fit wide (by linarith only [hx]) (by linarith) (by linarith only [hx])
    (by linarith) gen vol pins

end Diameter250.Faster.Independent.EarlyShell
end
