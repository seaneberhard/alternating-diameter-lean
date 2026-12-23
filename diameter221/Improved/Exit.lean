import Improved.Scale

/-!
# A single volume-to-diameter step in place of the old Section 4

The cost for turning transport into a law and making the transport available
is at most n^1.01.  The parameter p pays only for the final convolutions.
-/
noncomputable section
open Real Filter GroupDiameter Vtlean.NonVN Babai.Alt

namespace Diameter250
variable {n t : ℕ} {a d p q r : ℝ} {S : Finset (A n)}

/-- Price of finishing from one polynomial tuple level. -/
def EndCost (n : ℕ) (a p : ℝ) : Prop :=
  ∀ {t : ℕ} {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    0 ≤ r → PastThreshold n t → a * log (n:ℝ) ≤ log (t:ℝ) →
    Level S r t → diam S ≤ (n:ℝ)^p * r

/-- Use the existing global mixing law, keeping the dependence on t. -/
lemma transport_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)) :
    Babai.mixRadius (A n) (12*(t:ℝ)^2*(2*r+2*r)) (repetitions n t) ≤
      (n:ℝ)^(101/100:ℝ) * r := by
  have l := hn.plus
  have s := hn.L
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [s]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  have ord : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*n*log (n:ℝ) := by
    linarith only [order_log n,one_le_mul_of_one_le_of_one_le hn.one.le m]
  have small : 4416 * log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^8 := s.trans (le_self_pow₀ m (by decide))
    linarith only [sq_nonneg (log (n:ℝ)),mul_le_mul_of_nonneg_right b (sq_nonneg (log (n:ℝ)))]
  have b : (n:ℝ) * ((n:ℝ)^(1/1000:ℝ))^3 = (n:ℝ)^(1003/1000:ℝ) := by
    rw [← rpow_mul_natCast (by positivity)]
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add y]
    norm_num
  unfold Babai.mixRadius
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)^2) * ((n:ℝ)* (t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * ((n:ℝ)* ((n:ℝ)^(1/1000:ℝ))^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

/-- The only geometric operation needed is the original fixing lemma.
In particular there is no upper cutoff at the initial tuple level. -/
theorem volume_to_level (hn : Room n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r)
    (h : Scale n t a d) :
    diam S ≤ (n:ℝ)^33 * r ∨ Level S ((n:ℝ)^(101/100:ℝ) * r) t := by
  have hn0 := hn.size
  have hs := hn.start_low
  have ht := h.more
  have third := h.third
  have pos := zero_lt_one.trans_le hr
  rcases volume_step (t:=t) (u:=2*t) hn.size gen hr pos.le lev (by omega) ht
    third (by omega) (by omega) (h.slack.trans_le high) (hn.ratio (by omega)) with fast | reach
  · left
    apply fast.trans
    rw [show (33:ℕ) = 32+1 from rfl,pow_succ (n:ℝ) 32,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega)) pos.le) (by positivity)
  right
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  exact (law_of_transport (by omega) (by positivity) reach).radius
    (transport_price hn (by omega) pos.le h.upper)

/-- Uniform in the generating set, the radius, and the measure witnessing the level. -/
theorem volume_exit (hn : Room n) (ha : 1/10^11 ≤ a)
    (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/1000)
    (endCost : EndCost n a p) (h33 : 33 ≤ q) (price : p + 101/100 ≤ q)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r) :
    diam S ≤ (n:ℝ)^q * r := by
  obtain ⟨t,h⟩ := exists_scale hn ha had hd
  have pos := zero_le_one.trans hr
  rcases volume_to_level hn gen hr lev high h with fast | level
  · rw [← rpow_natCast] at fast
    exact fast.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le
      hn.one.le (by simpa using h33)) pos)
  apply (endCost gen (by positivity) h.threshold h.lower level).trans
  rw [← mul_assoc,← Real.rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le price) pos

end Diameter250
