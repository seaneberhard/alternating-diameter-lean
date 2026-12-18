import Reduction.Transpositions.Schedule

/-!
# Advancing by a fixed number of labels throughout one interval
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Seed
open Boot

variable {n k d t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B} {g v : A n} {F T U O D : Finset (Fin n)}
  {Y Z : Finset (A n)} {p q : ℕ}

lemma ratio_cost (s : Stage n K) (hk : K ≤ k) (dif : t+4*step K ≤ u)
    (ht : 1 ≤ t) (hi : u ≤ 2*k) :
    ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have up : 0 < (u:ℝ) := Nat.cast_pos.mpr (by omega)
  have np := s.toLarge.pos
  have pos := s.kmin
  have four : (u:ℝ) ≤ 4*((k-1:ℕ):ℝ) := by exact_mod_cast (show u ≤ 4*(k-1) by omega)
  have low : 0 ≤ 1-(t:ℝ)/u := sub_nonneg.mpr ((div_le_one up).mpr
    (by exact_mod_cast (show t ≤ u by omega)))
  have sub : (t:ℝ)+4*step K ≤ u := by exact_mod_cast dif
  have gap := mul_le_mul_of_nonneg_right four low
  rw [mul_sub,mul_one,mul_div_cancel₀ _ up.ne'] at gap
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_inv,log_pow,
    Nat.cast_ofNat]
  linarith only [sub,gap,Calendar.step_low s,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < (t:ℝ)/u by positivity))
      (Nat.cast_nonneg (α:=ℝ) (k-1))]

lemma next (s : Stage n K) (hk : K ≤ k) (active : k < target n K)
    (hr : 1 ≤ r) (l : Level S r k)
    (gain : k*log (n:ℝ)+bill n K ≤ volume S (8*r)) :
    More S r k (advance n K k) := by
  let u := k+5*step K
  have q : Stage n k := ⟨s.toLarge,s.low.trans hk,
    active.le.trans (min_le_left _ _)⟩
  have kn : 10^26 ≤ K := by exact_mod_cast s.km
  have w := q.wide
  have h : 0 < step K := by unfold step;omega
  have u2 : u ≤ 2*k := by unfold u step;omega
  have kt : k < advance n K k := lt_min active (by omega)
  have tu : advance n K k + 4*step K ≤ u := by unfold advance u;omega
  have ts : advance n K k ≤ start n := (min_le_left _ _).trans (min_le_left _ _)
  refine via_volume s.toLarge (by omega) hr l kt ts (by omega : advance n K k ≤ u)
    (by omega) (lt_of_lt_of_le ?_ gain) (ratio_cost s hk tu (by omega) u2)
  have price : (10:ℝ)^22 * step K ≤ K := by
    exact_mod_cast (show 10^22 * step K ≤ K from Nat.mul_div_le K _)
  unfold u bill
  push_cast
  linarith only [mul_le_mul_of_nonneg_right price s.toLarge.plus.le,mul_pos s.kp s.toLarge.plus]

end Babai.Alt.Seed
