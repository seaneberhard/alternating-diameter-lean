import Reduction.Resampling

noncomputable section -- Babai.BootMix
/-! Cheap mixing with no generation assumption on the marking. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)}
  {μ : Law B}

open Cheap
variable (hn : Large n) (hk : 2000 ≤ k)
include hn hk

lemma high (hr : 1 ≤ r)
    (l : Level S r k) (ks : k < start n)
    (high : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S (Cheap.factor n k*r)) :
    Level S ((n:ℝ)^40*r) (start n) := by
  have a := one_le_mul_of_one_le_of_one_le (factor_one (k:=k) hn) hr
  have f := (factor_lt hn hk).le
  have nf : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
  have nr : (1:ℝ) ≤ n := hn.one.le
  rcases Boot.volume_step hn (show r ≤ 2*(Cheap.factor n k*r) by
      linarith only [hr,le_mul_of_one_le_left (zero_le_one.trans hr) (factor_one (k:=k) hn)]) a (zero_le_one.trans hr) l (by omega) ks hn.spare
      (cut_start hn) (cut_lt hn hk) high (ratio hn hk) with e|e
  · apply e.radius
    have b : 2*Cheap.factor n k ≤ (n:ℝ)^8 := by
      have z := pow_le_pow_right₀ nr (by decide : 2 ≤ 8)
      nlinarith only [z,nf,f,sq_nonneg ((n:ℝ)-2)]
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (n:ℝ)^32 * r by positivity)]
  have sp := hn.start_low
  have p := zero_lt_one.trans_le (factor_one (k:=k) hn)
  have e' := transport_to_level (hn.room le_rfl) (by positivity) e
  apply e'.radius
  have s : (start n:ℝ) ≤ n := Nat.cast_le.mpr (by have := hn.spare;omega)
  have b : 2*(Cheap.factor n k*r)+2*r ≤ 4*((n:ℝ)*r) := by
    linarith only [mul_le_mul_of_nonneg_right f (zero_le_one.trans hr),
      mul_le_mul_of_nonneg_right nr (zero_le_one.trans hr)]
  calc
    _ ≤ (n:ℝ)^11*(12*(n:ℝ)^2*(4*(n*r))) := by gcongr
    _ ≤ _ := by
      have h : (48:ℝ) ≤ (n:ℝ)^26 := by
        exact (by linarith : (48:ℝ) ≤ n).trans (le_self_pow₀ nr (by decide))
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)^14*r by positivity)]

theorem cheap_law (hr : 1 ≤ r)
    (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S r) (Tuples n t)) :
    Level S ((n:ℝ)^40*r) (start n) ∨ Level S (log (n:ℝ)^15 * boost n k * r) t := by
  by_cases h : volume S (Cheap.factor n k*r) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · exact .inr (short hn ht hr walk h)
  exact .inl (Boot.high hn hk hr l (kt.trans_le ht) (lt_of_not_ge h))

end Babai.Alt.Boot
end
