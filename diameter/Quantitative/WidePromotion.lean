import Quantitative.WideForecast
import Quantitative.Narrow

/-!
# A frequent period and the interface for level growth
-/

open Real Finset Vtlean.NonVN
noncomputable section

namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}

lemma broad_peak {g : A n} {d : ℕ} {W : ℝ} (p : Peak g d) (h : 1 + log (n:ℝ) ≤ W) (hs : W ≤ (n:ℝ)^(2/1000:ℝ)) :
    (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card := by
  have a := p.multiples (a:=1) Nat.zero_lt_one
  simp only [one_dvd,filter_true,card_univ,Fintype.card_fin,Nat.cast_one,one_mul] at a
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (p.pos.trans_le p.top)
  have hc : (n:ℝ) ≤ (colour g d).card^(2:ℕ) * (n:ℝ)^(2/1000:ℝ) := by
    rw [sq]
    exact a.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.length) (Nat.cast_nonneg _))
      (h.trans hs) (by linarith [log_nonneg (Nat.one_le_cast.mpr
        (show 1 ≤ n from p.pos.trans_le p.top))]) (by positivity))
  have b : ((n:ℝ)^(499/1000:ℝ))^2 ≤ ((colour g d).card:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn (2/1000))
    rw [← rpow_mul_natCast hn.le,← rpow_add hn]
    norm_num at hc ⊢
    exact hc
  exact le_of_sq_le_sq b (Nat.cast_nonneg _)

end Decoder

variable {n K : ℕ} {S : Finset (A n)} {R : ℝ}

structure TunedGates (p : Parameters) (S : Finset (A n)) (R : ℝ) (K : ℕ) : Prop where
  large : 3 ≤ n
  scale : 8*((K:ℝ)+10) ≤ log (n:ℝ)
  rounding : 2 ≤ p.ζ * start n
  base : 1 ≤ R
  initial : Level S R (start n)
  terminal : ∀ r ≥ R, Level S r (start n) → (n:ℝ)^p.δ ≤ volume S r →
    diam S ≤ (n:ℝ)^p.finish * r
  fixed : ∀ r ≥ R, (n:ℝ)^p.finish * r < diam S → Tight S (36*r)
  promote : ∀ r ≥ R, ∀ k ≥ start n, Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    ∀ w m, Usable S r K w m → Tight S (36*r) → p.C*k*log (n:ℝ) ≤ volume S r →
    volume S (36*r) - volume S r ≤ p.c*volume S r →
    Level S (p.run*r) (p.nextLevel k)

end Babai.Alt
