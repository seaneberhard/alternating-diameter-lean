import Quantitative.Surface

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}
variable {m N t q K : ℕ} {R : ℝ}

structure Usable (S : Finset (A n)) (R : ℝ) (K : ℕ) (w : A n) (m : ℕ) : Prop where
  powers : ShortPowers S R w (n^K)
  root : √(n:ℝ) ≤ (m:ℝ)
  images : ∀ {t : ℕ} (T : Fin t → Fin n)
    {d : ℕ}, 0 < d → d ≤ n →
    ((listImages S (2*R) T (colour w d)).card:ℝ) ≤ 2 * exp (201/100*(volume S (36*R) - volume S R))

structure Screen (S : Finset (A n)) (R : ℝ) (K : ℕ) (w : A n) (m : ℕ) : Prop where
  usable : ∀ r ≥ R, Tight S (36*r) → ∀ {k : ℕ}, start n ≤ k →
    (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) → Level S r k → Usable S r K w m
  increment : ∀ r ≥ R, Tight S (36*r) → ∀ {k : ℕ}, start n ≤ k →
    (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) → Level S r k →
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r)

end Babai.Alt
end
