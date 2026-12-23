import Quantitative.Surface

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}
variable {m N t q K : ℕ} {R : ℝ}

structure Narrow (S : Finset (A n)) (R : ℝ) (K : ℕ) (w : A n) (m : ℕ) : Prop where
  family : Family w (n^K) m
  powers : ShortPowers S R w (n^K)
  root : √(n:ℝ) ≤ (m:ℝ)
  images : ∀ r ≥ R, Tight S (36*r) → ∀ {t : ℕ} (T : Fin t → Fin n)
    {d : ℕ}, 0 < d → d ≤ n →
    ((listImages S (2*r) T (colour w d)).card:ℝ) ≤ 2 * exp (2*(volume S (36*r) - volume S r))
  increment : ∀ r ≥ R, Tight S (36*r) → ∀ {k : ℕ}, 1 ≤ k →
    (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) → Level S r k →
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r)

lemma Narrow.rich (hn : 0 < n) (c : Narrow S R K w m) (hr : R ≤ r) (sep : Tight S (36*r)) :
    Rich S r K w m :=
  ⟨c.family,c.powers.mono hr,c.root,sep.separated hn,fun T => c.images r hr sep T⟩

end Babai.Alt
end
