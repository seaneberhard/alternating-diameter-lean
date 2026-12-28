import Six.RouteSetup

/-!
The path in the partial-routing construction consists of three groups of
400 signed walks on two conjugates. We bound the length of each sample,
including those not retained, in both metrics. See paper.tex 2380–2397,
2455–2463, 2664–2673 and 3236–3238.
-/
namespace Six.RouteDistance

open Babai.Alt Diameter250 Real TraceFinal CostBounds
open RouteSetup RouteLeaf RouteTriple RouteBatch NestSigned
variable {n k : ℕ}

private theorem three_bound {I : Type} [Fintype I] (v : Walk I n)
    (Λ : A n → ℝ) (sub : ∀ g h, Λ (g*h) ≤ Λ g + Λ h)
    (C : ℝ) (hc : ∀ j, Λ (v.w j) ≤ C) (j : I × I × I) :
    Λ ((three v).w j) ≤ 3 * C := by
  change Λ (v.w j.2.2 * v.w j.2.1 * v.w j.1) ≤ _
  refine (sub _ _).trans ((add_le_add ((sub _ _).trans
    (add_le_add (hc j.2.2) (hc j.2.1))) (hc j.1)).trans ?_)
  exact le_of_eq (by ring)

private theorem path_bound (w σ τ : A n) (Λ : A n → ℝ) (unit : Λ 1 = 0)
    (sub : ∀ g h, Λ (g*h) ≤ Λ g + Λ h) (inv : ∀ g, Λ g⁻¹ = Λ g)
    (R : ℝ) (hR : 0 ≤ R)
    (hσ : Λ w + 2 * Λ σ ≤ R) (hτ : Λ w + 2 * Λ τ ≤ R) (i : ℕ) (j) :
    Λ ((path (conj w σ) (conj w τ) i).w j) ≤
      3 * (400 * ((↑(2*(RoutePrices.blocks n+1)*2^i : ℕ):ℝ) * R)) := by
  have hc (g : A n) (hg : Λ w + 2 * Λ g ≤ R) : Λ (conj w g) ≤ R := by
    apply (sub (g⁻¹ * w) g).trans
    have h := sub g⁻¹ w
    rw [inv] at h
    linarith only [hg,h]
  have h := RouteBatch.short (trial (conj w σ) (conj w τ) i) 400 Λ unit sub _
    (RouteSigned.short _ _ i (RoutePrices.blocks n) Λ unit sub inv R hR (hc σ hσ) (hc τ hτ))
  rw [Nat.cast_ofNat] at h
  exact three_bound _ Λ sub _ h j

theorem late (hn : Room n) {w σ τ : A n} {z : OnAlt.Vector n k} {s r : ℝ}
    (hs : 1 ≤ s) (hr : r ≤ 0.808) (hw : D z w ≤ s*(n:ℝ)^(0.002+fee r+0.00001))
    (hσ : D z σ ≤ 4*(50000*s)) (hτ : D z τ ≤ 4*(50000*s)) (i : ℕ) (j) :
    D z ((path (conj w σ) (conj w τ) i).w j) ≤ RouteLayer.price n s r i := by
  refine le_trans (path_bound w σ τ (D z) (by simp [D]) (D_mul z) (D_inv z)
    _ (by positivity) ?_ ?_ i j) (RoutePrices.late hn hs r hr i)
  · linarith only [hw,hσ,hs]
  · linarith only [hw,hτ,hs]

theorem early (hn : Room n) {w σ τ : A n} {z : OnAlt.Vector n k} {X : ℝ}
    (hs : 1 ≤ X) (hw : D z w ≤ X) (hσ : D z σ ≤ 4*X) (hτ : D z τ ≤ 4*X)
    (i : ℕ) (j) :
    D z ((path (conj w σ) (conj w τ) i).w j) ≤ X*log (n:ℝ)^3 * 2^i / 100 := by
  refine le_trans (path_bound w σ τ (D z) (by simp [D]) (D_mul z) (D_inv z)
    _ (by positivity) ?_ ?_ i j) (RoutePrices.early hn hs i)
  · linarith only [hw,hσ,hs]
  · linarith only [hw,hτ,hs]

theorem ordinary (hn : Room n) {w σ τ : A n} {ord : WalkState.Ordinary (A n)} {X : ℝ}
    (hs : 1 ≤ X) (hw : ord.L w ≤ ord.R * X^2) (hσ : ord.L σ ≤ ord.R * X^2)
    (hτ : ord.L τ ≤ ord.R * X^2) (i : ℕ) (j) :
    ord.L ((path (conj w σ) (conj w τ) i).w j) ≤
      ord.R * (X * log (n:ℝ)^3)^2 * 2^i / 2 := by
  have hp := ord.pos
  have h0 := mul_nonneg hp.le (sq_nonneg X)
  refine le_trans (path_bound w σ τ ord.L ord.unit ord.sub ord.inv
    _ (by positivity) ?_ ?_ i j) (RoutePrices.ordinary hn hs hp i)
  · linarith only [hw,hσ,h0]
  · linarith only [hw,hτ,h0]

end Six.RouteDistance
