import Six.PromoBudget
import Six.PromoStrong
import Six.PromoMass

/-! Exceptional draws for fixed words and wide data, paper.tex lines 3050–3058
and 3076. The full shift space is available when every shift is eligible. -/

noncomputable section
namespace Six.PromoBad

open Finset Real PromoAverage PromoHistories PromoRetention PromoCross PromoKernel
open PromoMass PromoSuccess CyclePredict
open scoped Classical

variable {n d t m w D s h k a : ℕ} {X : Type} [Fintype X]

/-- Recover the rejected fraction from the estimate for the retained set. -/
theorem discarded (hn : 0 < D) (f : Short t D m X → Prop) {δ : ℝ}
    (h : avg (fun v i j => ((univ.filter (fun x => ¬ f (v,i,j,x))).card : ℝ)) ≤
      Fintype.card (TwoLists m X) * δ) :
    ((univ.filter fun z => ¬ f z).card : ℝ) ≤ δ * Fintype.card (Short t D m X) := by
  have keep := retain hn f h
  have split : ((univ.filter f).card : ℝ) + ((univ.filter fun z => ¬ f z).card : ℝ) =
      Fintype.card (Short t D m X) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) f).trans card_univ
  linarith only [keep, split]

variable {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)] [DecidableEq X] [Nonempty X]
variable (P : Setup u d X D s t w h m) (Z : Original u d t w)

/-- For each eligible unshifted dataset, the rejected draws occupy at
most ten to the minus one hundred of the shifts and the two training lists. -/
theorem fraction
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card : ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U V ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → Fin n,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (hS : ∀ v, eligible P Z hn V v)
    (herror : error P.N Δ b ε u d k a ≤ (10 : ℝ)^(-100 : ℤ)) :
    ((univ.filter fun z : Short t D m X =>
      ¬ (actual P).Good len a (colour u d).card b V (allowance U P.N ε m h k) ε
        (Equiv.refl _) (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)).card : ℝ) ≤
      (10 : ℝ)^(-100 : ℤ) * Fintype.card (Short t D m X) := by
  have hb := bad_average P Z hσ hτ peak hn hcut hΔ stable len hh hk ha hN hc hB hg hg'
    b hε hU himages univ (fun v _ => hS v)
  simp only [mem_univ, ite_true] at hb
  refine discarded hn (fun z : Short t D m X =>
    (actual P).Good len a (colour u d).card b V (allowance U P.N ε m h k) ε
      (Equiv.refl _) (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)) ?_
  exact hb.trans (mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg _))

#print axioms fraction

end Six.PromoBad
