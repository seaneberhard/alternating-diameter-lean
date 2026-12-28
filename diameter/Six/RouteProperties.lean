import Six.RouteSetup
import Six.RouteCaps
import Six.NestSquare

/-! The walks from two selected conjugators, paper.tex lines 1894–1914,
2382–2398 and 2663–2673. Conjugation preserves the number of letters in
cycles of length one or two. All three batches fix the prescribed pins. -/

namespace Six.RouteProperties

open Babai.Alt Diameter250 RouteSetup NestSigned
variable {n : ℕ}

attribute [local irreducible] RouteBatch.batch
set_option maxHeartbeats 120000

/-- The number of short cycles is charged by counting their letters,
which are precisely the fixed points of the square. -/
lemma short_count (w σ : A n) :
    ((NestChain.short (conj w σ).val).card : ℝ) = NestSquare.fixed (w.val ^ 2) := by
  change ((NestChain.short (σ.val⁻¹ * w.val * σ.val)).card : ℝ) = _
  rw [NestChain.short_conjugate, Finset.card_map, sq]
  rfl

theorem caps (hn : Room n) {m h : ℕ} {w σ τ : A n}
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hf : NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ))
    (sel : Selected (conj w σ) (conj w τ) m h) (i : ℕ) (hi : i ≤ h) :
    RouteTriple.Caps (RouteBatch.batch (trial (conj w σ) (conj w τ) i) 400) := by
  refine RouteCaps.caps hn (trial (conj w σ) (conj w τ) i) (sel.one i hi) (sel.two i hi) ?_
  let f := (NestChain.short (conj w σ).val).card
  have hτ : (NestChain.short (conj w τ).val).card ≤ f := by
    exact Nat.cast_le (α := ℝ) |>.mp ((short_count w τ).trans (short_count w σ).symm).le
  have hcount : (f:ℝ) ≤ (n:ℝ)^(0.809:ℝ) := (short_count w σ).le.trans hf.le
  exact (RouteSigned.bad (conj w σ) (conj w τ) i (RoutePrices.blocks n) f le_rfl hτ).trans
    (RoutePrices.missing hn ht hi hcount)

private theorem fixed_three {I : Type} [Fintype I] (v : RouteLeaf.Walk I n) (a : Fin n)
    (hv : ∀ j, (v.w j).val a = a) (j : I × I × I) :
    ((RouteTriple.three v).w j).val a = a := by
  change (v.w j.2.2).val ((v.w j.2.1).val ((v.w j.1).val a)) = a
  rw [hv, hv, hv]

/-- This holds for every sign string, including paths whose success flag is false. -/
theorem fixed (A B : Babai.Alt.A n) (i : ℕ) (j) (a : Fin n)
    (ha : a ∈ NestChain.pins A.val B.val i) : ((path A B i).w j).val a = a := by
  exact fixed_three (RouteBatch.batch (trial A B i) 400) a
    (RouteBatch.fixed (trial A B i) 400 a (fun s => RouteSigned.fixed A B i _ s a ha)) j

end Six.RouteProperties
