import Six.RouteSelection
import Six.RouteDistance
import Six.RouteProperties
import Six.RouteMeet

/-!
# Common experiment for the early reset and late fixed-letter exits

The same experiment estimates two collision counts, the mean proportion
of starting letters failing in two groups, and the shortage probability for
fresh letters at each depth. See paper.tex 1889–1914, 2380–2391, 2664–2673.
-/
noncomputable section
namespace Six.RouteGiven
open Babai.Alt Finset Real Diameter250 CostBounds RouteRec RouteLeaf RouteSetup
  RouteLate RouteTriple
variable {n m h i k : ℕ} {w σ τ : A n} {P : _root_.Law (A n)}
  {z : OnAlt.Vector n k} {ord : WalkState.Ordinary (A n)} {X s r : ℝ}

open scoped Classical

attribute [local irreducible] RouteBatch.batch

/-- The tuple condition is imposed only at the upper endpoint. -/
def Experiments (n : ℕ) : Prop :=
  ∀ {m h : ℕ} (w : A n) (P : _root_.Law (A n)),
    start n ≤ m → 4*m ≤ n → (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ) →
    (m:ℝ) ≤ (NestSquare.fixed w.val)^2/(3*n) →
    NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) →
    (RouteExitTuple.asMean P).Mixes (Tuples n ⌈100000*(2:ℝ)^h*log (n:ℝ)⌉₊) (n:ℝ)⁻¹ →
    Estimates w P m h

/-- Choosing the pins and pool is deferred to RouteLayer.arrange. -/
def layers (hn : Room n) (A B : Babai.Alt.A n) : Layers n where
  U := domain A B
  g i := (path A B i).failure
  F := NestChain.pins A.val B.val
  pin _ _ := ⟨0,by have := hn.size; omega⟩
  pool _ := ∅

variable {A B : Babai.Alt.A n}

lemma cutoff (hn : Room n) : eta n ≤ 0.0005 := by
  have h := hn.power (x := -0.1158) (y := 0) (by norm_num)
  rw [rpow_zero] at h
  change log (n:ℝ)^10 * eta n ≤ 1 at h
  have hp : 0 < eta n := rpow_pos_of_pos hn.pos _
  linarith only [h,mul_le_mul_of_nonneg_right (RouteLayer.spare hn) hp.le,hp]

lemma good (hn : Room n) (A B : Babai.Alt.A n) (i : ℕ)
    (hc : Caps (RouteBatch.batch (trial A B i) 400))
    (h0 : 0 ≤ X) (hd : ∀ j, TraceFinal.D z ((path A B i).w j) ≤ X) :
    (path A B i).Good (layers hn A B) z i X := by
  refine ⟨RouteProperties.fixed A B i,hd,h0,?_,fun _ => le_rfl,?_⟩
  · intro x hx
    exact flat hn.pos hc x ((mem_filter.mp hx).2.trans (cutoff hn))
  · intro x _ a ha t r
    exact two hc x a ha t r

lemma low (hn : Room n) (A B : Babai.Alt.A n) (i : ℕ) (a : Fin n) :
    0 ≤ (layers hn A B).g i a := by
  exact sum_nonneg fun j _ => by split; exact le_rfl; exact (path A B i).p.nn j

lemma cut (hn : Room n) (A B : Babai.Alt.A n) (i : ℕ) (a : Fin n) :
    a ∈ (layers hn A B).U i ↔ (layers hn A B).g i a ≤ eta n :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma supply (hn : Room n) (sel : Selected A B m h) (i : ℕ) (hi : i < h) :
    ∃ V : Finset (Fin n), m ≤ V.card ∧ V ⊆ (layers hn A B).U i ∧
      ∀ a ∈ V, a ∈ (layers hn A B).F (i+1) :=
  ⟨fresh A B i, sel.supply i hi, filter_subset _ _,fun _ ha => (mem_filter.mp ha).2⟩

theorem early (hn : Room n)
    (hs : 1 ≤ X) (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hf : NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ))
    (hw : TraceFinal.D z w ≤ X) (hl : ord.L w ≤ ord.R * X^2)
    (ho : ∀ b, P.mass b ≠ 0 → ord.L b ≤ ord.R*X^2)
    (he : OnAlt.Energy z P ≤ X^2) (est : Estimates w P m h) :
    ∃ L, BlockStop.Given L z ord (X * log (n:ℝ)^3) m h := by
  have hp := zero_lt_one.trans_le hs
  obtain ⟨σ,τ,hσ,hτ,dσ,dτ,sel⟩ := RouteSelection.choose hn hp ht he est
  let A := conj w σ
  let B := conj w τ
  refine ⟨layers hn A B,fun i _ => NestChain.pins_succ _ _ i,
    fun i _ => low hn A B i,sel.avg,fun i _ => cut hn A B i,supply hn sel,?_⟩
  intro i hi
  have hc := RouteProperties.caps hn ht hf sel i hi
  have hd := RouteDistance.early hn hs hw dσ dτ i
  have hr := RouteDistance.ordinary hn hs hl (ho _ hσ) (ho _ hτ) i
  have hl' := hn.plus
  exact ⟨_,_,path A B i,good hn A B i hc (by positivity) hd,hr⟩

theorem late (hn : Room n) (hs : 1 ≤ s) (hr : r ≤ 0.808)
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hf : NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ))
    (hw : TraceFinal.D z w ≤ s*(n:ℝ)^(0.002+fee r+0.00001))
    (he : OnAlt.Energy z P ≤ (50000*s)^2) (est : Estimates w P m h) :
    ∃ L, RouteLayer.Given L z s r m h := by
  have hp := zero_lt_one.trans_le hs
  obtain ⟨σ,τ,_,_,dσ,dτ,sel⟩ := RouteSelection.choose hn (Y := 50000*s) (by positivity)
    ht he est
  let A := conj w σ
  let B := conj w τ
  refine ⟨layers hn A B,fun i _ => NestChain.pins_succ _ _ i,
    fun i _ => low hn A B i,sel.avg,fun i _ => cut hn A B i,supply hn sel,?_⟩
  intro i hi
  have hc := RouteProperties.caps hn ht hf sel i hi
  have hd := RouteDistance.late hn hs hr hw dσ dτ i
  exact ⟨_,_,path A B i,good hn A B i hc (by unfold RouteLayer.price; positivity) hd⟩

theorem input {u e : ℝ} (hn : Room n) (exp : Experiments n)
    (hs : 1 ≤ s) (hr : r ≤ 0.808) (hu : 0.06 ≤ u) :
    RouteLayer.Input z s r e ⌈(n:ℝ)^u⌉₊ := by
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have hm : start n ≤ ⌈(n:ℝ)^u⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hn.start_le.trans ((pow_le_pow_right₀ hl (by decide : (5:ℕ) ≤ 10)).trans
      (hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
        (show 1/10^12 ≤ u by linarith only [hu])).trans (Nat.le_ceil _))))
  intro w P hw hcount hf hmixed hg hsize ht
  exact late hn hs hr ht hf hw hg (exp w P hm hsize ht hcount hf hmixed)

end Six.RouteGiven
