import Six.RouteUnconditional
import Six.RouteConditioned
import Six.RouteUniform
import Six.RouteFirst
import Six.RouteNext

/-!
# The remaining collision estimate suffices for both fixed-letter exits

The walks have an even number of alternating blocks. This is needed
across the boundaries of the three groups in paper.tex 1894–1914.
The two counts for distinct sign strings are the only input below
after the candidate path and the short-cycle estimates have been proved.
-/
noncomputable section
namespace Six.RouteFinish

open Real Finset Babai.Alt Diameter250 RouteDirty

variable {n : ℕ}

def Counts (n : ℕ) : Prop :=
  ∀ {h : ℕ} (w : A n) (P : _root_.Law (A n)),
    (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ) →
    (RouteExitTuple.asMean P).Mixes (Tuples n (RouteDirty.size n h)) (n:ℝ)⁻¹ →
    RouteMeet.Counts w P h

lemma fixed_bound (hn : Room n) {m : ℕ} (w : A n) (hm : start n ≤ m)
    (hf : (m:ℝ) ≤ (NestSquare.fixed w.val)^2/(3*n)) :
    (n:ℝ)^(0.5:ℝ) ≤ NestSquare.fixed w.val := by
  have h1 : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  have hn' := hn.pos
  have h2 := (le_div_iff₀ (by positivity : (0:ℝ) < 3*n)).mp (h1.trans hf)
  rw [show (0.5:ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  exact sqrt_le_iff.mpr ⟨by unfold NestSquare.fixed; positivity,by linarith only [hn',h2]⟩

lemma raw (hn : Room n) (counts : Counts n)
    (dirty : ∀ {h : ℕ} (w : A n),
      (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ) →
      NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ) → RouteDirty.Tests w h) :
    RouteGiven.Experiments n := by
  intro m h w P hm _ ht hf hs mix
  have hf' := fixed_bound hn w hm hf
  have mom : RouteFreshMom.Tests w h :=
    ⟨RouteFirst.first hn w ht hf' hs,RouteNext.next hn w ht hf'⟩
  have htn := RouteDirty.fits hn ht
  exact ⟨RouteMeet.one hn ht hs (counts w P ht mix),RouteMeet.two hn ht hs (counts w P ht mix),
    avg hn htn mix (dirty w ht hs),supply hn htn mix hm hf mom (dirty w ht hs)⟩

theorem experiments (hn : Room n) (counts : Counts n) : RouteGiven.Experiments n :=
  raw hn counts fun {_} w ht hs =>
    ⟨RouteUnconditional.all hn w ht hs,RouteConditioned.root hn w ht hs⟩

end Six.RouteFinish
#print axioms Six.RouteFinish.experiments
