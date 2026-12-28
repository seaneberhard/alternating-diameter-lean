import Six.RouteDirty
import Six.RouteEpsilon
import Six.RouteShortStep
import Six.RouteAlternates

/-!
Simultaneous unconditional discard estimate for the three groups of walks,
paper.tex, lines 1894–1914, 2382–2391 and 2663–2673. For each fixed sample
of signs, split the concatenation at either of its two group boundaries.
Two failed groups force a failure on both sides of at least one split.
-/

noncomputable section
namespace Six.RouteUnconditional

open Real Finset Babai.Alt Diameter250 RouteLate OrbitExpose RouteWords NestChain
open scoped Classical

variable {n : ℕ}

private theorem two_fail (P Q R : Prop)
    (h : RouteTriple.majority (decide P) (decide Q) (decide R) = false) :
    (¬ P ∧ ¬ (Q ∧ R)) ∨ (¬ (P ∧ Q) ∧ ¬ R) := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;>
    simp_all [RouteTriple.majority]

def both (w : A n) (u v : List Letter) (x : Fin n) (g : Pair n) :=
  let a := RouteQuery.first w g
  let b := RouteQuery.second w g
  ¬ Retained a b u x ∧ ¬ Retained a b v (eval a b u x)

theorem split (w : A n) (u v t : List Letter) (x : Fin n) :
    uniform (fun g => True ∧ RouteQuery.dirty w u v t x g) ≤
      uniform (both w u (v ++ t) x) + uniform (both w (u ++ v) t x) := by
  apply OrbitFollow.dominated
  intro g hg
  simp only [both, retained_append, eval_append, Equiv.Perm.mul_apply]
  exact two_fail _ _ _ hg.2

private theorem price (hn : Room n) :
    let b := (n:ℝ) * (((RouteEpsilon.M n : ℝ) * RouteEpsilon.eps n)^2)
    b + b ≤ (n:ℝ) * ((eta n)^2 / (4 * (log (n:ℝ))^2)) := by
  have hl := hn.plus
  have heta : 0 ≤ eta n := (rpow_pos_of_pos hn.pos _).le
  have he : 0 ≤ RouteEpsilon.eps n := (rpow_pos_of_pos hn.pos _).le
  have hc : (RouteEpsilon.M n : ℝ) * RouteEpsilon.eps n ≤ eta n / (4 * log (n:ℝ)) := by
    refine (RouteEpsilon.product hn).trans (div_le_div_of_nonneg_left heta (by positivity) ?_)
    nlinarith only [show 1 ≤ log (n:ℝ) by linarith only [hn.long]]
  have hd := pow_le_pow_left₀ (by positivity) hc 2
  dsimp only
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ((add_le_add hd hd).trans ?_) hn.pos.le
  rw [div_pow]
  field_simp
  nlinarith [sq_nonneg (eta n)]


/-- The two splits work for any three alternating groups starting with the
same colour and each of even length. -/
theorem frame (hn : Room n) (w : A n)
    (hs : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ))
    {u v t : List Letter} (hu : Alternates true u true) (hv : Alternates true v true)
    (ht : Alternates true t true) (size : u.length + v.length + t.length ≤ RouteEpsilon.M n) :
    (∑ x, uniform (fun g => True ∧ RouteQuery.dirty w u v t x g)) ≤
      (n:ℝ) * ((eta n)^2 / (4 * (log (n:ℝ))^2)) := by
  have he : 0 ≤ RouteEpsilon.eps n := (rpow_pos_of_pos hn.pos _).le
  have hm := RouteEpsilon.size hn
  have hl := RouteEpsilon.loss hn w hs
  refine (sum_le_sum (s := univ) fun x _ => split w u v t x).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add
    (RouteShortStep.bound w he hm hl hu (hv.append ht) (by rw [List.length_append]; omega))
    (RouteShortStep.bound w he hm hl (hu.append hv) ht (by rw [List.length_append]; omega))).trans
      (price hn)

/-- Summing over the letters first allows the path to be reindexed by
the image after the initial bad step. -/
theorem average (w : A n) (i : ℕ) {B : ℝ}
    (cost : ∀ s : Samples n, (∑ x, uniform (fun g => True ∧ dirty w i s x g)) ≤ B) :
    (∑ x, RouteDirty.raw w i x (fun _ => True)) ≤ B := by
  unfold RouteDirty.raw RouteLaw.Law.mean
  rw [sum_comm]
  simp only [← mul_sum]
  exact ((weight n).mono (f := fun s => ∑ x, uniform (fun g => True ∧ dirty w i s x g))
    (g := fun _ => B) cost).trans_eq ((weight n).const B)


theorem all (hn : Room n) {h : ℕ} (w : A n)
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hs : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ)) :
    ∀ i ≤ h, (∑ x, RouteDirty.raw w i x (fun _ => True)) ≤
      (n:ℝ) * ((eta n)^2 / (4 * (log (n:ℝ))^2)) := by
  intro i hi
  refine average w i fun s => ?_
  have hsize := RouteAlternates.sizes hn ht hi s
  exact frame hn w hs (RouteAlternates.alt hn i s.1) (RouteAlternates.alt hn i s.2.1)
    (RouteAlternates.alt hn i s.2.2) (by omega)

end Six.RouteUnconditional
