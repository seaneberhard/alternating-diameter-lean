import Six.RouteDirty
import Six.RouteFork
import Six.RouteEpsilon
import Six.RouteAlternates

/-! The conditional loss for a fresh start in paper.tex, lines 2391
and 2663–2673. Here it is enough to charge even one failed group. -/

noncomputable section
namespace Six.RouteConditioned

open Babai.Alt Diameter250 NestChain OrbitExpose RouteLate RouteFreshMom
  RouteWords RouteEpsilon
open scoped Classical

variable {n : ℕ}

/-- Failure of the three-group test forces a discard along the full path. -/
theorem discarded (w : A n) (l₁ l₂ l₃ : List Letter) (x : Fin n) (g : Pair n)
    (bad : RouteQuery.dirty w l₁ l₂ l₃ x g) :
    ¬ Retained (OrbitTail.first w.val g) (OrbitTail.second w.val g)
      (l₁ ++ (l₂ ++ l₃)) x := by
  intro ok
  change Retained (RouteQuery.first w g) (RouteQuery.second w g)
    (l₁ ++ (l₂ ++ l₃)) x at ok
  rw [retained_append, retained_append] at ok
  unfold RouteQuery.dirty at bad
  dsimp only at bad
  rw [decide_eq_true ok.1, decide_eq_true ok.2.1, decide_eq_true ok.2.2] at bad
  contradiction

private theorem single (hn : Room n) (w : A n)
    (hs : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ))
    (i : ℕ) (x : Fin n) (s : Samples n)
    (size : 2*2^i + (letters i s.1).length + (letters i s.2.1).length +
      (letters i s.2.2).length ≤ M n)
    {u : List Letter} (eq : letters i s.1 ++ (letters i s.2.1 ++ letters i s.2.2) =
      OrbitExposeTail.initial i ++ u)
    (alt : Alternates (!(axis i true)) u true) :
    uniform (fun g => OrbitRoots.root w.val i x g ∧ dirty w i s x g) ≤
      (eta n * δ n / 16) * uniform (OrbitRoots.root w.val i x) := by
  have hlen := congrArg List.length eq
  simp only [List.length_append] at hlen
  have hu : 2*2^i + u.length ≤ M n := by omega
  have he : 0 ≤ eps n := by unfold eps; positivity
  have hf := RouteFork.bound w i x he (RouteEpsilon.size hn) (loss hn w hs) alt hu
  refine (le_trans (OrbitSlice.uniform_mono ?_) hf).trans ?_
  · rintro g ⟨hg,bad⟩
    refine ⟨hg,?_⟩
    rw [← eq]
    exact discarded w _ _ _ x g bad
  · apply mul_le_mul_of_nonneg_right _ (OrbitSwap.nn _)
    refine (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show u.length ≤ M n by omega)) he).trans ((product hn).trans_eq ?_)
    unfold δ
    have := hn.plus
    field_simp
    ring

/-- Average the uniform bound over the three independent groups of signs. -/
theorem root (hn : Room n) {h : ℕ} (w : A n)
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hs : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ)) :
    ∀ i < h, ∀ x, RouteDirty.raw w i x (OrbitRoots.root w.val i x) ≤
      (eta n * δ n / 16) * uniform (OrbitRoots.root w.val i x) := by
  intro i hi x
  unfold RouteDirty.raw
  refine le_trans ((weight n).mono (g := fun _ =>
    (eta n * δ n / 16) * uniform (OrbitRoots.root w.val i x)) ?_) ((weight n).const _).le
  intro s
  obtain ⟨u,eq,alt⟩ := RouteAlternates.fork hn i s
  exact single hn w hs i x s (RouteAlternates.sizes hn ht hi.le s) eq alt

end Six.RouteConditioned
