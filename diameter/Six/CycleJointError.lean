import Six.CycleSharpTrue
import Six.CycleSharpWrong
import Six.CycleSharpSecond

/-! Joint recovery under the stronger error budget in paper.tex,
lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleTrue Six.CycleWrong
  Six.CycleProof Six.CycleMasks
namespace Six.CycleJointError

variable {n m N : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c : A n} {x : Fin n}

def success (C : Finset (A n)) (w a c u : A n) (N m : ℕ) (x : Fin n) (p : A n × A n) :=
  x ∈ CycleRead.letters
    (CycleRead.firstTest (view C) w.val N (window n m) (quota n m) (thresholdScore w N m))
    (CycleRead.secondTest (view C) w.val (window n m)) (mask p) (a.val,c.val,u.val)

theorem error (sc : Scale n m) (law : Opening μ) (cov : Coverage w N m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) (hu : (fixed u).card = m)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hc : c ∈ C) (hx : window n m ≤ period w x) :
    (μ.independent μ).prob (fun p => ¬ success C w a c u N m x p) ≤ 93/1000000000 := by
  let L (p : A n × A n) := ¬ ∀ y, accept C w a c u m x y p.2 p.1 ↔ y = a.val x
  have l : (μ.independent μ).prob L ≤ 11/1000000000 := by
    rw [Law.independent_swap,Law.independent_prob]
    exact μ.cap _ _ (fun V _ => CycleSharpSecond.second sc law comm ha hx c hu V)
  let P (y : Fin n) (p : A n × A n) :=
    pass C w a c u N (window n m) (quota n m) (thresholdScore w N m) x y p
  have r : (μ.independent μ).prob (fun p => ¬ ∀ y, P y p ↔ y = c.val x) ≤ 82/1000000000 := by
    have good := CycleSharpTrue.true_bound sc law hx comm ha hc classes hu cov
    have bad := CycleSharpWrong.false_bound sc law hx comm ha hc
      (fun d _ _ => CycleDecay.joint_strong sc law classes c d hx) u
    refine ((μ.independent μ).split_le ?_).trans ((add_le_add good bad).trans (by norm_num))
    intro p _ h
    by_contra! e
    apply h
    intro y
    constructor
    · exact fun h => by_contra fun he => e.2 y he h
    rintro rfl
    exact e.1
  refine ((μ.independent μ).split_le ?_).trans ((add_le_add r l).trans (by norm_num))
  intro p _ h
  by_contra e
  obtain ⟨he,he'⟩ := not_or.mp e
  apply h
  refine CycleRead.mem_letters.mpr ⟨not_not.mp he,?_⟩
  simp_rw [second_word]
  exact not_not.mp he'

end Six.CycleJointError
end
