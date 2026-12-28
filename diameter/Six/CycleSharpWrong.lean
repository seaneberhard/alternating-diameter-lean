import Six.CycleSharp
import Six.CycleDecay

/-! The false first image at the accuracy for paper.tex, lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleTrue Six.CycleWrong
  Six.CycleProof
namespace Six.CycleSharpWrong
variable {n m N h score : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c : A n} {x : Fin n}

private noncomputable def eqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

lemma arrows (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (u c d : A n) :
    μ.prob (fun W => CycleRead.fourArrows w.val (signal u W).val (window n m)
      x c.val d.val) ≤ 1/(1000000000*(n:ℝ)) := by
  have ht : (@CycleRead.segment _ (eqFin n) w.val (window n m) x).card = window n m := by
    rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
    simpa only [CycleRead.segment, Babai.Alt.segment, Subgroup.coe_pow] using segment_card hx
  refine le_trans (μ.prob_mono ?_) (CycleSharp.four sc law ht u 1 (c⁻¹*d).val)
  rintro W _ ⟨F,hF,hcard,hits,dis⟩
  have e (z) (hz : z ∈ F) : (signal u W).val z = (c⁻¹*d).val z :=
    c.val.eq_symm_apply.mpr (hits z hz).symm
  refine ⟨F,hF,hcard,?_,?_⟩
  · intro z hz y hy
    rw [← e y hy]
    exact dis z hz y hy
  exact fun z hz => signal_graph.mp (e z hz)

theorem false_bound (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (joint : ∀ d ∈ C, d.val x ≠ c.val x → ∀ σ, μ.prob (Rows w c d N (window n m) h score x σ) ≤ 1/(1000000000*(n:ℝ)))
    (u : A n) :
    (μ.independent μ).prob (fun p => ∃ y, y ≠ c.val x ∧
      pass C w a c u N (window n m) h score x y p) ≤ 2/1000000000 := by
  let Q (y : Fin n) (p : A n × A n) :=
    y ≠ c.val x ∧ pass C w a c u N (window n m) h score x y p
  have per (y : Fin n) (_ : y ∈ univ) : (μ.independent μ).prob (Q y) ≤
      1/(1000000000*(n:ℝ)) + 1/(1000000000*(n:ℝ)) := by
    by_cases hy : ∃ d ∈ C, d.val x = y ∧ y ≠ c.val x
    · obtain ⟨d,hd,rfl,hne⟩ := hy
      refine μ.conditional μ (by positivity) (arrows sc law hx u c d) ?_
      intro W _ hW
      refine (μ.prob_mono ?_).trans (joint d hd hne (signal u W))
      intro V _ hV
      exact (wrong_witness comm ha hc hd rfl hV.1 hV.2).resolve_left hW
    apply (μ.independent μ).cap
    intro p _
    rw [bit_no (by
      rintro ⟨hne,d,hd,he,_⟩
      obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
      exact hy ⟨d',hd',he,hne⟩)]
    positivity
  refine ((μ.independent μ).union_bound univ Q (fun _ _ ⟨y,hy⟩ =>
    ⟨y,mem_univ y,hy⟩) per).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := sc.room.pos
  exact le_of_eq (by field_simp; ring)

end Six.CycleSharpWrong
end
