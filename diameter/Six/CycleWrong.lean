import Six.CycleMasks

/-!
# Errors at wrong images in the first mask test

Paper.tex, lines 140–168. The opening law pays for four disjoint arrows,
including the union over all candidate images. The other error is reduced
to a joint estimate for h pairs of disjoint cycles with specified scores.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleMasks
namespace Six.CycleWrong

variable {n m N T h score : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c d : A n} {x : Fin n}

private noncomputable def eqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

def Rows (w c d : A n) (N T h b : ℕ) (x : Fin n) (σ V : A n) : Prop :=
  let A := fun z => V.val (d.val z)
  let B' := fun z => V.val (c.val (σ.val z))
  ∃ F ⊆ Babai.Alt.segment w x T, F.card = h ∧
    (∀ z ∈ F, d.val z ≠ c.val (σ.val z) ∧ T < period w (A z) ∧
      CycleRead.matched w.val N (A z) (B' z) ∧
      b ≤ (CycleRead.hits w.val N T (V*c).val (V*c*σ).val (A z) (B' z)).card) ∧
    ∀ z ∈ F, ∀ z' ∈ F, z ≠ z' →
      ¬w.val.SameCycle (A z) (A z') ∧ ¬w.val.SameCycle (B' z) (B' z') ∧
      ¬w.val.SameCycle (A z) (B' z')

/-- The second part of the error estimate, after the first mask is fixed. -/
def Joint (μ : Babai.Law B) (w c d : A n) (N T h b : ℕ) (x : Fin n) : Prop :=
  ∀ σ : A n, μ.prob (Rows w c d N T h b x σ) ≤ 1/(100*(n:ℝ))

lemma arrows (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (u c d : A n) :
    μ.prob (fun W => CycleRead.fourArrows w.val (signal u W).val (window n m)
      x c.val d.val) ≤ 1/(10000*(n:ℝ)) := by
  have ht : (@CycleRead.segment _ (eqFin n) w.val (window n m) x).card = window n m := by
    rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
    simpa only [CycleRead.segment, Babai.Alt.segment, Subgroup.coe_pow] using segment_card hx
  refine le_trans (μ.prob_mono ?_) (sc.four law ht u 1 (c⁻¹*d).val)
  rintro W _ ⟨F,hF,hcard,hits,dis⟩
  have e (z) (hz : z ∈ F) : (signal u W).val z = (c⁻¹*d).val z :=
    c.val.eq_symm_apply.mpr (hits z hz).symm
  refine ⟨F,hF,hcard,?_,?_⟩
  · intro z hz y hy
    rw [← e y hy]
    exact dis z hz y hy
  exact fun z hz => signal_graph.mp (e z hz)

def pass (C : Finset (A n)) (w a c u : A n) (N T h score : ℕ)
    (x y : Fin n) (p : A n × A n) : Prop :=
  CycleRead.firstTest (view C) w.val N T h score (mask p).2
    (CycleRead.word (mask p) (a.val,c.val,u.val)) x y

/-- Keep the same possible candidates, but arrange that the chosen
representative witnesses acceptance. -/
lemma wrong_witness (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (hd : d ∈ C) {y : Fin n} (he : d.val x = y) (wrong : y ≠ c.val x)
    {p : A n × A n} (hp : pass C w a c u N T h score x y p) :
    CycleRead.fourArrows w.val (signal u p.1).val T x c.val d.val ∨
      Rows w c d N T h score x (signal u p.1) p.2 := by
  have commD : ∀ v ∈ view C, v * w.val = w.val * v := by
    intro v hv
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    exact congrArg Subtype.val (comm g hg)
  have hp' : @CycleRead.firstTest _ (eqFin n) (view C) w.val N T h score p.2.val
      (a.val * p.2.val * c.val * (signal u p.1).val) x y := by
    rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
    exact hp
  obtain ⟨v,hv,hvy,ev⟩ := CycleRead.wrong_first (a := a.val) (c := c.val)
    (V₀ := p.2.val) (σ := (signal u p.1).val) (N := N) (T := T) (h := h) (b := score)
    (x := x) commD (mem_image_of_mem _ ha) (mem_image_of_mem _ hc) wrong hp'
  have same (z) (hz : z ∈ @CycleRead.segment _ (eqFin n) w.val T x) : d.val z = v z :=
    (@CycleRead.segment_agree_iff _ (eqFin n) w.val d.val v T x z
      (congrArg Subtype.val (comm d hd)) (commD v hv) hz).mpr (he.trans hvy.symm)
  rcases ev with ev|ev
  · obtain ⟨F,hF,hcard,agree,dis⟩ := ev
    exact Or.inl ⟨F,hF,hcard,fun z hz => (same z (hF hz)).trans (agree z hz),dis⟩
  obtain ⟨F,hF,hcard,rows,dis⟩ := ev
  have sub : F ⊆ Babai.Alt.segment w x T := by
    have e : @CycleRead.segment _ (eqFin n) w.val T x = Babai.Alt.segment w x T := by
      rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
      simp only [CycleRead.segment, Babai.Alt.segment, Subgroup.coe_pow]
    rw [← e]
    exact hF
  refine Or.inr ⟨F,sub,hcard,?_,?_⟩
  · intro z hz
    dsimp only
    rw [same z (hF hz)]
    exact rows z hz
  intro z hz z' hz' hne
  dsimp only
  rw [same z (hF hz),same z' (hF hz')]
  exact dis z hz z' hz' hne


/-- A probability for h joint scores, after excluding coincident arrows,
is the only remaining input for all wrong candidates together. -/
theorem false_bound (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (joint : ∀ d ∈ C, d.val x ≠ c.val x → Joint μ w c d N (window n m) h score x)
    (u : A n) :
    (μ.independent μ).prob (fun p => ∃ y, y ≠ c.val x ∧
      pass C w a c u N (window n m) h score x y p) ≤ 101/10000 := by
  let Q (y : Fin n) (p : A n × A n) :=
    y ≠ c.val x ∧ pass C w a c u N (window n m) h score x y p
  have per (y : Fin n) (_ : y ∈ univ) : (μ.independent μ).prob (Q y) ≤
      1/(10000*(n:ℝ)) + 1/(100*(n:ℝ)) := by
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

end Six.CycleWrong
end
