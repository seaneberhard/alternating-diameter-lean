import Six.CycleSharp

/-! The second test at the accuracy required in paper.tex, lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250 Diameter250.Code
open Six.CycleInterval Six.CycleList Six.CycleSecond
namespace Six.CycleSharpSecond
variable {n m : ℕ} {B C : Finset (A n)} {μ : Babai.Law B} {u w a c : A n} {x : Fin n}

lemma union_images (hn : Room n) (P : Fin n → A n → Prop)
    (per : ∀ y, μ.prob (P y) ≤ 1/(1000000000*(n:ℝ))) :
    μ.prob (fun W => ∃ y, P y W) ≤ 1/1000000000 := by
  refine (μ.union_bound univ P (fun _ _ ⟨y,hy⟩ => ⟨y,mem_univ _,hy⟩)
    (fun y _ => per y)).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := hn.pos
  exact le_of_eq (by field_simp)

lemma false_second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c u V : A n) :
    μ.prob (fun W => ∃ y, a.val x ≠ y ∧ accept C w a c u m x y V W) ≤ 1/1000000000 := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  refine union_images sc.room (fun y W => a.val x ≠ y ∧ accept C w a c u m x y V W) ?_
  intro y
  by_cases hy : ∃ d ∈ C, d.val x = y ∧ a.val x ≠ y
  · obtain ⟨d,hd,rfl,hne⟩ := hy
    have wrong : ∀ z ∈ T, a.val z ≠ d.val z := by
      intro z hz he
      exact hne ((CycleRead.segment_agree_iff
        (congrArg Subtype.val (comm a ha)) (congrArg Subtype.val (comm d hd))
        (w := w.val) (x := x) (z := z) (T := window n m) hz).mp he)
    refine le_trans (μ.prob_mono ?_) (CycleSharp.graph_bound sc law hT u ((V*c)⁻¹).val
      ((V*c)⁻¹*(a⁻¹*d)).val)
    intro W _ h
    obtain ⟨_,d',hd',he,hs⟩ := h
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd'
    refine hs.trans ((card_le_card ?_).trans (card_le_card
      (left_false (b := c) (u := u) (W := W) (V := V) wrong)))
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans ((CycleRead.segment_agree_iff
      (congrArg Subtype.val (comm e he')) (congrArg Subtype.val (comm d hd))
      (w := w.val) (x := x) (z := z) (T := window n m) hz).mpr he)⟩
  apply μ.cap
  intro W _
  rw [bit_no (by
    rintro ⟨hne,d,hd,he,_⟩
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd
    exact hy ⟨e,he',he,hne⟩)]
  positivity

theorem second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c : A n) (hu : (fixed u).card = m) (V : A n) :
    μ.prob (fun W => ¬ ∀ y, accept C w a c u m x y V W ↔ y = a.val x) ≤ 11/1000000000 := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  let P (W : A n) := ∀ y, accept C w a c u m x y V W ↔ y = a.val x
  have h : μ.prob (fun W => ¬ P W) ≤ 1/100000000 + 1/1000000000 := by
    refine (μ.split_le ?_).trans (add_le_add (CycleSharp.fixed_count sc law hT hu ((V*c)⁻¹).val)
      (false_second sc law comm ha hx c u V))
    intro W _ fail
    by_contra! hf
    apply fail
    intro y
    constructor
    · exact fun h => by_contra fun he => hf.2 y (Ne.symm he) h
    rintro rfl
    refine ⟨a.val, mem_image_of_mem _ ha, rfl, ?_⟩
    have hit := hf.1
    have big : (12:ℝ) ≤ (hits T (fixed u) ((V*c)⁻¹).val W⁻¹).card := by
      linarith only [hit,CycleConcentration.large_rate sc]
    rw [← left_true T a c u W V] at big
    exact_mod_cast big
  exact h.trans (by norm_num)

end Six.CycleSharpSecond
end
