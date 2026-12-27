import EdgeGood
import EdgeTrue
import EdgeFalse

/-! Count errors only where the first draw has enough fixed letters.
A single representative suffices for each possible value at the starting letter. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeRead
open Diameter250.Code EdgeSetup
variable {n m : ℕ} {w u : A n} {x : Fin n}
    {B U : Finset (A n)} {μ : Babai.Law B} {a b : A n}

private lemma decode_bound {G : Type*} {C : Finset G} (ν : Babai.Law C)
    (L : G → Prop) (P : A n → G → Prop)
    {Y : Finset (Fin n)} (hy : ∀ d ∈ U, d.val x ∈ Y) (hY : Y.card ≤ m) (mp : 0 < (m:ℝ))
    (he : ∀ c ∈ U, ∀ d ∈ U, c.val x = d.val x → ∀ g, P c g ↔ P d g)
    {p : ℝ} (hp : 0 ≤ p)
    (hd : ∀ d ∈ U, a.val x ≠ d.val x →
      ν.prob (fun g => L g ∧ P d g) ≤ 3/(10000*(m:ℝ))*p) :
    ν.prob (fun g => L g ∧ P a g ∧ ¬ Decodes U x a (fun d => P d g)) ≤ p/8 := by
  let Q (y : Fin n) (g : G) := ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y ∧ L g ∧ P d g
  have hq (y) (_ : y ∈ Y) : ν.prob (Q y) ≤ 3/(10000*(m:ℝ))*p := by
    by_cases h : ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y
    · obtain ⟨d,hU,rfl,hy⟩ := h
      refine le_trans (ν.prob_mono ?_) (hd d hU hy)
      rintro g _ ⟨c,hc,e,_,hl,ht⟩
      exact ⟨hl,(he _ hc _ hU e _).mp ht⟩
    apply ν.cap
    intro g _
    rw [bit_no (show ¬ Q y g from fun ⟨d,hU,e,hy,_⟩ => h ⟨d,hU,e,hy⟩)]
    positivity
  let bad (g : G) := ∃ d ∈ U, a.val x ≠ d.val x ∧ L g ∧ P d g
  have hb : ν.prob bad ≤ (m:ℝ)*(3/(10000*(m:ℝ))*p) := by
    apply le_trans (ν.union_bound Y Q
      (P:=bad) (fun _ _ ⟨d,hU,hx,ht⟩ => ⟨_,hy d hU,d,hU,rfl,hx,ht⟩) hq)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY) (by positivity)
  have hc : (m:ℝ)*(3/(10000*(m:ℝ))*p) ≤ p/8 := by
    rw [← mul_assoc,← mul_div_assoc,
      show (m:ℝ)*3/(10000*m) = 3/10000 by field_simp]
    linarith only [hp]
  refine le_trans (ν.prob_mono ?_) (hb.trans hc)
  rintro g _ ⟨hl,ht,hg⟩
  by_contra hbad
  exact hg ⟨ht,fun d hU ht' => by
    by_contra hneq
    exact hbad ⟨d,hU,Ne.symm hneq,hl,ht'⟩⟩

private lemma decode_on_segment (h : Data n m) {N : ℕ} (f : Palette w N m)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (T : Finset (Fin n)) (seg : T = segment w x (lengthT n m))
    (enough : 4*(charge n)⁻¹ ≤ μ.prob (loops T u))
    (good : 1/2*μ.prob (loops T u) ≤ (μ.independent μ).prob
      (fun p => loops T u p.1 ∧ leftTest T 2 a b u a p ∧
        rightTest T w (width n m) (fullQ w m) a b u b p))
    (left : ∀ d : A n, (∀ z ∈ T, a.val z ≠ d.val z) →
      (μ.independent μ).prob (fun p => loops T u p.1 ∧ leftTest T 2 a b u d p) ≤
        3/(10000*(m:ℝ))*μ.prob (loops T u))
    (right : ∀ d : A n, (∀ z ∈ T, b.val z ≠ d.val z) →
      (μ.independent μ).prob (fun p => loops T u p.1 ∧
        rightTest T w (width n m) (fullQ w m) a b u d p) ≤
        3/(10000*(m:ℝ))*μ.prob (loops T u)) :
    (charge n)⁻¹ ≤ (μ.independent μ).prob (fun p =>
      Readable U w (width n m) (lengthT n m) (fullQ w m) a b u p x) := by
  have loc : ∀ d ∈ U, d.val x ∈ colour w (period w x) :=
    fun d hd => mem_colour.mpr (period_commutes (hc d hd) x)
  have cap := f.colour_le (period_pos w x) (period_le w x)
  have agree (c : A n) (hc' : c ∈ U) (d : A n) (hd' : d ∈ U) (z : Fin n) (hz : z ∈ T) :
      c.val z = d.val z ↔ c.val x = d.val x :=
    segment_agree (t:=lengthT n m) (hc _ hc') (hc _ hd') (seg ▸ hz)
  let r := μ.prob (loops T u)
  have hp : 0 ≤ r := μ.prob_nonneg _
  have hl : (μ.independent μ).prob (fun p => loops T u p.1 ∧ leftTest T 2 a b u a p ∧
      ¬ Decodes U x a (fun d => leftTest T 2 a b u d p)) ≤ r/8 := by
    refine decode_bound (μ.independent μ) (fun p => loops T u p.1) (leftTest T 2 a b u) loc cap h.mp ?_ hp ?_
    · intro c hc' d hd' he p
      have e (R : A n) : leftScore T R c = leftScore T R d := by
        apply filter_congr
        intro z hz
        rw [(agree c hc' d hd' z hz).mpr he]
      unfold leftTest
      rw [e]
    intro d hd' he
    exact left d (fun z hz => mt (agree a ha d hd' z hz).mp he)
  have hr : (μ.independent μ).prob (fun p => loops T u p.1 ∧
      rightTest T w (width n m) (fullQ w m) a b u b p ∧
      ¬ Decodes U x b (fun d => rightTest T w (width n m) (fullQ w m) a b u d p)) ≤ r/8 := by
    refine decode_bound (μ.independent μ) (fun p => loops T u p.1)
      (rightTest T w (width n m) (fullQ w m) a b u) loc cap h.mp ?_ hp ?_
    · intro c hc' d hd' he p
      have e (Z V : A n) : rightScore T w (width n m) Z V c = rightScore T w (width n m) Z V d := by
        apply filter_congr
        intro z hz
        rw [(agree c hc' d hd' z hz).mpr he]
      unfold rightTest
      rw [e]
    intro d hd' he
    exact right d (fun z hz => mt (agree b hb d hd' z hz).mp he)
  let P (p : A n × A n) := Readable U w (width n m) (lengthT n m) (fullQ w m) a b u p x
  have d : 1/2*r ≤ (μ.independent μ).prob P + (r/8 + r/8) := by
    refine good.trans (((μ.independent μ).split_le (P:=P) ?_).trans
      (add_le_add le_rfl (((μ.independent μ).split_le (fun _ _ h => h)).trans (add_le_add hl hr))))
    rintro p _ ⟨loop,l,r'⟩
    by_cases hP : P p
    · exact Or.inl hP
    right
    unfold P Readable at hP
    rw [← seg] at hP
    rcases not_and_or.mp hP with bad|bad
    · exact Or.inl ⟨loop,l,bad⟩
    exact Or.inr ⟨loop,r',bad⟩
  change _ ≤ (μ.independent μ).prob P
  change 4*(charge n)⁻¹ ≤ r at enough
  linarith only [enough,d]

theorem decode (h : Data n m) (law : Mask μ) {N : ℕ} (f : Palette w N m)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : 1000000*(heavy w 1000000 (width n m)).card ≤ n)
    (hx : lengthT n m ≤ period w x) :
    (charge n)⁻¹ ≤ (μ.independent μ).prob (fun p =>
      Readable U w (width n m) (lengthT n m) (fullQ w m) a b u p x) := by
  let T := segment w x (lengthT n m)
  have ht : T.card = lengthT n m := segment_card hx
  exact decode_on_segment h f hc ha hb T rfl (EdgeGood.enough h law ht hu)
    (EdgeTrue.both h law ht hu hh (hc _ ha) b)
    (fun _ hwrong => EdgeFalse.left_false_bound h law ht hwrong hu b)
    (fun _ hwrong => EdgeFalse.right_false_bound h law ht (hc _ ha) hwrong hu)

end Diameter250.Faster.Independent.EdgeRead
end
