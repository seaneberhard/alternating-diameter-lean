import Improved.Hits

/-!
# Recovering the value at a point on a long cycle

For each wrong value at a given point we only have to consider one
representative. A centralising element's action there determines its action
along the full segment.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

namespace Draw
variable (h : Draw μ m t q)
include h

lemma left_false_bound (ht : T.card = t) (hwrong : ∀ z ∈ T, a.val z ≠ d.val z)
    (b u : A n) :
    (μ.independent μ).prob (leftTest T q a b u d) ≤ 2/(10000*(n:ℝ)) := by
  rw [Babai.Law.independent_swap,Babai.Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) ((h.graph_bound ht u ((V*b)⁻¹).val
    ((V*b)⁻¹*(a⁻¹*d)).val).trans (by gcongr;norm_num))
  intro W _ he
  exact (show 3*4 ≤ 6*q by have := h.trial.repeats;omega).trans ((show 6*q ≤
    (leftScore T (readLeft (word a b u W V) (V*b)) d).card from he).trans
    (card_le_card (left_false hwrong)))
lemma right_false_bound (ht : T.card = t) (ha : a*w = w*a)
    (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (u : A n) :
    (μ.independent μ).prob (rightTest T w (20000*m) q a b u d) ≤ 2/(10000*(n:ℝ)) := by
  rw [show (2:ℝ)/(10000*(n:ℝ)) = 1/(10000*(n:ℝ)) + 1/(10000*(n:ℝ)) by ring]
  refine μ.conditional μ (by positivity) (h.graph_bound ht u 1 (b⁻¹*d).val) ?_
  intro W _ hW
  refine le_trans (μ.prob_mono ?_) (h.light_bound ht w d.val (b*signal u W).val)
  intro V _ he
  have hc : 6*q ≤ (rightScore T w (20000*m) (word a b u W V) V d).card := he
  have hd := hc.trans ((card_le_card (right_false ha hwrong)).trans (card_union_le _ _))
  omega

end Draw

lemma decode_bound {G : Type*} {C : Finset G} (ν : Babai.Law C) (P : A n → G → Prop)
    (hn : Room n)
    (he : ∀ c ∈ U, ∀ d ∈ U, c.val x = d.val x → ∀ g, P c g ↔ P d g)
    (ha : ν.prob (fun g => ¬ P a g) ≤ 11/1000)
    (hd : ∀ d ∈ U, a.val x ≠ d.val x → ν.prob (P d) ≤ 2/(10000*(n:ℝ))) :
    ν.prob (fun g => ¬ Decodes U x a (fun d => P d g)) ≤ 1/80 := by
  let Q (y : Fin n) (g : G) := ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y ∧ P d g
  have hq (y) (_ : y ∈ univ) : ν.prob (Q y) ≤ 2/(10000*(n:ℝ)) := by
    by_cases h : ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y
    · obtain ⟨d,hU,rfl,hy⟩ := h
      refine le_trans (ν.prob_mono ?_) (hd d hU hy)
      rintro g _ ⟨c,hc,e,_,hp⟩
      exact (he _ hc _ hU e _).mp hp
    apply ν.cap
    intro g _
    rw [bit_no (show ¬ Q y g from fun ⟨d,hU,e,hy,_⟩ => h ⟨d,hU,e,hy⟩)]
    positivity
  let bad (g : G) := ∃ d ∈ U, a.val x ≠ d.val x ∧ P d g
  have hb : ν.prob bad ≤ (n:ℝ)*(2/(10000*(n:ℝ))) := by
    simpa only [card_univ,Fintype.card_fin] using ν.union_bound univ Q
      (P:=bad) (fun _ _ ⟨d,hU,hx,hp⟩ => ⟨_,mem_univ _,d,hU,rfl,hx,hp⟩) hq
  have hc : (n:ℝ)*(2/(10000*(n:ℝ))) ≤ 1/1000 := by
    have np := hn.pos
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine le_trans (ν.split_le ?_) ((add_le_add ha (hb.trans hc)).trans (by norm_num))
  intro g _ hg
  by_cases ht : P a g
  · right
    by_contra hbad
    exact hg ⟨ht,fun d hU hp => by
      by_contra hneq
      exact hbad ⟨d,hU,Ne.symm hneq,hp⟩⟩
  exact .inl ht

theorem Draw.decode (h : Draw μ m t q)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : (heavy w 1000000 (20000*m)).card ≤ m) (hx : t ≤ period w x) :
    (μ.independent μ).prob (fun p => ¬ Decoded U w (20000*m) t q a b u p x) ≤ 1/40 := by
  let T := segment w x t
  have ht : T.card = t := segment_card hx
  have hl : (μ.independent μ).prob
      (fun p => ¬ Decodes U x a (fun d => leftTest T q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (leftTest T q a b u) h.trial.room ?_
      ((h.left_good ht hu a b).trans (by norm_num)) ?_
    · intro c hc' d hd' he p
      have e (R : A n) : leftScore T R c = leftScore T R d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold leftTest
      rw [e]
    intro d hd' he
    exact h.left_false_bound ht
      (fun _ hz => mt (segment_agree (hc _ ha) (hc _ hd') hz).mp he) _ _
  have hr : (μ.independent μ).prob
      (fun p => ¬ Decodes U x b (fun d => rightTest T w (20000*m) q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (rightTest T w (20000*m) q a b u) h.trial.room ?_
      (h.right_good ht hu hh (hc _ ha) b) ?_
    · intro c hc' d hd' he p
      have e (Z V : A n) : rightScore T w (20000*m) Z V c = rightScore T w (20000*m) Z V d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold rightTest
      rw [e]
    intro d hd' he
    exact h.right_false_bound ht (hc _ ha)
      (fun _ hz => mt (segment_agree (hc _ hb) (hc _ hd') hz).mp he) _
  refine le_trans ((μ.independent μ).split_le ?_) ((add_le_add hl hr).trans (by norm_num))
  exact fun _ _ hbad => not_and_or.mp hbad

end Diameter250.Code
