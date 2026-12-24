import Improved.Palette
import Improved.Hits
import Improved.Uncrossed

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

lemma allow (a : ℝ) (ha : 0 ≤ a) : a/(10000*(n:ℝ)) ≤ a/(10000*(m:ℝ)) := by
  have mp := h.trial.mp
  apply div_le_div_of_nonneg_left ha (by positivity)
  gcongr
  exact h.trial.mn

lemma left_false_bound (ht : T.card = t) (hwrong : ∀ z ∈ T, a.val z ≠ d.val z)
    (b u : A n) :
    (μ.independent μ).prob (leftTest T q a b u d) ≤ 3/(10000*(m:ℝ)) := by
  rw [Babai.Law.independent_swap,Babai.Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) ((h.graph_bound ht u ((V*b)⁻¹).val
    ((V*b)⁻¹*(a⁻¹*d)).val).trans ((show (1:ℝ)/(10000*(n:ℝ)) ≤ 3/(10000*(n:ℝ)) by gcongr;norm_num).trans
      (h.allow 3 (by norm_num))))
  intro W _ he
  exact (show 3*4 ≤ 6*q by have := h.trial.repeats;omega).trans ((show 6*q ≤
    (leftScore T (readLeft (word a b u W V) (V*b)) d).card from he).trans
    (card_le_card (left_false hwrong)))

lemma right_false_bound (ht : T.card = t) (ha : a*w = w*a)
    (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (hu : (fixed u).card = m) :
    (μ.independent μ).prob (rightTest T w (lightCap n m t) q a b u d) ≤ 3/(10000*(m:ℝ)) := by
  let R := light w (lightCap n m t)
  have sz : (t:ℝ)*R.card ≤ 3*log (n:ℝ)*(n:ℝ)^2 := by
    have p := h.trial.room.pos
    unfold R
    linarith only [mul_le_mul_of_nonneg_left (light_three w m t) (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_right h.trial.above p.le,mul_nonneg h.trial.room.plus.le (sq_nonneg (n:ℝ))]
  let P (p : A n × A n) := 3*32 ≤ (overlap T R d.val b u p.1 p.2).card
  let Q (p : A n × A n) := rightTest T w (lightCap n m t) q a b u d p ∧ ¬P p
  rw [show (3:ℝ)/(10000*(m:ℝ)) = 1/(10000*(m:ℝ)) +
      (1/(10000*(m:ℝ)) + 1/(10000*(m:ℝ))) by ring]
  refine le_trans ((μ.independent μ).split_le (P:=P) (Q:=Q) ?_)
    (add_le_add ((h.rare_overlap ht h.trial.upperM hu d.val b sz).trans (h.allow 1 (by norm_num))) ?_)
  · intro p _ he
    exact or_iff_not_imp_left.mpr (fun hp => ⟨he,hp⟩)
  refine μ.conditional μ (by positivity) ((h.graph_bound ht u 1 (b⁻¹*d).val).trans (h.allow 1 (by norm_num))) ?_
  intro W _ hW
  refine le_trans (μ.prob_mono ?_) (h.light_bound ht w d.val (b*signal u W).val)
  rintro V _ ⟨he,ho⟩
  have hc : 6*q ≤ (rightScore T w (lightCap n m t) (word a b u W V) V d).card := he
  have hd := hc.trans ((card_le_card (right_false ha hwrong)).trans (card_union_le _ _))
  change ¬ 3*32 ≤ (overlap T R d.val b u W V).card at ho
  change 6*q-108 ≤ (outside T R d.val (b*signal u W).val V).card
  have hh : (matchesOn T R d.val (b*signal u W).val V).card ≤
      (overlap T R d.val b u W V).card + (outside T R d.val (b*signal u W).val V).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro z hz
    by_cases e : (b*signal u W).val z ∈ T.map d.val.toEmbedding
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,e⟩)
  unfold R at *
  omega

end Draw

lemma decode_bound {G : Type*} {C : Finset G} (ν : Babai.Law C) (P : A n → G → Prop)
    {Y : Finset (Fin n)} (hy : ∀ d ∈ U, d.val x ∈ Y) (hY : Y.card ≤ m) (mp : 0 < (m:ℝ))
    (he : ∀ c ∈ U, ∀ d ∈ U, c.val x = d.val x → ∀ g, P c g ↔ P d g)
    (ha : ν.prob (fun g => ¬ P a g) ≤ 11/1000)
    (hd : ∀ d ∈ U, a.val x ≠ d.val x → ν.prob (P d) ≤ 3/(10000*(m:ℝ))) :
    ν.prob (fun g => ¬ Decodes U x a (fun d => P d g)) ≤ 1/80 := by
  let Q (y : Fin n) (g : G) := ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y ∧ P d g
  have hq (y) (_ : y ∈ Y) : ν.prob (Q y) ≤ 3/(10000*(m:ℝ)) := by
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
  have hb : ν.prob bad ≤ (m:ℝ)*(3/(10000*(m:ℝ))) := by
    apply le_trans (ν.union_bound Y Q
      (P:=bad) (fun _ _ ⟨d,hU,hx,hp⟩ => ⟨_,hy d hU,d,hU,rfl,hx,hp⟩) hq)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY) (by positivity)
  have hc : (m:ℝ)*(3/(10000*(m:ℝ))) ≤ 1/1000 := by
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

theorem Draw.decode (h : Draw μ m t q) {N : ℕ} (f : Palette w N m)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (hx : t ≤ period w x) :
    (μ.independent μ).prob (fun p => ¬ Decoded U w (lightCap n m t) t q a b u p x) ≤ 1/40 := by
  have loc : ∀ d ∈ U, d.val x ∈ colour w (period w x) :=
    fun d hd => mem_colour.mpr (period_commutes (hc d hd) x)
  have cap := f.colour_le (period_pos w x) (period_le w x)
  let T := segment w x t
  have ht : T.card = t := segment_card hx
  have hl : (μ.independent μ).prob
      (fun p => ¬ Decodes U x a (fun d => leftTest T q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (leftTest T q a b u) loc cap h.trial.mp ?_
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
      (fun p => ¬ Decodes U x b (fun d => rightTest T w (lightCap n m t) q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (rightTest T w (lightCap n m t) q a b u) loc cap h.trial.mp ?_
      (h.right_good ht hu hh (hc _ ha) b) ?_
    · intro c hc' d hd' he p
      have e (Z V : A n) : rightScore T w (lightCap n m t) Z V c = rightScore T w (lightCap n m t) Z V d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold rightTest
      rw [e]
    intro d hd' he
    exact h.right_false_bound ht (hc _ ha)
      (fun _ hz => mt (segment_agree (hc _ hb) (hc _ hd') hz).mp he) hu
  refine le_trans ((μ.independent μ).split_le ?_) ((add_le_add hl hr).trans (by norm_num))
  exact fun _ _ hbad => not_and_or.mp hbad

end Diameter250.Code
