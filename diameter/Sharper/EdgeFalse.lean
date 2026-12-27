import EdgeScales
import EdgeOutside
import EdgeGood

/-! Bound false matches jointly with the preliminary loop test. The
graph and overlap estimates are unconditional. For the remaining term
the second draw is independent of the loop test on the first draw. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeFalse
open Diameter250.Code EdgeSetup

variable {n m : ℕ} {w u a b d : A n} {B : Finset (A n)}
    {μ : Babai.Law B} {T : Finset (Fin n)}

private lemma extend_interval (h : Data n m) (ht : T.card = lengthT n m) :
    ∃ D : Finset (Fin n), T ⊆ D ∧ D.card = span n m true := by
  obtain ⟨D,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ T)
    (ht.le.trans (EdgeScales.under h)) (by rw [card_univ,Fintype.card_fin]; exact h.long.range.le)
  exact ⟨D,sub,eq⟩

private lemma more {D : Finset (Fin n)} (sub : T ⊆ D)
    (R : Finset (Fin n × Fin n)) (f g : Perm (Fin n)) (V : A n) :
    matchesOn T R f g V ⊆ matchesOn D R f g V := by
  intro z hz
  obtain ⟨inT,matchZ⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨sub inT,matchZ⟩

private lemma graph_bound (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (u : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => 3*4 ≤ (matchesOn T (graph u) f g W⁻¹).card) ≤ 1/(10000*(n:ℝ)) := by
  obtain ⟨D,sub,eq⟩ := extend_interval h ht
  refine le_trans (μ.prob_mono ?_) ((h.draw law).graph_bound eq u f g)
  intro W _ hw
  exact hw.trans (card_le_card (more sub _ _ _ _))

private lemma overlap_bound (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (hu : (fixed u).card = m) (w : A n) (f : Perm (Fin n)) (b : A n) :
    (μ.independent μ).prob (fun p => 3*32 ≤
      (Draw.overlap T (light w (width n m)) f b u p.1 p.2).card) ≤ 1/(10000*(n:ℝ)) := by
  obtain ⟨D,sub,eq⟩ := extend_interval h ht
  let R := light w (width n m)
  have two : 2*(R.card:ℝ) ≤ (n:ℝ)*m := by
    have q : (2:ℝ) ≤ quotaH n m := by
      exact_mod_cast (show 2 ≤ quotaH n m by have := quota_lo n m; omega)
    exact (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)).trans (EdgeScales.pool h w)
  have sz : (span n m true:ℝ)*R.card ≤ 5*log (n:ℝ)*(n:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α:=ℝ) (span n m true)),
      mul_le_mul_of_nonneg_right h.long.above h.room.pos.le,
      mul_nonneg h.room.plus.le (sq_nonneg (n:ℝ))]
  refine le_trans ((μ.independent μ).prob_mono ?_)
    ((h.draw law).rare_overlap eq h.long.upperM hu f b sz)
  intro p _ hp
  refine hp.trans (card_le_card ?_)
  intro z hz
  obtain ⟨hm,hi⟩ := mem_filter.mp hz
  obtain ⟨y,hy,e⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨more sub _ _ _ _ hm,mem_map.mpr ⟨y,sub hy,e⟩⟩

private lemma allow (h : Data n m) {p : ℝ} (good : 4*(charge n)⁻¹ ≤ p) :
    1/(10000*(n:ℝ)) ≤ 1/(10000*(m:ℝ))*p := by
  have np := h.room.pos
  have mp := h.mp
  have cp : 0 < charge n := rpow_pos_of_pos np _
  have cap : (m:ℝ) * charge n ≤ n := by
    apply (mul_le_mul_of_nonneg_right h.high cp.le).trans
    rw [charge,← rpow_add np]
    exact (rpow_le_rpow_of_exponent_le h.room.one.le
      (by norm_num : (804:ℝ)/1000+975/10000 ≤ 1)).trans (rpow_one _).le
  have pay : (m:ℝ) ≤ n*p := by
    have v := (le_div_iff₀ cp).mpr cap
    rw [div_eq_mul_inv] at v
    exact v.trans (mul_le_mul_of_nonneg_left
      (by linarith only [good,inv_nonneg.mpr cp.le]) np.le)
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pay]

private lemma gated {G P : A n → Prop} {Q : A n × A n → Prop} {r s : ℝ}
    (hs : 0 ≤ s) (bad : μ.prob P ≤ r)
    (req : ∀ W V, Q (W,V) → G W)
    (each : ∀ W, ¬ P W → μ.prob (fun V => Q (W,V)) ≤ s) :
    (μ.independent μ).prob Q ≤ r + s * μ.prob G := by
  refine le_trans ?_ (add_le_add bad (le_refl _))
  have eq : μ.prob P + s * μ.prob G = μ.mean (fun W => bit (P W) + s * bit (G W)) := by
    rw [μ.mean_add,μ.scale]
    rfl
  rw [Babai.Law.independent_prob,eq]
  apply μ.mono
  intro W _
  by_cases hp : P W
  · rw [bit_yes hp]
    exact (μ.prob_le_one _).trans (le_add_of_nonneg_right (mul_nonneg hs (bit_pos _)))
  rw [bit_no hp,zero_add]
  by_cases hg : G W
  · rw [bit_yes hg,mul_one]
    exact each W hp
  rw [bit_no hg,mul_zero]
  exact (μ.zero_prob (fun V _ e => hg (req W V e))).le

private lemma left_joint (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (hwrong : ∀ z ∈ T, a.val z ≠ d.val z) (b u : A n) :
    (μ.independent μ).prob (fun p => loops T u p.1 ∧ leftTest T 2 a b u d p) ≤
      1/(10000*(n:ℝ)) := by
  rw [Babai.Law.independent_swap,Babai.Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) (graph_bound h law ht u
    ((V*b)⁻¹).val ((V*b)⁻¹*(a⁻¹*d)).val)
  intro W _ he
  exact (show 3*4 ≤ 6*2 by decide).trans ((show 6*2 ≤
    (leftScore T (readLeft (word a b u W V) (V*b)) d).card from he.2).trans
    (card_le_card (left_false hwrong)))

private lemma right_joint (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (ha : a*w = w*a) (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (hu : (fixed u).card = m)
    (ok : 4*(charge n)⁻¹ ≤ μ.prob (loops T u))
    (light_bound : ∀ f g : Perm (Fin n), μ.prob (fun V =>
      6*fullQ w m-108 ≤ (outside T (light w (width n m)) f g V).card) ≤
      1/(10000*(m:ℝ))) :
    (μ.independent μ).prob (fun p => loops T u p.1 ∧
      rightTest T w (width n m) (fullQ w m) a b u d p) ≤
      3/(10000*(m:ℝ))*μ.prob (loops T u) := by
  let R := light w (width n m)
  let P (p : A n × A n) := 3*32 ≤ (Draw.overlap T R d.val b u p.1 p.2).card
  let Q (p : A n × A n) := loops T u p.1 ∧
    rightTest T w (width n m) (fullQ w m) a b u d p ∧ ¬ P p
  have pay := allow h ok
  have mp := h.mp
  rw [show (3:ℝ)/(10000*(m:ℝ))*μ.prob (loops T u) =
    1/(10000*(m:ℝ))*μ.prob (loops T u) + (1/(10000*(m:ℝ))*μ.prob (loops T u) +
    1/(10000*(m:ℝ))*μ.prob (loops T u)) by ring]
  refine le_trans ((μ.independent μ).split_le (P:=P) (Q:=Q) ?_)
    (add_le_add ((overlap_bound h law ht hu w d.val b).trans pay) ?_)
  · intro p _ he
    exact or_iff_not_imp_left.mpr (fun hp => ⟨he.1,he.2,hp⟩)
  refine gated (G:=loops T u) (s:=1/(10000*(m:ℝ))) (by positivity)
    ((graph_bound h law ht u 1 (b⁻¹*d).val).trans pay) (fun _ _ he => he.1) ?_
  intro W hW
  refine le_trans (μ.prob_mono ?_) (light_bound d.val (b*signal u W).val)
  rintro V _ ⟨_,he,ho⟩
  have hc : 6*fullQ w m ≤ (rightScore T w (width n m) (word a b u W V) V d).card := he
  have hd := hc.trans ((card_le_card (right_false ha hwrong)).trans (card_union_le _ _))
  change ¬ 3*32 ≤ (Draw.overlap T R d.val b u W V).card at ho
  change 6*fullQ w m-108 ≤ (outside T R d.val (b*signal u W).val V).card
  have hh : (matchesOn T R d.val (b*signal u W).val V).card ≤
      (Draw.overlap T R d.val b u W V).card + (outside T R d.val (b*signal u W).val V).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro z hz
    by_cases e : (b*signal u W).val z ∈ T.map d.val.toEmbedding
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,e⟩)
  unfold R at *
  omega

theorem left_false_bound (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (hwrong : ∀ z ∈ T, a.val z ≠ d.val z) (hu : (fixed u).card = m) (b : A n) :
    (μ.independent μ).prob (fun p => loops T u p.1 ∧ leftTest T 2 a b u d p) ≤
      3/(10000*(m:ℝ))*μ.prob (loops T u) := by
  have pay := allow h (EdgeGood.enough h law ht hu)
  apply ((left_joint h law ht hwrong b u).trans pay).trans
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num)
    (by positivity)) (μ.prob_nonneg _)

theorem right_false_bound (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (ha : a*w = w*a) (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (hu : (fixed u).card = m) :
    (μ.independent μ).prob (fun p => loops T u p.1 ∧
      rightTest T w (width n m) (fullQ w m) a b u d p) ≤
      3/(10000*(m:ℝ))*μ.prob (loops T u) :=
  right_joint h law ht ha hwrong hu (EdgeGood.enough h law ht hu)
    (EdgeOutside.light_bound h law ht w)

end Diameter250.Faster.Independent.EdgeFalse
end
