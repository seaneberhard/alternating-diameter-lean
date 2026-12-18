import Radius.Generation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section -- Vtlean / Net
/-!
# Finite-dimensional covering at general scales

The Haar measure calculation generalizes Mathlib's
`Besicovitch.card_le_of_separated` to arbitrary radii and finite indexed families.
-/

open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open MeasureTheory Module Metric
open scoped ENNReal
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compare the volumes of disjoint balls around separated images. We
sum over the original indices, which later serve as coset representatives. -/
theorem image_packing (s : Finset ι) (f : ι → E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (h : ∀ i ∈ s, ‖f i‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2*ε ≤ ‖f i - f j‖) :
    (s.card : ℝ) ≤ ((ε+R)/ε)^(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hpos : 0 < ε+R := by positivity
  have hp : (s : Set ι).PairwiseDisjoint (fun i => Metric.ball (f i) ε) := by
    intro i hi j hj hne
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm,←two_mul]
    exact hsep i hi j hj hne
  have hs : (⋃ i ∈ s, Metric.ball (f i) ε) ⊆ Metric.ball 0 (ε+R) := by
    refine Set.iUnion₂_subset fun i hi => Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    exact add_le_add le_rfl (h i hi)
  have hμ := measure_mono (μ := μ) hs
  rw [measure_biUnion_finset hp (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_of_pos _ hpos] at hμ
  simp only [μ.addHaar_ball_of_pos _ hε, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hμ
  have hc : (s.card : ℝ≥0∞) * ENNReal.ofReal (ε^finrank ℝ E) ≤
      ENNReal.ofReal ((ε+R)^finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hμ
  have ht := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hpos.le _) hc
  rw [div_pow,le_div_iff₀ (pow_pos hε _)]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hε.le _)] using ht

/-- A maximal separated subfamily also covers. This works for a finite
family of indices even when the range of f has repetitions. -/
theorem image_net (s : Finset ι) (f : ι → E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (h : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ∃ t : Finset ι, t ⊆ s ∧ (t.card : ℝ) ≤ ((ε+R)/ε)^(finrank ℝ E) ∧
      ∀ j ∈ s, ∃ i ∈ t, ‖f i - f j‖ ≤ 2*ε := by
  classical
  let sep := fun t : Finset ι => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 2*ε ≤ ‖f i - f j‖
  have ne : (s.powerset.filter sep).Nonempty := ⟨∅,by simp [sep]⟩
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image _ Finset.card ne
  obtain ⟨hsub,hsep⟩ := Finset.mem_filter.mp ht
  have hsub' := Finset.mem_powerset.mp hsub
  refine ⟨t,hsub',image_packing t f hR hε (fun _ hi => h _ (hsub' hi)) hsep,?_⟩
  intro j hj
  by_contra! hbad
  have hnj : j ∉ t := by
    intro hmem
    have := hbad j hmem
    simp at this
    linarith
  have he : sep (insert j t) := by
    intro a ha0 b hb0 hne
    rcases Finset.mem_insert.mp ha0 with rfl | ha <;>
      rcases Finset.mem_insert.mp hb0 with rfl | hb
    · contradiction
    · exact (norm_sub_rev _ _).le.trans' (hbad _ hb).le
    · exact (hbad _ ha).le
    · exact hsep a ha b hb hne
  exact (Finset.card_lt_card (Finset.ssubset_insert hnj)).not_ge
    (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hsub'),he⟩))

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Operators
/-!
# Commutator estimates via the left compression

We measure leakage by ‖P π(g)(1−P)‖. Both g and g⁻¹ have the same
word length so the proof uses no singular-value identity. This costs
only an absolute factor in the error.
-/

open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {A : Type v} [SeminormedRing A] {S : Finset G} {δ W R : ℝ} {m : ℕ}

/-- The data of an isometric group action and a bicontractive projection.
The algebra can be the real continuous endomorphisms of a Hilbert space. -/
structure Compression (G : Type u) [Group G] (A : Type v) [SeminormedRing A] where
  act : G →* A
  P : A
  act_le : ∀ x, ‖act x‖ ≤ 1
  idem : P * P = P
  proj : ‖P‖ ≤ 1
  compl : ‖1-P‖ ≤ 1

namespace Compression
variable (p : Compression G A)

def loss (g : G) := ‖p.P * p.act g * (1-p.P)‖

def move (g : G) := ‖p.P * (p.act g - 1)‖

def compression (g : G) := p.P * p.act g * p.P

theorem mul_contr_left {a b : A} (ha : ‖a‖ ≤ 1) : ‖a*b‖ ≤ ‖b‖ :=
  (norm_mul_le a b).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem mul_contr_right {a b : A} (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ ‖a‖ :=
  (norm_mul_le a b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)

theorem act_cancel (g : G) : p.act g * p.act g⁻¹ = 1 := by
  rw [←map_mul, mul_inv_cancel,map_one]

@[simp] theorem act_norm (B : A) (g : G) : ‖B * p.act g‖ = ‖B‖ := by
  apply le_antisymm (mul_contr_right (p.act_le g))
  have h : ‖B * p.act g * p.act g⁻¹‖ ≤ ‖B * p.act g‖ := mul_contr_right (p.act_le _)
  rwa [mul_assoc,p.act_cancel,mul_one] at h

theorem delta_norm (g : G) : ‖p.act g - 1‖ ≤ 2 := by
  have h := p.act_le 1
  rw [map_one] at h
  exact (norm_sub_le_of_le (p.act_le g) h).trans (by norm_num)

theorem proj_act (g : G) : ‖p.P * p.act g‖ ≤ 1 := by
  rw [p.act_norm]
  exact p.proj

theorem split (a b : A) :
    a*b = a*(p.P*b) + a*(1-p.P)*b := by noncomm_ring

theorem split_bound (a b : A) (ha : ‖a‖ ≤ 1) :
    ‖a*b‖ ≤ ‖p.P*b‖ + ‖a*(1-p.P)‖ * ‖b‖ := by
  rw [p.split a b]
  exact norm_add_le_of_le (mul_contr_left ha) (norm_mul_le _ _)

@[simp] theorem proj_compl : p.P * (1-p.P) = 0 := by rw [mul_sub,mul_one,p.idem,sub_self]

theorem loss_mul (g h : G) : p.loss (g*h) ≤ p.loss h + p.loss g := by
  unfold loss
  rw [map_mul,← mul_assoc,mul_assoc (p.P * p.act g)]
  have hh : ‖p.act h * (1-p.P)‖ ≤ 1 := (mul_contr_left (p.act_le h)).trans p.compl
  exact (p.split_bound _ _ (p.proj_act g)).trans (by
    rw [← mul_assoc p.P (p.act h)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hh))

@[simp] theorem loss_one : p.loss 1 = 0 := by simp [loss]

theorem word_loss (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hR : 0 ≤ R) {x : G} (hx : x ∈ ball S R) :
    p.loss x ≤ R * δ := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hR).mp hx
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hδ)
  clear hx hl
  induction w with
  | nil => simp
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    have ht : t ∈ S := hw.1.elim id (fun h => inv_inv t ▸ hs _ h)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (p.loss_mul _ _).trans (add_le_add (ih hw.2) (hd _ ht))

@[simp] theorem move_inv (g : G) : p.move g⁻¹ = p.move g := by
  unfold move
  rw [← p.act_norm (p.P * (p.act g⁻¹ - 1)) g,mul_assoc,sub_mul,one_mul,
      ←map_mul,inv_mul_cancel,map_one,←neg_sub,mul_neg,norm_neg]

theorem move_conj (g t : G) :
    p.move (g⁻¹*t*g) ≤ p.move t + 2*p.loss g⁻¹ := by
  have he : p.P * (p.act (g⁻¹*t*g) - 1) = p.P*p.act g⁻¹*(p.act t-1)*p.act g := by
    rw [map_mul,map_mul,mul_sub,mul_one,mul_sub,mul_one,sub_mul,mul_assoc p.P (p.act g⁻¹) (p.act g),
      ←map_mul p.act g⁻¹ g,inv_mul_cancel,map_one,mul_one]
    noncomm_ring
  unfold move loss
  rw [he,p.act_norm]
  apply (p.split_bound _ _ (p.proj_act g⁻¹)).trans
  rw [mul_comm 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (p.delta_norm t) (norm_nonneg _))

theorem double_bound (a b : G) :
    ‖p.P * (p.act a-1) * (p.act b-1)‖ ≤ p.move a * p.move b + p.loss a * 2 := by
  rw [p.split (p.P * (p.act a-1)) (p.act b-1)]
  apply norm_add_le_of_le (norm_mul_le _ _)
  have he : p.P * (p.act a-1) * (1-p.P) = p.P * p.act a * (1-p.P) := by
    rw [mul_sub p.P, mul_one,sub_mul,p.proj_compl,sub_zero]
  rw [he]
  exact norm_mul_le_of_le le_rfl (p.delta_norm b)

theorem delta_difference (a b : G) :
    p.act (a*b) - p.act (b*a) =
      (p.act a-1)*(p.act b-1) - (p.act b-1)*(p.act a-1) := by
  rw [map_mul,map_mul]
  noncomm_ring

theorem difference_bound (a b : G) :
    ‖p.P * (p.act (a*b) - p.act (b*a))‖ ≤
      2*p.move a*p.move b + 2*(p.loss a + p.loss b) := by
  rw [p.delta_difference, mul_sub, ← mul_assoc, ← mul_assoc]
  exact (norm_sub_le_of_le (p.double_bound a b) (p.double_bound b a)).trans (le_of_eq (by ring))

theorem bracket_difference (a b g : G) :
    p.act (g⁻¹*bracket a b*g) - 1 =
      p.act (g⁻¹*a⁻¹*b⁻¹) * (p.act (a*b)-p.act (b*a)) * p.act g := by
  rw [mul_sub,sub_mul,← map_mul,← map_mul,← map_mul,← map_mul,bracket_def]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,map_one]

theorem move_bracket (a b g : G) :
    p.move (g⁻¹*bracket a b*g) ≤
      2*p.move a*p.move b + 2*(p.loss a + p.loss b) + 2*p.loss (g⁻¹*a⁻¹*b⁻¹) := by
  unfold move
  rw [p.bracket_difference, ←mul_assoc, ←mul_assoc, p.act_norm]
  apply (p.split_bound _ _ (p.proj_act _)).trans
  rw [mul_comm 2 (p.loss _)]
  exact add_le_add (p.difference_bound a b) (mul_le_mul_of_nonneg_left
    ((norm_sub_le_of_le (p.act_le _) (p.act_le _)).trans (by norm_num)) (norm_nonneg _))

theorem comm_bound (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hW : 0 ≤ W) (m : ℕ) :
    CommBound S W m (10*(W+m)*δ) p.move := by
  intro a ha b hb g hg A hA ham hbm
  have h₁ := p.word_loss hs hδ hd hW ha
  have h₂ := p.word_loss hs hδ hd hW hb
  have h₃ := p.word_loss hs hδ hd (by positivity : 0 ≤ (m:ℝ)+W+W)
    (mem_ball_mul (by positivity) hW (mem_ball_mul (Nat.cast_nonneg _) hW (mem_ball_inv hg)
      (mem_ball_inv ha)) (mem_ball_inv hb))
  have hm := mul_le_mul ham hbm (show 0 ≤ p.move b from norm_nonneg _) hA
  apply (p.move_bracket a b g).trans
  nlinarith [mul_nonneg hW hδ,mul_nonneg (Nat.cast_nonneg m) hδ]

theorem compression_norm (g : G) : ‖p.compression g‖ ≤ 1 :=
  (mul_contr_right p.proj).trans (p.proj_act g)

/-- For a left compression compare the inverse orbit representatives.
This is the estimate used in the rank-D² covering argument. -/
theorem collision (x y : G) :
    p.move (x⁻¹*y) ≤ ‖p.compression x⁻¹-p.compression y⁻¹‖ + (p.loss x⁻¹+p.loss y⁻¹) := by
  have he : p.P * (p.act (x⁻¹*y)-1) * p.act y⁻¹ =
      (p.compression x⁻¹-p.compression y⁻¹) +
        (p.P*p.act x⁻¹*(1-p.P)-p.P*p.act y⁻¹*(1-p.P)) := by
    rw [mul_assoc, sub_mul,one_mul,←map_mul,mul_inv_cancel_right]
    unfold compression
    noncomm_ring
  unfold move
  rw [←p.act_norm _ y⁻¹,he]
  exact norm_add_le_of_le le_rfl (norm_sub_le _ _)

end Compression

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Evaluation
/-!
# Commutator motion without the norm of the evaluation vector

Apply the algebraic identity before evaluating. Each surviving term has
one small left factor and one orbit increment, so constants cancel.
-/

open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

namespace Compression
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : Compression G (E →L[ℝ] E))
variable {S : Finset G} {v : E} {L R δ W M ρ A : ℝ}

def orbit (v : E) (x : G) := p.P (p.act x v - v)

def orbitSize (v : E) (x : G) := ‖p.act x v - v‖

theorem orbit_mul (v : E) (x y : G) :
    p.orbitSize v (x*y) ≤ p.orbitSize v y + p.orbitSize v x := by
  have he : p.act (x*y) v - v = p.act x (p.act y v - v) + (p.act x v - v) := by
    rw [map_mul,mul_apply_eq_comp,map_sub]
    abel
  unfold orbitSize
  rw [he]
  exact norm_add_le_of_le (((p.act x).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (p.act_le x))) le_rfl

theorem orbit_word (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hL : 0 ≤ L)
    (h : ∀ t ∈ S, p.orbitSize v t ≤ L) (hR : 0 ≤ R) {x : G} (hx : x ∈ ball S R) :
    p.orbitSize v x ≤ R*L := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hR).mp hx
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hL)
  clear hx hl
  induction w with
  | nil => simp [orbitSize]
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    have ht : t ∈ S := hw.1.elim id (fun h => inv_inv t ▸ hs _ h)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (p.orbit_mul v _ _).trans (add_le_add (ih hw.2) (h _ ht))

theorem orbit_delta (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hL : 0 ≤ L)
    (h : ∀ t ∈ S, p.orbitSize v t ≤ L)
    (hW : 0 ≤ W) (hR : 0 ≤ R) {a x : G} (ha : a ∈ ball S W) (hx : x ∈ ball S R) :
    ‖(p.act a-1) (p.act x v)‖ ≤ (W+2*R)*L := by
  have he : (p.act a-1) (p.act x v) = (p.act (a*x) v-v) - (p.act x v-v) := by
    rw [map_mul,mul_apply_eq_comp,sub_apply,
      one_apply_eq_self]
    abel
  rw [he]
  exact (norm_sub_le_of_le
    (p.orbit_word hs hL h (add_nonneg hW hR) (mem_ball_mul hW hR ha hx))
    (p.orbit_word hs hL h hR hx)).trans (le_of_eq (by ring))

theorem moved_delta (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hR : 0 ≤ R)
    {q a : G} (hq : q ∈ ball S R) (ha : p.move a ≤ A) :
    ‖p.P*p.act q*(p.act a-1)‖ ≤ A + 2*R*δ := by
  apply (p.split_bound _ _ (p.proj_act _)).trans
  exact add_le_add ha ((mul_le_mul (p.word_loss hs hδ hd hR hq)
    (p.delta_norm a) (norm_nonneg _) (mul_nonneg hR hδ)).trans (le_of_eq (by ring)))

theorem orbit_difference (v : E) (a b g x : G) :
    p.orbit v (g⁻¹*bracket a b*g*x) - p.orbit v x =
      let q := g⁻¹*a⁻¹*b⁻¹
      let u := p.act (g*x) v
      (p.P*p.act q*(p.act a-1)) ((p.act b-1) u) -
        (p.P*p.act q*(p.act b-1)) ((p.act a-1) u) := by
  have he : p.orbit v (g⁻¹*bracket a b*g*x) - p.orbit v x =
      p.P ((p.act (g⁻¹*bracket a b*g)-1) (p.act x v)) := by
    unfold orbit
    rw [←map_sub, map_mul, mul_apply_eq_comp,
      sub_apply,one_apply_eq_self,sub_sub_sub_cancel_right]
  rw [he,p.bracket_difference,p.delta_difference]
  simp only [map_mul,mul_apply_eq_comp,sub_apply,map_sub]

/-- Uniform bound on the change in a projected coefficient. The estimate
is independent of ‖v‖, even when the unprojected orbit has large diameter. -/
theorem orbit_motion (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hL : 0 ≤ L)
    (h : ∀ t ∈ S, p.orbitSize v t ≤ L)
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) {a b g x : G}
    (ha : a ∈ ball S W) (hb : b ∈ ball S W) (hg : g ∈ ball S M) (hx : x ∈ ball S ρ)
    (hA : 0 ≤ A) (ham : p.move a ≤ A) (hbm : p.move b ≤ A) :
    dist (p.orbit v (g⁻¹*bracket a b*g*x)) (p.orbit v x) ≤
      2*(A+2*(M+2*W)*δ)*((W+2*(M+ρ))*L) := by
  have hq : g⁻¹*a⁻¹*b⁻¹ ∈ ball S (M+2*W) := by
    rw [show M+2*W=M+W+W by ring]
    exact mem_ball_mul (by positivity) hW
      (mem_ball_mul hM hW (mem_ball_inv hg) (mem_ball_inv ha)) (mem_ball_inv hb)
  have hgx := mem_ball_mul hM hρ hg hx
  rw [dist_eq_norm,p.orbit_difference]
  dsimp only
  have h₁ := p.moved_delta hs hδ hd (by positivity) hq ham
  have h₂ := p.moved_delta hs hδ hd (by positivity) hq hbm
  have h₃ := p.orbit_delta hs hL h hW (add_nonneg hM hρ) ha hgx
  have h₄ := p.orbit_delta hs hL h hW (add_nonneg hM hρ) hb hgx
  apply (norm_sub_le _ _).trans
  rw [mul_assoc (2:ℝ), two_mul]
  exact add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₁ h₄ (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity)))

end Compression

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Collision
/-!
# Small quotient balls by collision in the compressed operator space

Even if the ambient space is infinite dimensional, all effective
operators here act on the range of the projection.
-/

open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open Module
namespace Compression
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : Compression G (E →L[ℝ] E))
variable {S : Finset G} {δ w C : ℝ}

def space : Submodule ℝ E := p.P.toLinearMap.range

def rank := finrank ℝ p.space

def compressed (g : G) : p.space →L[ℝ] p.space :=
  p.P.rangeRestrict.comp ((p.act g).comp p.space.subtypeL)

theorem compressed_norm (g : G) : ‖p.compressed g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖(p.P * p.act g) x‖ ≤ ‖(x:E)‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (p.proj_act g))

theorem compressed_dist (x y : G) :
    ‖p.compression x-p.compression y‖ ≤ ‖p.compressed x-p.compressed y‖ := by
  refine (p.compression x-p.compression y).opNorm_le_bound (norm_nonneg (p.compressed x-p.compressed y)) ?_
  intro v
  have hv : ‖p.P.rangeRestrict v‖ ≤ ‖v‖ :=
    (p.P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) p.proj)
  exact ((p.compressed x-p.compressed y).le_opNorm (p.P.rangeRestrict v)).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem range_dim (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : finrank ℝ (E →L[ℝ] E) = (finrank ℝ E)^2 := by
  let e : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,finrank_linearMap,pow_two]

def periods (S : Finset G) (w δ : ℝ) := by
  classical
  exact (ball S (2*w)).filter fun z => p.move z ≤ 1/1000+2*w*δ

@[simp] theorem mem_periods {z : G} :
    z ∈ p.periods S w δ ↔ z ∈ ball S (2*w) ∧ p.move z ≤ 1/1000+2*w*δ := by
  classical
  exact Finset.mem_filter

theorem periods_symm : ∀ z ∈ p.periods S w δ, z⁻¹ ∈ p.periods S w δ := by
  intro z hz
  obtain ⟨hz,hd⟩ := (p.mem_periods).mp hz
  exact p.mem_periods.mpr ⟨mem_ball_inv hz,by rwa [p.move_inv]⟩

/-- There are at most 2001^(D²) cells, at radius 1/1000. -/
theorem small_cover [FiniteDimensional ℝ p.space] (hs : ∀ t ∈ S, t⁻¹ ∈ S)
    (hδ : 0 ≤ δ) (hd : ∀ t ∈ S, p.loss t ≤ δ) (hw : 0 ≤ w) :
    ∃ F : Finset G, F ⊆ ball S w ∧ (F.card : ℝ) ≤ 2001^(p.rank^2) ∧
      ∀ y ∈ ball S w, ∃ z ∈ F, z⁻¹*y ∈ p.periods S w δ := by
  obtain ⟨F,hF,hcard,hnet⟩ := image_net (ball S w) (fun x => p.compressed x⁻¹)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1/2000) (fun _ _ => p.compressed_norm _)
  refine ⟨F,hF,?_,?_⟩
  · rw [range_dim] at hcard
    norm_num only [show ((1:ℝ)/2000+1)/(1/2000)=2001 by norm_num] at hcard
    exact hcard
  · intro y hy
    obtain ⟨z,hz,he⟩ := hnet y hy
    refine ⟨z,hz,p.mem_periods.mpr ⟨?_,?_⟩⟩
    · rw [two_mul]
      exact mem_ball_mul hw hw (mem_ball_inv (hF hz)) hy
    · have hxy := (p.compressed_dist z⁻¹ y⁻¹).trans he
      apply (p.collision z y).trans
      linarith [p.word_loss hs hδ hd hw (mem_ball_inv (hF hz)),
        p.word_loss hs hδ hd hw (mem_ball_inv hy)]

omit [Group G] in
theorem cover_count {D : ℕ} {F : Finset G} (hC : log 2001 ≤ C)
    (hF : (F.card : ℝ) ≤ 2001^(D^2)) :
    (F.card : ℝ) ≤ exp (C*(D:ℝ)^2) := by
  apply hF.trans
  have h : log 2001*(D:ℝ)^2 ≤ C*(D:ℝ)^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  apply le_trans _ (exp_le_exp.mpr h)
  rw [mul_comm,← Nat.cast_pow, Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem conjugate_periods {m : ℕ}
    (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ) (hd : ∀ t ∈ S, p.loss t ≤ δ) :
    ∀ z ∈ conjugates S (p.periods S w δ) (m-1),
      p.move z ≤ 1/1000+2*(w+m)*δ := by
  intro z hz
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hz
  have htg : g⁻¹ ∈ ball S (m:ℝ) :=
    ball_mono (Nat.cast_le.mpr (Nat.sub_le m 1)) (mem_ball_inv hg)
  have hu := (p.mem_periods.mp ht).2
  apply (p.move_conj g t).trans
  linarith [p.word_loss hs hδ hd (Nat.cast_nonneg m) htg]

end Compression

end Vtlean.NonVN
end
