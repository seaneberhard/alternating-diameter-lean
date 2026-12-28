import Six.WalkIntegral
import Six.TraceQuotients
import Six.RouteCoset

/-! The six stabiliser inequalities of paper.tex, lines 676–681, 1465–1482,
2190–2193 and 2331–2335. A short conjugate of a suitable power can be used
at each word. Different words need not use the same power. -/

open Finset Real Six.WalkIntegral Six.TraceShort Six.RouteCoset

namespace Six.WalkStabiliser
noncomputable section

variable {G X E : Type*} [Group G] [Fintype G]
  [DecidableEq X] [MulAction G X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Metric (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ρ : G →* (E →ₗᵢ[ℝ] E)
  z : E
  L : G → ℝ
  R : ℝ
  pos : 0 < R
  unit : L 1 = 0
  sub : ∀ g h, L (g * h) ≤ L g + L h
  inv : ∀ g, L g⁻¹ = L g

variable (m : Metric G E)

def len (g : G) : ℝ := ell m.ρ m.z m.L m.R g
def ball (r : ℝ) := univ.filter fun g => len m g ≤ r
def fixers (x : X) (r : ℝ) := (ball m r).filter fun g => g • x = x
def orbit (x : X) (r : ℝ) := (ball m r).image fun g => g • x

@[simp] theorem mem_ball {g : G} {r : ℝ} : g ∈ ball m r ↔ len m g ≤ r := by simp [ball]

theorem ball_mono : Monotone (ball m) :=
  fun _ _ h _ hg => (mem_ball m).mpr (((mem_ball m).mp hg).trans h)

theorem ball_one {r : ℝ} (hr : 0 ≤ r) : 1 ∈ ball m r := by
  rw [mem_ball, len, ell, map_one, m.unit]
  change max ‖m.z - m.z‖ _ ≤ r
  simpa using hr

theorem fixers_pos (x : X) {r : ℝ} (hr : 0 ≤ r) : 0 < (fixers m x r).card :=
  card_pos.mpr ⟨1, mem_filter.mpr ⟨ball_one m hr, one_smul _ _⟩⟩

omit [Fintype G] in
theorem len_mul {g h : G} {r s : ℝ} (hg : len m g ≤ r) (hh : len m h ≤ s) :
    len m (g * h) ≤ r + s := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hg
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hh
  have hr := (norm_nonneg _).trans h₁
  have hs := (norm_nonneg _).trans h₃
  refine max_le ?_ (sqrt_le_iff.mpr ⟨add_nonneg hr hs, ?_⟩)
  · rw [map_mul]
    change ‖m.ρ g (m.ρ h m.z) - m.z‖ ≤ _
    rw [← sub_add_sub_cancel (m.ρ g (m.ρ h m.z)) (m.ρ g m.z) m.z, ← map_sub]
    exact (norm_add_le _ _).trans (by rw [(m.ρ g).norm_map, add_comm]; exact add_le_add h₁ h₃)
  · refine (div_le_div_of_nonneg_right (m.sub g h) m.pos.le).trans ?_
    rw [add_div]
    nlinarith only [(sqrt_le_iff.mp h₂).2, (sqrt_le_iff.mp h₄).2, mul_nonneg hr hs]

theorem initial (x : X) {r : ℝ} (hr : 0 < r) :
    (ball m r).card ≤ 1000 * (fixers m x ((A 0 - 1) * r)).card * (orbit m x r).card := by
  refine card_le_mul_card_image (f := fun g => g • x) _ _ ?_
  intro y hy
  have hne : ((ball m r).filter fun g => g • x = y).Nonempty := by
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
    exact ⟨g, mem_filter.mpr ⟨hg, rfl⟩⟩
  obtain ⟨B, hB, hu⟩ := Six.TraceQuotients.stabiliser_fibre m.ρ m.z m.L m.sub m.inv x
    m.pos hr _ hne (fun _ hg => (mem_ball m).mp (mem_filter.mp hg).1)
    (fun _ hg _ hh => (mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
  refine hB.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro g hg
  rw [show A 0 - 1 = 1.415 by norm_num [A]]
  exact mem_filter.mpr ⟨(mem_ball m).mpr (hu g hg).1, (hu g hg).2⟩

theorem disjoint (x : X) {r s : ℝ} {T : Finset X} (hT : T ⊆ orbit m x r) :
    (fixers m x (s - r)).card * T.card ≤
      ((ball m s).filter fun g => g • x ∈ T).card := by
  refine mul_card_image_le_card_of_maps_to (f := fun g => g • x)
    (fun _ hg => (mem_filter.mp hg).2) _ ?_
  intro y hy
  obtain ⟨g, hg, rfl⟩ := mem_image.mp (hT hy)
  refine card_le_card_of_injOn (fun h => g * h) ?_ (fun _ _ _ _ he => mul_left_cancel he)
  intro h hh
  obtain ⟨hb, hx⟩ := mem_filter.mp hh
  have he : (g * h) • x = g • x := by rw [mul_smul, hx]
  have hm := len_mul m ((mem_ball m).mp hg) ((mem_ball m).mp hb)
  rw [add_sub_cancel] at hm
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_ball m).mpr hm, he.symm ▸ hy⟩, he⟩

theorem final (x : X) (r : ℝ) :
    (fixers m x ((A 6 - 1) * r)).card * (orbit m x r).card ≤ (ball m (A 6 * r)).card := by
  rw [sub_mul, one_mul]
  exact (disjoint m x (Subset.refl _)).trans (card_le_card (filter_subset _ _))

variable [DecidableEq G]

/-- Count each possible short power separately. -/
theorem step (x : X) (u w : G) {r : ℝ} (hr : 0 < r) {T : Finset X}
    (hT : T ⊆ orbit m x r) (d : ℕ) (hfix : ∀ y ∈ T, u ^ d • y = y)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.001 * r)
    (i M : ℕ) (hlift : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 →
      Lifts w (u ^ (j*d)) (ball m (A i * r)) M) :
    (fixers m x ((A i - 1) * r)).card * T.card ≤
      (fixers m x ((A (i+1) - 1) * r)).card * maxSlice w (ball m (A i * r)) *
        (10000 * M) := by
  let S := ball m (A i * r)
  let H := fixers m x ((A (i+1) - 1) * r)
  let Y := fun j : ℕ => S.filter fun g => conjugate (u ^ (j*d)) g ∈ H
  have hsub : (S.filter fun g => g • x ∈ T) ⊆ (Icc 1 10000).biUnion Y := by
    intro g hg
    obtain ⟨hb, hy⟩ := mem_filter.mp hg
    obtain ⟨j, hj, hj', hc⟩ := short_conjugate m.ρ m.z m.L m.sub m.inv m.pos g u d hsmall
    refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj,hj'⟩, mem_filter.mpr ⟨hb, ?_⟩⟩
    refine mem_filter.mpr ⟨(mem_ball m).mpr ?_, ?_⟩
    · have hg' : ell m.ρ m.z m.L m.R g ≤ A i * r := (mem_ball m).mp hb
      refine hc.trans ?_
      linarith only [hg', mul_le_mul_of_nonneg_right (radius_gap i) hr.le]
    · rw [conjugate, mul_smul, mul_smul, fixed_by_multiple u d j (hfix _ hy), inv_smul_smul]
  have hbound (j : ℕ) (hj : j ∈ Icc 1 10000) :
      (Y j).card ≤ maxSlice w S * M * H.card := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    refine card_le_mul_card_image_of_maps_to (f := conjugate (u ^ (j*d)))
      (fun _ hg => (mem_filter.mp hg).2) _ ?_
    intro v _
    refine le_trans (card_le_card ?_) ((hlift j hj₁ hj₂).bound v)
    intro g hg
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hg).1).1, (mem_filter.mp hg).2⟩
  rw [sub_mul, one_mul]
  refine (disjoint m x hT).trans <| (card_le_card hsub).trans <| card_biUnion_le.trans ?_
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, Nat.card_Icc, smul_eq_mul]
  change 10000 * (maxSlice w S * M * H.card) ≤ H.card * maxSlice w S * (10000 * M)
  exact le_of_eq (by ac_rfl)


theorem A_ge (i : ℕ) : 1 ≤ A i := by
  unfold A
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.415) (n := i)]

/-- The full contribution from the six stabiliser steps. -/
theorem stabiliser (x : X) (u w : G) {r : ℝ} (hr : 0 < r) {T : Finset X}
    (hT : T ⊆ orbit m x r) (hne : T.Nonempty) (d : ℕ) (hfix : ∀ y ∈ T, u ^ d • y = y)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.001 * r)
    {M : ℕ} (hM : 0 < M) (hlift : ∀ i < 6, ∀ j : ℕ, 1 ≤ j → j ≤ 10000 →
      Lifts w (u ^ (j*d)) (ball m (A i * r)) M) :
    6 * log (T.card : ℝ) ≤ log ((ball m (A 6 * r)).card : ℝ) - log ((ball m r).card : ℝ)
      + ∑ i ∈ range 6, C w (ball m (A i * r)) + (log 1000 + 6 * log (10000 * M)) := by
  have hfixpos (i : ℕ) : 0 < ((fixers m x ((A i - 1) * r)).card : ℝ) := by
    exact_mod_cast fixers_pos m x (mul_nonneg (sub_nonneg.mpr (A_ge i)) hr.le)
  have horb : 0 < ((orbit m x r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (hne.mono hT)
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hvol : 0 < ((ball m r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (ball m r).Nonempty from ⟨1, ball_one m hr.le⟩)
  have hinit := log_le_log hvol (Nat.cast_le (α := ℝ) |>.mpr (initial m x hr))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul
    (mul_pos (by norm_num) (hfixpos 0)).ne' horb.ne', log_mul (by norm_num) (hfixpos 0).ne'] at hinit
  have hf := (Nat.cast_le (α := ℝ)).mpr (final m x r)
  rw [Nat.cast_mul] at hf
  have hend := log_le_log (mul_pos (hfixpos 6) horb) hf
  rw [log_mul (hfixpos 6).ne' horb.ne'] at hend
  let H (i : ℕ) := log ((fixers m x ((A i - 1) * r)).card : ℝ)
  have hi (i : ℕ) (hi : i ∈ range 6) :
      log (T.card : ℝ) ≤ H (i + 1) - H i + C w (ball m (A i * r)) + log (10000 * M) := by
    have hpos := mul_nonneg (zero_le_one.trans (A_ge i)) hr.le
    have hq : 0 < (maxSlice w (ball m (A i * r)) : ℝ) := by
      exact_mod_cast maxSlice_pos w (show (ball m (A i * r)).Nonempty from ⟨1, ball_one m hpos⟩)
    have hm : 0 < 10000 * (M : ℝ) := by positivity
    have hc := (Nat.cast_le (α := ℝ)).mpr (step m x u w hr hT d hfix hsmall i M
      (hlift i (mem_range.mp hi)))
    push_cast at hc
    have hl := log_le_log (mul_pos (hfixpos i) hcard) hc
    rw [log_mul (hfixpos i).ne' hcard.ne',
      log_mul (mul_pos (hfixpos (i+1)) hq).ne' hm.ne',
      log_mul (hfixpos (i+1)).ne' hq.ne'] at hl
    unfold H C
    linarith only [hl]
  have hsum := sum_le_sum hi
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, sum_add_distrib, sum_add_distrib,
    sum_range_sub H, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  unfold H at hsum
  linarith only [hsum, hinit, hend]

end
end Six.WalkStabiliser
