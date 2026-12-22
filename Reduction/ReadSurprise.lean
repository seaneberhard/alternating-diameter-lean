import Reduction.Recovery

/-! §7. The surprise of the observed restriction.  Use the posterior
threshold list from Recovery, which has at most exp s entries and
charges at least s units of log loss to each miss. -/

noncomputable section
open Real Finset Classical
namespace Babai.Alt.Reading
open Vtlean.NonVN Nest Cube Finish

variable {G Y : Type*} {B : Finset G}

/-- Every observed value contributes one to the mean reciprocal probability. -/
theorem mean_inv_mass [DecidableEq Y] (h : B.Nonempty) (f : G → Y) :
    (Law.uniform h).mean (fun x => ((Law.uniform h).mass f (f x))⁻¹) =
      ((B.image f).card : ℝ) := by
  let μ := Law.uniform h
  have ht : ∀ x ∈ B, f x ∈ B.image f := fun _ hx => mem_image_of_mem _ hx
  rw [← μ.push_sum f ht (fun y => (μ.mass f y)⁻¹)]
  have pos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  have step (y : Y) (hy : y ∈ B.image f) : μ.mass f y * (μ.mass f y)⁻¹ = 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have w : 0 < μ.weight x := by
      change 0 < (B.card : ℝ)⁻¹ * ∑ z ∈ B, (if z = x then (1:ℝ) else 0)
      simpa [hx] using inv_pos.mpr pos
    exact mul_inv_cancel₀ (w.trans_le (μ.mass_point f x)).ne'
  rw [sum_congr rfl step]
  simp

/-- Jensen at the mean reciprocal probability, using the logarithm's tangent. -/
theorem surprise_le_log_count [DecidableEq Y] (h : B.Nonempty) (f : G → Y) :
    (Law.uniform h).info f ≤ log ((B.image f).card : ℝ) := by
  let μ := Law.uniform h
  let m : ℝ := (B.image f).card
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr (h.image f))
  have eq : μ.mean (fun x => (μ.mass f (f x))⁻¹) = m := mean_inv_mass h f
  calc
    μ.info f ≤ μ.mean (fun x => log m + (m⁻¹ * (μ.mass f (f x))⁻¹ - 1)) := by
      apply μ.mono_pos
      intro x _ hx
      have hp := hx.trans_le (μ.mass_point f x)
      have a := log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hm) (inv_pos.mpr hp))
      rw [log_mul (inv_ne_zero hm.ne') (inv_ne_zero hp.ne'), log_inv, log_inv] at a
      linarith only [a]
    _ = log m := by
      rw [μ.mean_add,μ.mean_sub,μ.const,μ.const,μ.scale,eq,inv_mul_cancel₀ hm.ne']
      ring

variable {n : ℕ} {C : Finset (A n)} {I : Finset (Fin n)} {x : Fin n}
  {s ε : ℝ}

/-- The two inequalities in §7 with actual restriction counts. The next
test letter is uniformly relabelled together with the training set. -/
theorem restriction_surprise (h : C.Nonempty) (hi : I.card < n) (hx : x ∉ I)
    (hs : 0 ≤ s) (he : 0 ≤ ε)
    (few : 1/2 ≤ (Law.uniform (layer_ready hi.le)).prob (fun P =>
      ((C.image (viewAt P)).card : ℝ) ≤ exp ((1-6*ε)*log (C.card:ℝ)))) :
    let μ := Law.uniform h
    let u := 1 - ideal μ s I x x
    let surprise := (Law.uniform (layer_ready hi.le)).mean (fun P => μ.info (viewAt P))
    I.card * (s*u) ≤ surprise ∧ surprise ≤ (1-3*ε)*log (C.card:ℝ) := by
  intro μ u surprise
  have a : thin μ I.card s (ideal μ s I x x) := by
    intro P hP y hy
    exact (ideal_eq hy hx hP).le
  constructor
  · have l := a.revealed hs hi (le_refl I.card)
    rw [rename_mean I (fun P => μ.info (viewAt P)),as_law (layer_ready hi.le)] at l
    exact l
  let ν := Law.uniform (layer_ready hi.le)
  let E := log (C.card : ℝ)
  let bad := fun P => ((C.image (viewAt P)).card : ℝ) ≤ exp ((1-6*ε)*E)
  have hE : 0 ≤ E := log_nonneg (Nat.one_le_cast.mpr (card_pos.mpr h))
  have bound : surprise ≤ ν.mean (fun P => E - (6*ε*E)*bit (bad P)) := by
    apply ν.mono
    intro P _
    refine (surprise_le_log_count h (viewAt P)).trans ?_
    have hp : 0 < ((C.image (viewAt P)).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (h.image _))
    by_cases b : bad P
    · rw [bit_yes b,mul_one]
      have c := Real.log_le_log hp b
      rw [log_exp] at c
      linarith only [c]
    rw [bit_no b,mul_zero,sub_zero]
    exact Real.log_le_log hp (Nat.cast_le.mpr card_image_le)
  rw [ν.mean_sub,ν.const,ν.scale] at bound
  have f : 1/2 ≤ ν.mean (fun P => bit (bad P)) := few
  change surprise ≤ (1-3*ε)*E
  linarith only [bound,mul_le_mul_of_nonneg_left f (show 0 ≤ 6*ε*E by positivity)]

/-- The loss of one observation in rounding down is absorbed once
log n < ε² log |C|. -/
theorem predictable_restrictions (h : C.Nonempty) (hi : I.card < n) (hx : x ∉ I)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hn : 1 ≤ n)
    (round : (1-ε)*log (C.card:ℝ)-log (n:ℝ) ≤ (I.card:ℝ)*log (n:ℝ))
    (large : log (n:ℝ) < ε^2 * log (C.card:ℝ))
    (few : 1/2 ≤ (Law.uniform (layer_ready hi.le)).prob (fun P =>
      ((C.image (viewAt P)).card : ℝ) ≤ exp ((1-6*ε)*log (C.card:ℝ)))) :
    ε < ideal (Law.uniform h) ((1-ε)*log (n:ℝ)) I x x := by
  have hL := log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)
  have hE := log_nonneg (Nat.one_le_cast.mpr (card_pos.mpr h) : (1:ℝ) ≤ C.card)
  have hs := mul_nonneg (sub_nonneg.mpr he') hL
  obtain ⟨low,up⟩ := restriction_surprise h hi hx hs he few
  by_contra! fail
  have est := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left fail 1) hs)
    (Nat.cast_nonneg I.card : 0 ≤ (I.card:ℝ))).trans (low.trans up)
  have hsq : (1-ε)^2 ≤ 1 := by nlinarith
  linarith only [est,large,hL,mul_le_mul_of_nonneg_left round (sq_nonneg (1-ε)),
    mul_le_mul_of_nonneg_right hsq hL,
    mul_nonneg (sub_nonneg.mpr he') (mul_nonneg (sq_nonneg ε) hE)]

/-- An ordered list of the prescribed size contains the entire posterior
threshold list.  Ties may be resolved in any fixed order. -/
theorem threshold_subset_top {X : Type*} [Fintype Y] (μ : Law B) (f : G → X)
    (g : G → Y) (a : X) (D : Finset Y) (size : D.card = ⌊exp s⌋₊)
    (rank : ∀ y ∈ D, ∀ z ∉ D, μ.posterior f g a z ≤ μ.posterior f g a y) :
    μ.shortlist f g s a ⊆ D := by
  intro z hz
  by_contra out
  have sub : D ⊆ μ.shortlist f g s a := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.trans (rank y hy z out)⟩
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun eq => out (eq.symm ▸ hz)⟩)
  exact (not_lt_of_ge ((Nat.le_floor (μ.shortlist_card f g s a)).trans size.ge)) lt

/-- The statement for the top floor(n^(1-ε)) predictions and the rounded
training size in the reading proof.  The list sees only the training
positions, the test letter and the images already revealed. -/
theorem top_predictable (h : C.Nonempty) (hi : I.card < n) (hx : x ∉ I)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hn : 1 < n)
    (train : I.card = ⌊(1-ε)*log (C.card:ℝ)/log (n:ℝ)⌋₊)
    (large : log (n:ℝ) < ε^2 * log (C.card:ℝ))
    (few : 1/2 ≤ (Law.uniform (layer_ready hi.le)).prob (fun P =>
      ((C.image (viewAt P)).card : ℝ) ≤ exp ((1-6*ε)*log (C.card:ℝ))))
    (D : (P : Finset (Fin n)) → Fin n → (↥P → Fin n) → Finset (Fin n))
    (size : ∀ P y a, (D P y a).card = ⌊(n:ℝ)^(1-ε)⌋₊)
    (rank : ∀ P y a, ∀ w ∈ D P y a, ∀ z ∉ D P y a,
      (Law.uniform h).posterior (viewAt P) (atLabel y) a z ≤
      (Law.uniform h).posterior (viewAt P) (atLabel y) a w) :
    ε < (randomPerm n).mean (fun v => (Law.uniform h).prob
      (fun g => g.val (v x) ∈ D (rename v I) (v x) (viewAt (rename v I) g))) := by
  have np : (1:ℝ) < n := by exact_mod_cast hn
  have step := (div_lt_iff₀ (log_pos np)).mp
    (Nat.lt_floor_add_one ((1-ε)*log (C.card:ℝ)/log (n:ℝ)))
  rw [← train] at step
  have round : (1-ε)*log (C.card:ℝ)-log (n:ℝ) ≤ (I.card:ℝ)*log (n:ℝ) := by
    linarith only [step]
  apply lt_of_lt_of_le (predictable_restrictions h hi hx he he' hn.le round large few)
  apply Law.mono
  intro v _
  apply Law.prob_mono
  intro g _ hit
  let P := rename v I
  let a := viewAt P g
  have len := size P (v x) a
  rw [Real.rpow_def_of_pos (zero_lt_one.trans np),mul_comm (log (n:ℝ))] at len
  exact threshold_subset_top (Law.uniform h) (viewAt P) (atLabel (v x)) a
    (D P (v x) a) len (rank P (v x) a) hit

end Babai.Alt.Reading
end

