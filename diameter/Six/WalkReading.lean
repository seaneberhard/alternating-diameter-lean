import Six.WalkStabiliser
import Six.WalkSupply

/-! Finite witnesses for the two readings of paper.tex, lines 2187–2234,
and the six stabiliser counts of lines 2331–2335. Combined with the 36 draws
at lines 2824–2830 these supply the volume in (2783), retained at line 3246. -/

open Set Real Six.RouteCoset Six.WalkStabiliser Six.WalkSigned Six.WalkSupply
open Six.WalkIntegral

namespace Six.WalkReading
noncomputable section

variable {G V : Type*} [Group G] [DecidableEq G]

/-- Successful masks and triples at one pair of radii. The loss includes
both the lifting multiplicity and the fraction of retained triples. -/
def Retained (w : G) (S T R : Finset G) (loss : ℝ) : Prop :=
  ∃ (a P Q U : G) (M : ℕ) (δ : ℝ) (good : Finset (G × G × G)),
    a ∈ S ∧ maxSlice w S = (slice w S a).card ∧
    0 < M ∧ 0 < δ ∧ log (M : ℝ) - log δ ≤ loss ∧
    Lifts w U T M ∧ Reads a P Q U good ∧ good ⊆ triples w a S T ∧
    δ * ((triples w a S T).card : ℝ) ≤ (good.card : ℝ) ∧
    ∀ p ∈ good, record P Q U p ∈ R

theorem Retained.bound {w : G} {S T R : Finset G} {loss : ℝ}
    (h : Retained w S T R loss) (hT : T.Nonempty) (hR : R.Nonempty) :
    2 * C w S ≤ C w T + (log (R.card : ℝ) - log (T.card : ℝ)) + loss := by
  obtain ⟨a, P, Q, U, M, δ, good, ha, hmax, hM, hδ, hl, lift, read, sub, count, out⟩ := h
  have hc := cosetread ha hT hR hmax hM hδ lift read sub count out
  linarith only [hc, hl]

theorem maxSlice_mono (w : G) {S T : Finset G} (h : S ⊆ T) :
    maxSlice w S ≤ maxSlice w T := by
  refine Finset.sup_le fun a ha => ?_
  exact (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans
    (Finset.le_sup (f := fun a => (slice w T a).card) (h ha))

variable [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (m : WalkStabiliser.Metric G V) (w : G) (j : Fin 4) {s : ℝ}

def B (s x : ℝ) : Finset G := ball m (radius j s x)
def cosets (s x : ℝ) : ℝ := C w (B m j s x)

omit [DecidableEq G] in
theorem nonempty (hs : 0 < s) (x : ℝ) : (B m j s x).Nonempty :=
  ⟨1, ball_one m (radius_pos j hs x).le⟩

theorem cosets_mono (hs : 0 < s) : Monotone (cosets m w j s) := by
  intro x y h
  have hS := maxSlice_pos w (nonempty m j hs x)
  apply log_le_log (by exact_mod_cast hS)
  apply Nat.cast_le.mpr
  apply maxSlice_mono
  apply ball_mono
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h)
    (div_nonneg hs.le (by have := BlockNext.D_pos j; positivity))

theorem cosets_nonneg (hs : 0 < s) (x : ℝ) : 0 ≤ cosets m w j s x :=
  log_nonneg (by exact_mod_cast maxSlice_pos w (nonempty m j hs x))

omit [DecidableEq G] in
theorem shift (s x : ℝ) (i : ℕ) : B m j s (x + log (A i)) = ball m (A i * radius j s x) := by
  unfold B radius
  rw [exp_add, exp_log (zero_lt_one.trans_le (A_ge i))]
  congr 1
  ring


variable {n N : ℕ} [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)] {F : Finset (Fin n)}

/-- Turn selected images and successful readings into a lower bound for
the number of elements in the uniform ball, for any of the last four blocks. -/
theorem supply (hs : 0 < s) (hL : 0 < log (n : ℝ)) (hN : 0 < N)
    {g : G} {d M : ℕ} (hM : 0 < M)
    (hfix : ∀ t (z : Fin t ↪ Fin n), (∀ i, z i ∈ F) → g ^ d • z = z)
    (hsmall : ∀ x ∈ Icc (-100 : ℝ) 0, ∀ l : ℕ, 1 ≤ l → l ≤ 10000 →
      len m (g ^ (l*d)) ≤ 0.001 * radius j s x)
    (hlift : ∀ x ∈ Icc (-100 : ℝ) 0, ∀ i < 6, ∀ l : ℕ, 1 ≤ l → l ≤ 10000 →
      Lifts w (g ^ (l*d)) (B m j s (x + log (A i))) M)
    {ζ θ : ℝ} (hθ : 0 ≤ θ)
    (herr : 100 * (log 1000 + 6 * log (10000 * M) + 6 * (ζ + 131072 * log (n:ℝ))) +
      12 * θ ≤ 0.004 * (N * log (n:ℝ)))
    (hread : ∀ k < 6, ∀ x ∈ Icc (-100 : ℝ) 0, Retained w (B m j s (x + log (A k)))
      (B m j s (x + log (b k))) (B m j s (x + log (long k))) ζ)
    (hshort : ∀ k < 6, ∀ x ∈ Icc (log (A k)) (log (b k)),
      Retained w (B m j s x) (B m j s x) (B m j s (x + log 2.46)) θ)
    (htargets : ∀ x ∈ Set.Icc (-100 : ℝ) 0,
      ∃ (t : ℕ) (y : Fin t ↪ Fin n) (T : Finset (Fin t ↪ Fin n)),
      T ⊆ WalkStabiliser.orbit m y (WalkSupply.radius j s x) ∧ T.Nonempty ∧
      (∀ z ∈ T, ∀ i, z i ∈ F) ∧
      0.447 * (N * log (n:ℝ)) * exp (BlockNext.a j * (x - log (WalkVolume.factor j))) -
        131072 * log (n:ℝ) ≤ log (T.card : ℝ)) :
    exp ((BlockNext.nu j + 0.0001) * (N * log (n:ℝ))) ≤
      ((ball m (s / (BlockNext.D j * √(BlockNext.d j : ℝ)))).card : ℝ) := by
  have h1 : len m 1 = 0 := by
    unfold len TraceShort.ell
    rw [map_one, m.unit]
    change max ‖m.z - m.z‖ _ = 0
    simp
  let D := fun x => 0.447 * (N * log (n:ℝ)) *
    exp (BlockNext.a j * (x - log (WalkVolume.factor j))) - 131072 * log (n:ℝ)
  have hT := mul_pos (by positivity : 0 < (N : ℝ)) hL
  have hstab (x : ℝ) (hx : x ∈ Icc (-100 : ℝ) 0) :
      6 * D x ≤ E (len m) j s (x + log (A 6)) - E (len m) j s x +
        ∑ i ∈ Finset.range 6, cosets m w j s (x + log (A i)) +
        (log 1000 + 6 * log (10000 * M)) := by
    obtain ⟨t,y,T,hsub,hne,hz,hu⟩ := htargets x hx
    have hli := hlift x hx
    simp only [shift] at hli
    have h := stabiliser m y g w (radius_pos j hs x) hsub hne d
      (fun z hy => hfix t z (hz z hy)) (hsmall x hx) hM hli
    change 6 * D x ≤ log ((B m j s (x + log (A 6))).card : ℝ) -
      log ((ball m (radius j s x)).card : ℝ) +
      ∑ i ∈ Finset.range 6, C w (B m j s (x + log (A i))) + (log 1000 + 6 * log (10000 * M))
    simp only [shift]
    exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 6)).trans h
  have hv := WalkVolume.volume j (volume_mono h1 hs j)
    (fun x => log_nonneg (volume_one h1 hs j x)) (cosets_mono m w j hs)
    (cosets_nonneg m w j hs) hT hθ herr (D := D) (δ := 131072 * log (n:ℝ))
    (ε := log 1000 + 6 * log (10000 * M)) (ζ := ζ)
    (fun _ _ => le_rfl) hstab
    (fun k hk x hx => (hread k hk x hx).bound (nonempty m j hs _) (nonempty m j hs _))
    (by
      intro k hk x hx
      have h := (hshort k hk x hx).bound (nonempty m j hs _) (nonempty m j hs _)
      change C w (B m j s x) ≤ log ((B m j s (x + log 2.46)).card : ℝ) -
        log ((B m j s x).card : ℝ) + θ
      linarith only [h])
  have hp := zero_lt_one.trans_le (volume_one h1 hs j (log 112))
  rw [← radius_end]
  exact (le_log_iff_exp_le hp).mp hv

end
end Six.WalkReading
