import Six.TraceOrdinary
import Six.Orbit622
import Six.NestConvert

/-!
# Ordinary fixed-letter tests before the common vector is chosen

Paper.tex lines 1046–1055, 1695–1704 and 3211–3226. For a noninvolution,
a large fixed set of its square can be reduced by short conjugations.
Only an involution with a smaller fixed set needs the odd-path power.
-/

noncomputable section

namespace Six.TraceOrdinary

open Real Filter Vtlean.NonVN Babai.Alt Diameter250

variable {n : ℕ} {S : Finset (A n)} {x f b r : ℝ} {a : A n}

/-- The precise form of the word that can be used in the nesting argument. -/
def Witness (S : Finset (A n)) (x f : ℝ) : Prop :=
  ∃ w ∈ ball S ((n : ℝ) ^ x), (n : ℝ) ^ f ≤ ((fixed w).card : ℝ) ∧
    ((fixed (w ^ 2)).card : ℝ) < (n : ℝ) ^ (0.804 : ℝ)

theorem Witness.mono (hn : Room n) {x' f' : ℝ} (w : Witness S x f)
    (hx : x ≤ x') (hf : f' ≤ f) : Witness S x' f' := by
  obtain ⟨u, hu, hf', hs⟩ := w
  exact ⟨u, ball_mono (Real.rpow_le_rpow_of_exponent_le hn.one.le hx) hu,
    (Real.rpow_le_rpow_of_exponent_le hn.one.le hf).trans hf', hs⟩

/-- Apply the two-threshold reduction to ordinary words, retaining the
fixed-set upper bound for the square and the cost of the odd path. -/
theorem Opening.reduce (o : Opening S) (hn : Room n)
    (lev : Level S ((n : ℝ) ^ x) (start n)) (hx : x ≤ 2.1)
    (hf : 0.5054 ≤ f) (hb : 0 ≤ b) (hb' : b ≤ 0.5) (hbf : f < 0.79 → 1 - f ≤ b)
    (hr : r + 0.00001 ≤ f) (hr' : r ≤ 0.57)
    (ha : a ∈ ball S ((n : ℝ) ^ x)) (hne : a ≠ 1)
    (hfix : (n : ℝ) ^ f ≤ ((fixed a).card : ℝ)) :
    Witness S (x + b + 0.00001) r := by
  have hR := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) x
  obtain ⟨p, law⟩ := NestWords.law_of_level hn.toLarge lev (NestPass.level_ready hn.toLarge)
    (fun g hg => (NestWords.length_iff o.gen hR g).mpr hg)
  have hlog : 10^12 ≤ log (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    linarith only [hn.long]
  have room : NestExponents.Room (Fintype.card (Fin n)) 0.00001 := by
    rw [Fintype.card_fin]
    exact NestWords.room hn.toLarge (by norm_num)
  have hfix' : (Fintype.card (Fin n) : ℝ) ^ f ≤ NestSquare.fixed a.val := by
    rwa [Fintype.card_fin, NestWords.fixed_val]
  have step := law.step (NestWords.cost o.gen) hlog room (by norm_num) (le_refl (0.79 : ℝ))
  have bound : 16 * (n : ℝ) ^ b * (n : ℝ) ^ x ≤ (n : ℝ) ^ (5.20 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hn.pos]
    have large : (16 : ℝ) ≤ log n ^ 10 :=
      (by linarith only [hn.long] : (16 : ℝ) ≤ log n).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    exact (mul_le_mul_of_nonneg_right large (by positivity)).trans
      (hn.power (by linarith only [hx, hb']))
  have mv : ∀ g ∈ alternatingGroup (Fin n), NestWords.length S g ≤
      16 * (Fintype.card (Fin n) : ℝ) ^ b * (n : ℝ) ^ x →
      g ≠ 1 → NestSquare.fixed g ≤ 3/4 * Fintype.card (Fin n) := by
    intro g hg hc hne'
    rw [Fintype.card_fin] at hc ⊢
    let y : A n := ⟨g,hg⟩
    have hy := (NestWords.length_iff o.gen (by positivity) y).mp (hc.trans bound)
    have hy' := o.fixed_cap hn y hy (fun e => hne' (congrArg Subtype.val e))
    rw [← NestWords.fixed_val] at hy'
    exact hy'.le
  obtain ⟨w, hw, hlen, hfixw, hsq⟩ := NestExponents.at_threshold
    (σ := 0.804) (NestWords.cost o.gen) room hR (by linarith only [hf]) (by norm_num)
    hb hbf hr (by linarith only [hr']) (by norm_num) step mv a.property
    ((NestWords.length_iff o.gen hR a).mpr ha) (fun e => hne (Subtype.ext e)) hfix'
    (fun hsmall => law.odd hlog
      ((Real.rpow_le_rpow_of_exponent_le room.one hf).trans hfix')
      (hsmall.le.trans (Real.rpow_le_rpow_of_exponent_le room.one (by norm_num))))
  rw [Fintype.card_fin] at hlen hfixw hsq
  rw [← Real.rpow_add hn.pos, show b + 0.00001 + x = x + b + 0.00001 by ring] at hlen
  let y : A n := ⟨w,hw⟩
  refine ⟨y, (NestWords.length_iff o.gen (by positivity) y).mp hlen, ?_, ?_⟩
  · rw [← NestWords.fixed_val]
    exact hfixw
  · rw [← NestWords.fixed_val, Subgroup.coe_pow]
    exact hsq


/-- The square of a noninvolution serves as the input when it has many
fixed letters. It costs twice the length and needs no odd-path step. -/
theorem Opening.noninvolution (o : Opening S) (hn : Room n)
    (lev : Level S ((n : ℝ) ^ x) (start n)) (hx : x ≤ 2.07) (hf : f ≤ 0.57)
    (ha : a ∈ ball S ((n : ℝ) ^ x)) (hne : a^2 ≠ 1)
    (hfix : (n : ℝ) ^ f ≤ ((fixed a).card : ℝ)) :
    Witness S (x + 0.0001) f := by
  by_cases hs : ((fixed (a ^ 2)).card : ℝ) < (n : ℝ) ^ (0.804 : ℝ)
  · exact ⟨a, ball_mono (Real.rpow_le_rpow_of_exponent_le hn.one.le (by linarith)) ha,
      hfix, hs⟩
  have h2 : 2 ≤ (n : ℝ) ^ (0.00001 : ℝ) := by
    have hL : (2 : ℝ) ≤ log n ^ 10 :=
      (by linarith only [hn.long] : (2 : ℝ) ≤ log n).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    apply hL.trans
    simpa only [Real.rpow_zero, mul_one] using hn.power (x := 0) (y := 0.00001) (by norm_num)
  have h0 := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) x
  have hs' : a^2 ∈ ball S ((n : ℝ) ^ (x + 0.00001)) := by
    rw [sq]
    refine ball_mono ?_ (mem_ball_mul h0 h0 ha ha)
    rw [Real.rpow_add hn.pos, ← mul_two]
    exact mul_le_mul_of_nonneg_left h2 h0
  have hl := lev.radius (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (show x ≤ x + 0.00001 by linarith))
  have hlarge : (n : ℝ) ^ (0.79 : ℝ) ≤ ((fixed (a ^ 2)).card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (0.79 : ℝ) ≤ 0.804)).trans
      (not_lt.mp hs)
  have w := o.reduce hn hl (by linarith only [hx]) (by norm_num) (b := 0)
    le_rfl (by norm_num) (by norm_num) (r := f) (by linarith only [hf]) hf hs' hne hlarge
  exact w.mono hn (by linarith) le_rfl

/-- The first test only pays for an odd path if the original permutation
is an involution with fewer than n^0.79 fixed letters. -/
theorem Opening.first_split (o : Opening S) (hn : Room n)
    (fail : ¬ OrbitJump.SmallFixed S) :
    Witness S 1.8501 0.52 ∨
      (∃ g ∈ ball S ((n : ℝ) ^ (1.85 : ℝ)), g ≠ 1 ∧ g ^ 2 = 1 ∧
        (n : ℝ) ^ (0.52 : ℝ) < ((fixed g).card : ℝ) ∧
        ((fixed g).card : ℝ) < (n : ℝ) ^ (0.79 : ℝ)) ∧
      Witness S 2.33001 0.51999 := by
  unfold OrbitJump.SmallFixed at fail
  push Not at fail
  obtain ⟨g,hg,hne,hf⟩ := fail
  by_cases hs : g^2 = 1
  · by_cases hbig : (n : ℝ) ^ (0.79 : ℝ) ≤ ((fixed g).card : ℝ)
    · have w := o.reduce hn o.level (by norm_num) (by norm_num) (b := 0)
        le_rfl (by norm_num) (by norm_num) (r := 0.52) (by norm_num) (by norm_num)
        hg hne hbig
      exact Or.inl (w.mono hn (by norm_num) le_rfl)
    have w := o.reduce hn o.level (by norm_num) (by norm_num) (b := 0.48)
      (by norm_num) (by norm_num) (by norm_num) (r := 0.51999) (by norm_num)
      (by norm_num) hg hne hf.le
    rw [show (185/100 : ℝ) = 1.85 by norm_num] at hg
    rw [show (52/100 : ℝ) = 0.52 by norm_num] at hf
    exact Or.inr ⟨⟨g,hg,hne,hs,hf,not_le.mp hbig⟩, w.mono hn (by norm_num) le_rfl⟩
  exact Or.inl ((o.noninvolution hn o.level (by norm_num) (by norm_num) hg hs hf.le).mono
    hn (by norm_num) (by norm_num))

/-- In the second opening an involution is already dealt with by the
odd-path construction. No exponent is lost from the fixed-letter count. -/
theorem Opening.second (o : Opening S) (hn : Room n)
    (opening : Orbit622.OpeningLaw S) (no : ¬ Witness S 1.1251 0.5054) :
    ∀ g ∈ ball S ((n : ℝ) ^ (1125/1000 : ℝ)), g ^ 2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n : ℝ) ^ (5054/10000 : ℝ) := by
  intro g hg hne
  by_contra! hf
  have lev := Level.radius opening (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (11185/10000 : ℝ) ≤ 1125/1000))
  exact no ((o.noninvolution hn lev (by norm_num) (by norm_num) hg hne hf.le).mono
    hn (by norm_num) (by norm_num))

/-- Fixed letters for the original powers in the final opening. -/
theorem Opening.third (o : Opening S) (hn : Room n)
    (no : ¬ Witness S 2.54351 0.52649) :
    ∀ g ∈ ball S ((n : ℝ) ^ (2.07 : ℝ)), g ≠ 1 →
      ((fixed g).card : ℝ) < (n : ℝ) ^ (0.5265 : ℝ) := by
  intro g hg hne
  by_contra! hf
  have lev := o.level.radius (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (185/100 : ℝ) ≤ 2.07))
  have w := o.reduce hn lev (by norm_num) (by norm_num) (b := 0.4735)
    (by norm_num) (by norm_num) (by norm_num) (r := 0.52649) (by norm_num)
    (by norm_num) hg hne hf
  exact no (w.mono hn (by norm_num) le_rfl)

/-- The ordinary noninvolution branch already fits the earlier 4.15
nested-tree estimate: 1.8501 + 4.15 is below 6.21999. -/
theorem Opening.easy (o : Opening S) (hn : Room n) (size : NestPass.Size n)
    (last : NestPass.Last S ((n : ℝ) ^ (1.8501 : ℝ)))
    (needed : NestPass.Needed S ((n : ℝ) ^ (1.8501 : ℝ))) :
    ¬ Witness S 1.8501 0.52 := by
  rintro ⟨u,hu,hf,hs⟩
  have hr := Real.one_le_rpow hn.one.le (by norm_num : (0 : ℝ) ≤ 1.8501)
  have level := o.level.radius (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (185/100 : ℝ) ≤ 1.8501))
  have hf' := (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (0.519 : ℝ) ≤ 0.52)).trans hf
  have h := NestPass.nested size o.gen hr level (NestConvert.convert hn.toLarge o.gen)
    last (needed u hu hf' hs) hu hf' hs
  rw [← Real.rpow_add hn.pos] at h
  exact o.large.not_ge (h.trans (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

/-- For the first test it is enough to treat the slower branch only in
the presence of an actual involution at the original radius. -/
theorem Opening.first (o : Opening S) (hn : Room n) (size : NestPass.Size n)
    (last : NestPass.Last S ((n : ℝ) ^ (1.8501 : ℝ)))
    (needed : NestPass.Needed S ((n : ℝ) ^ (1.8501 : ℝ)))
    (odd : ∀ g ∈ ball S ((n : ℝ) ^ (1.85 : ℝ)), g ≠ 1 → g ^ 2 = 1 →
      (n : ℝ) ^ (0.52 : ℝ) < ((fixed g).card : ℝ) →
      ((fixed g).card : ℝ) < (n : ℝ) ^ (0.79 : ℝ) → ¬ Witness S 2.33001 0.51999) :
    OrbitJump.SmallFixed S := by
  by_contra fail
  obtain ⟨⟨g,hg,ne,sq,hf,hi⟩,w⟩ := (o.first_split hn fail).resolve_left
    (o.easy hn size last needed)
  exact odd g hg ne sq hf hi w

/-- A single cutoff on words with a controlled square also suffices. -/
theorem Opening.first_of_no_witness (o : Opening S) (hn : Room n)
    (no : ¬ Witness S 2.33001 0.51999) : OrbitJump.SmallFixed S := by
  by_contra fail
  rcases o.first_split hn fail with w | ⟨_,w⟩
  · exact no (w.mono hn (by norm_num) (by norm_num))
  · exact no w

end Six.TraceOrdinary

#print axioms Six.TraceOrdinary.Opening.first
#print axioms Six.TraceOrdinary.Opening.second
#print axioms Six.TraceOrdinary.Opening.third
