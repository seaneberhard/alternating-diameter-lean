import Formation.Step31
import GroupDiameter.Levels
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Group

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/RouteCoset.lean -/
/-!
The finite counting argument of paper.tex, lines 2187–2234.
The mask and the power can be frozen before applying the counting lemma.
The lifting input concerns distinct conjugates of w, not conjugators.
-/

namespace Six.RouteCoset

open Finset

variable {G : Type*} [Group G] [DecidableEq G]

def conjugate (w x : G) : G := x⁻¹ * w * x

def fibre (w : G) (S : Finset G) (v : G) : Finset G :=
  S.filter fun x => conjugate w x = v

def slice (w : G) (S : Finset G) (a : G) : Finset G :=
  fibre w S (conjugate w a)

/-- The slice is exactly the intersection of S with the right coset C(w)a. -/
theorem mem_slice {w a x : G} {S : Finset G} :
    x ∈ slice w S a ↔ x ∈ S ∧ Commute (x * a⁻¹) w := by
  rw [slice, fibre, mem_filter]
  refine and_congr_right fun _ => ?_
  change x⁻¹ * w * x = a⁻¹ * w * a ↔ x * a⁻¹ * w = w * (x * a⁻¹)
  constructor
  · intro h
    calc
      _ = x * (a⁻¹ * w * a) * a⁻¹ := by group
      _ = x * (x⁻¹ * w * x) * a⁻¹ := by rw [h]
      _ = _ := by group
  · intro h
    calc
      _ = x⁻¹ * (w * (x * a⁻¹)) * a := by group
      _ = x⁻¹ * (x * a⁻¹ * w) * a := by rw [h]
      _ = _ := by group

def maxSlice (w : G) (S : Finset G) : ℕ :=
  S.sup fun a => (slice w S a).card

noncomputable def C (w : G) (S : Finset G) : ℝ := Real.log (maxSlice w S : ℝ)

theorem maxSlice_attained (w : G) {S : Finset G} (hS : S.Nonempty) :
    ∃ a ∈ S, maxSlice w S = (slice w S a).card :=
  S.exists_mem_eq_sup hS (fun a => (slice w S a).card)

theorem maxSlice_pos (w : G) {S : Finset G} (hS : S.Nonempty) :
    0 < maxSlice w S := by
  obtain ⟨a, ha, e⟩ := maxSlice_attained w hS
  rw [e]
  exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩

theorem fibre_le_maxSlice (w v : G) (S : Finset G) :
    (fibre w S v).card ≤ maxSlice w S := by
  by_cases h : (fibre w S v).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨hxS, rfl⟩ := mem_filter.mp hx
    exact Finset.le_sup (f := fun a => (slice w S a).card) hxS
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

/-- A uniform bound on the number of possible conjugates of w after fixing
the conjugate of the chosen power U. See paper.tex, lines 176–184. -/
def Lifts (w U : G) (T : Finset G) (M : ℕ) : Prop :=
  ∀ v : G, ((fibre U T v).image (conjugate w)).card ≤ M

theorem Lifts.invert {w U : G} {T : Finset G} {M : ℕ} (h : Lifts w U T M) :
    Lifts w U⁻¹ T M := by
  intro v
  refine le_trans (card_le_card (image_mono (conjugate w) ?_)) (h v⁻¹)
  intro x hx
  obtain ⟨hxT, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxT, by rw [← he]; simp [conjugate, mul_assoc]⟩

theorem Lifts.bound {w U : G} {T : Finset G} {M : ℕ} (h : Lifts w U T M) (v : G) :
    (fibre U T v).card ≤ maxSlice w T * M := by
  refine le_trans (card_le_mul_card_image (f := conjugate w) _ (maxSlice w T) ?_)
    (Nat.mul_le_mul_left _ (h v))
  intro y _
  refine le_trans (card_le_card ?_) (fibre_le_maxSlice w y T)
  intro x hx
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp h1).1, h2⟩

/-- A triple consists of two conjugators in the same slice and an outer conjugator. -/
def triples (w a : G) (S T : Finset G) : Finset (G × G × G) :=
  slice w S a ×ˢ (slice w S a ×ˢ T)

/-- Both differences used in the readings commute with w. -/
theorem commuters {w a : G} {S T : Finset G} {p : G × G × G}
    (hp : p ∈ triples w a S T) :
    Commute (p.1 * a⁻¹)⁻¹ w ∧ Commute (p.2.1 * a⁻¹) w := by
  obtain ⟨hg, h⟩ := mem_product.mp hp
  exact ⟨Commute.inv_left_iff.mpr (mem_slice.mp hg).2,
    (mem_slice.mp (mem_product.mp h).1).2⟩

def masked (a V W U : G) (p : G × G × G) : G :=
  (p.1 * a⁻¹)⁻¹ * V * (p.2.1 * a⁻¹) * (a * W) * conjugate U p.2.2 * (a * W)⁻¹

def record (V W U : G) (p : G × G × G) : G :=
  p.1⁻¹ * V * p.2.1 * W * conjugate U p.2.2 * W⁻¹

omit [DecidableEq G] in
/-- Reusing the same representative removes it from the cost of the product. -/
theorem cancel_rep (a V W U : G) (p : G × G × G) :
    a⁻¹ * masked a V W U p * a = record V W U p := by
  unfold masked record
  group

/-- First recover c from Z, then recover the first difference from Z and c. -/
def Reads (a V W U : G) (good : Finset (G × G × G)) : Prop :=
  ∃ (readC : G → G) (readA : G → G → G), ∀ p ∈ good,
    readC (masked a V W U p) = p.2.1 * a⁻¹ ∧
    readA (masked a V W U p) (p.2.1 * a⁻¹) = (p.1 * a⁻¹)⁻¹

omit [DecidableEq G] in
theorem Reads.recover {a V W U : G} {good : Finset (G × G × G)}
    (h : Reads a V W U good) {p q : G × G × G} (hp : p ∈ good) (hq : q ∈ good)
    (e : record V W U p = record V W U q) :
    p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ conjugate U p.2.2 = conjugate U q.2.2 := by
  obtain ⟨c, d, hd⟩ := h
  have ez : masked a V W U p = masked a V W U q := by
    rw [← cancel_rep a, ← cancel_rep a V W U q] at e
    exact mul_left_cancel (mul_right_cancel e)
  have eh : p.2.1 = q.2.1 := by
    apply mul_right_cancel (b := a⁻¹)
    rw [← (hd p hp).1, ez, (hd q hq).1]
  have eg : p.1 = q.1 := by
    have he := (hd p hp).2
    rw [ez, eh, (hd q hq).2] at he
    exact mul_right_cancel (inv_injective he.symm)
  refine ⟨eg, eh, ?_⟩
  unfold record at e
  rw [eg, eh] at e
  exact mul_left_cancel (mul_right_cancel e)

/-- Each output has at most M times the maximum slice size many preimages.
The proof first recovers g, h and v, then bounds the possible x. -/
theorem count_good {w a V W U : G} {good : Finset (G × G × G)} {T R : Finset G}
    {M : ℕ} (hLift : Lifts w U T M) (hRead : Reads a V W U good)
    (hT : ∀ p ∈ good, p.2.2 ∈ T) (hR : ∀ p ∈ good, record V W U p ∈ R) :
    good.card ≤ maxSlice w T * M * R.card := by
  refine card_le_mul_card_image_of_maps_to (f := record V W U) hR _ ?_
  intro z _
  let F := good.filter fun p => record V W U p = z
  change F.card ≤ _
  by_cases hf : F.Nonempty
  · obtain ⟨q, hq⟩ := hf
    have collision (p) (hp : p ∈ F) := hRead.recover (mem_filter.mp hp).1
      (mem_filter.mp hq).1 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    refine le_trans (card_le_card_of_injOn (fun p : G × G × G => p.2.2) ?_ ?_)
      (hLift.bound (conjugate U q.2.2))
    · intro p hp
      exact mem_filter.mpr ⟨hT p (mem_filter.mp hp).1, (collision p hp).2.2⟩
    · intro p hp r hr he
      exact Prod.ext ((collision p hp).1.trans (collision r hr).1.symm)
        (Prod.ext ((collision p hp).2.1.trans (collision r hr).2.1.symm) he)
  rw [not_nonempty_iff_eq_empty.mp hf, card_empty]
  exact Nat.zero_le _

/-- Finite form of (cosetread), paper.tex, lines 2193–2231.
R is the output ball. The explicit loss is the logarithm of the lifting
factor divided by the fraction of retained triples. -/
theorem cosetread {w a V W U : G} {S T R : Finset G} {M : ℕ} {δ : ℝ}
    {good : Finset (G × G × G)} (ha : a ∈ S) (hT : T.Nonempty) (hR : R.Nonempty)
    (hmax : maxSlice w S = (slice w S a).card)
    (hM : 0 < M) (hδ : 0 < δ) (hLift : Lifts w U T M) (hRead : Reads a V W U good)
    (hsub : good ⊆ triples w a S T)
    (hgood : δ * ((triples w a S T).card : ℝ) ≤ (good.card : ℝ))
    (hcost : ∀ p ∈ good, record V W U p ∈ R) :
    2 * C w S ≤ C w T + Real.log (R.card : ℝ) - Real.log (T.card : ℝ) +
      Real.log (M : ℝ) - Real.log δ := by
  have hb := count_good hLift hRead
    (fun p hp => (mem_product.mp (mem_product.mp (hsub hp)).2).2) hcost
  have hS' : 0 < (maxSlice w S : ℝ) := by exact_mod_cast maxSlice_pos w ⟨a, ha⟩
  have hT' : 0 < (maxSlice w T : ℝ) := by exact_mod_cast maxSlice_pos w hT
  have hT0 : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hT
  have hR0 : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast hM
  simp only [triples, card_product, ← hmax, Nat.cast_mul] at hgood
  have hineq : δ * ((maxSlice w S : ℝ) * (maxSlice w S * (T.card : ℝ))) ≤
      (maxSlice w T : ℝ) * M * R.card :=
    hgood.trans (by exact_mod_cast hb)
  have hlog := Real.log_le_log (by positivity) hineq
  rw [Real.log_mul hδ.ne' (by positivity), Real.log_mul hS'.ne' (by positivity),
      Real.log_mul hS'.ne' hT0.ne', Real.log_mul (by positivity) hR0.ne',
      Real.log_mul hT'.ne' hM0.ne'] at hlog
  unfold C
  linarith only [hlog]

/-- At equal radii the remaining copy of C cancels. -/
theorem shortread {w a V W U : G} {S R : Finset G} {M : ℕ} {δ : ℝ}
    {good : Finset (G × G × G)} (ha : a ∈ S) (hR : R.Nonempty)
    (hmax : maxSlice w S = (slice w S a).card)
    (hM : 0 < M) (hδ : 0 < δ) (hLift : Lifts w U S M) (hRead : Reads a V W U good)
    (hsub : good ⊆ triples w a S S)
    (hgood : δ * ((triples w a S S).card : ℝ) ≤ (good.card : ℝ))
    (hcost : ∀ p ∈ good, record V W U p ∈ R) :
    C w S ≤ Real.log (R.card : ℝ) - Real.log (S.card : ℝ) +
      Real.log (M : ℝ) - Real.log δ := by
  linarith only [cosetread ha ⟨a, ha⟩ hR hmax hM hδ hLift hRead hsub hgood hcost]

/-- Weighted averaging over the masks and the exponent. The set B i consists
of triples with successful readings and a nonzero exponent. The mean cost
bound is over all triples, including zero exponents and failed readings. -/
theorem freeze {ι α : Type*} (I : Finset ι) (μ : ι → ℝ) (D : Finset α) (B : ι → Finset α)
    (cost : ι → α → ℝ) {r A b δ : ℝ}
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (hmass : ∑ i ∈ I, μ i = 1)
    (hsub : ∀ i ∈ I, B i ⊆ D) (hcost : ∀ i ∈ I, ∀ p ∈ D, 0 ≤ cost i p)
    (hreader : (1 - b) * (D.card : ℝ) ≤ ∑ i ∈ I, μ i * ((B i).card : ℝ))
    (hmean : (∑ i ∈ I, μ i * ∑ p ∈ D, cost i p) ≤ A * (D.card : ℝ))
    (hr : 0 < r) (hgap : A + r * (b + δ) ≤ r) :
    ∃ i ∈ I, δ * (D.card : ℝ) ≤ (((B i).filter fun p => cost i p ≤ r).card : ℝ) := by
  let good (i : ι) := (B i).filter fun p => cost i p ≤ r
  have hI : I.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hmass
  obtain ⟨j, hj, hjmax⟩ := I.exists_mem_eq_sup hI (fun i => (good i).card)
  have step (i : ι) (hi : i ∈ I) :
      r * ((B i).card : ℝ) ≤ r * ((good j).card : ℝ) + ∑ p ∈ D, cost i p := by
    have hcard : (good i).card ≤ (good j).card := by
      rw [← hjmax]
      exact Finset.le_sup (f := fun k => (good k).card) hi
    calc
      _ = ∑ _p ∈ B i, r := by simp [mul_comm]
      _ ≤ ∑ p ∈ B i, ((if cost i p ≤ r then r else 0) + cost i p) := by
        refine sum_le_sum fun p hp => ?_
        split
        · exact le_add_of_nonneg_right (hcost i hi p (hsub i hi hp))
        · rename_i h
          exact (le_of_not_ge h).trans_eq (zero_add _).symm
      _ = r * ((good i).card : ℝ) + ∑ p ∈ B i, cost i p := by
        rw [sum_add_distrib, ← sum_filter]
        simp [good, mul_comm]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hr.le)
        (sum_le_sum_of_subset_of_nonneg (hsub i hi) fun p hp _ => hcost i hi p hp)
  have htotal : r * ((1 - b) * (D.card : ℝ)) ≤
      r * ((good j).card : ℝ) + A * (D.card : ℝ) := by
    calc
      _ ≤ r * ∑ i ∈ I, μ i * ((B i).card : ℝ) :=
        mul_le_mul_of_nonneg_left hreader hr.le
      _ = ∑ i ∈ I, μ i * (r * ((B i).card : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ ≤ ∑ i ∈ I, μ i * (r * ((good j).card : ℝ) + ∑ p ∈ D, cost i p) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (step i hi) (hμ i hi)
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hmass, one_mul]
        exact add_le_add le_rfl hmean
  refine ⟨j, hj, ?_⟩
  change δ * (D.card : ℝ) ≤ ((good j).card : ℝ)
  apply le_of_mul_le_mul_left _ hr
  linarith only [htotal, mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg D.card : 0 ≤ (D.card : ℝ))]

/-- The squared radius in (cosetread), paper.tex, lines 2193–2196. -/
def radiusSq (s t τ : ℝ) : ℝ := 2*s^2 + 2*t^2 + 2*s*t + τ*t^2

/-- Numeric slack for both choices of τ. Allow 1/10001 for equal exponents,
1/100000 for failed readings, and t²/20000 of excess mean squared cost.
A fraction at least 1/20000 remains. -/
theorem radius_slack {s t τ : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hrange : (s ≤ t ∧ τ = 0.01) ∨ (s ≤ 0.03*t ∧ τ = 0.0004)) :
    0 < radiusSq s t τ ∧
    radiusSq s t (1/20000) + radiusSq s t τ * ((1/10001 + 1/100000) + 1/20000)
      ≤ radiusSq s t τ := by
  unfold radiusSq
  rcases hrange with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left h hs,
      mul_le_mul_of_nonneg_right h ht.le]⟩
  · exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left h hs,
      mul_le_mul_of_nonneg_right h ht.le]⟩

theorem short_radius {s : ℝ} : radiusSq s s 0.01 ≤ (2.46 * s)^2 := by
  unfold radiusSq
  nlinarith [sq_nonneg s]

/-- The two regimes of (cosetread) from reading, lifting and a mean cost
estimate, with explicit constants and no fixed choice of successful masks.
Here i encodes both masks and the two exponent draws. The readable sets B i
should be empty when the two exponents coincide. -/
theorem averaged_cosetread {ι : Type*} {w a : G} {S T R : Finset G}
    {s t τ : ℝ} {M : ℕ} (ha : a ∈ S) (hT : T.Nonempty) (hR : R.Nonempty)
    (hmax : maxSlice w S = (slice w S a).card) (hM : 0 < M)
    (hs : 0 ≤ s) (ht : 0 < t)
    (hrange : (s ≤ t ∧ τ = 0.01) ∨ (s ≤ 0.03*t ∧ τ = 0.0004))
    (I : Finset ι) (μ : ι → ℝ) (V W U : ι → G) (B : ι → Finset (G × G × G))
    (cost : G → ℝ) (hμ : ∀ i ∈ I, 0 ≤ μ i) (hmass : ∑ i ∈ I, μ i = 1)
    (hsub : ∀ i ∈ I, B i ⊆ triples w a S T)
    (hLift : ∀ i ∈ I, (B i).Nonempty → Lifts w (U i) T M)
    (hRead : ∀ i ∈ I, Reads a (V i) (W i) (U i) (B i))
    (hreader : (1 - (1/10001 + 1/100000)) * ((triples w a S T).card : ℝ)
      ≤ ∑ i ∈ I, μ i * ((B i).card : ℝ))
    (hcost : ∀ y, 0 ≤ cost y)
    (hmean : (∑ i ∈ I, μ i * ∑ p ∈ triples w a S T, cost (record (V i) (W i) (U i) p))
      ≤ radiusSq s t (1/20000) * ((triples w a S T).card : ℝ))
    (hball : ∀ i ∈ I, ∀ p ∈ B i, cost (record (V i) (W i) (U i) p) ≤ radiusSq s t τ →
      record (V i) (W i) (U i) p ∈ R) :
    2 * C w S ≤ C w T + Real.log (R.card : ℝ) - Real.log (T.card : ℝ) +
      Real.log (M : ℝ) - Real.log (1/20000) := by
  obtain ⟨hr, hgap⟩ := radius_slack hs ht hrange
  obtain ⟨i, hi, hgood⟩ := freeze I μ (triples w a S T) B
    (fun i p => cost (record (V i) (W i) (U i) p)) hμ hmass hsub
    (fun _ _ _ _ => hcost _) hreader hmean hr hgap
  have hpos : 0 < ((triples w a S T).card : ℝ) := by
    have hslice := card_pos.mpr (show (slice w S a).Nonempty from
      ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩)
    have hTpos := card_pos.mpr hT
    rw [triples, card_product, card_product]
    positivity
  have hne : (B i).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, filter_empty, card_empty, Nat.cast_zero] at hgood
    exact (not_lt_of_ge hgood) (by positivity)
  refine cosetread (V := V i) (W := W i) ha hT hR hmax hM (by norm_num)
    (hLift i hi hne) ?_ ?_ hgood ?_
  · obtain ⟨c, d, hcd⟩ := hRead i hi
    exact ⟨c, d, fun p hp => hcd p (mem_filter.mp hp).1⟩
  · exact fun _ hp => hsub i hi (mem_filter.mp hp).1
  · exact fun p hp => hball i hi p (mem_filter.mp hp).1 (mem_filter.mp hp).2

section Energy

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A P T : E →ₗ[ℝ] E} {z m : E} {s t ε : ℝ}

/-- A positive contraction expressed entirely by its quadratic form. -/
structure PositiveContraction (A : E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ
  nonneg : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ
  bounded : ∀ x, ⟪A x, x⟫_ℝ ≤ ‖x‖^2

/-- Apply positivity to z − Az and boundedness to Az. No diagonalisation
or square root of an operator is needed. -/
theorem PositiveContraction.move (h : PositiveContraction A)
    (hs : 0 ≤ s) (he : ‖z‖^2 - ⟪A z, z⟫_ℝ ≤ s^2) : ‖z - A z‖ ≤ s := by
  have h0 := h.nonneg (z - A z)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h.symm (A z) z,
    real_inner_self_eq_norm_sq] at h0
  have h1 : ‖z - A z‖^2 ≤ s^2 := by
    rw [norm_sub_sq_real, real_inner_comm (A z) z]
    linarith only [h0, he, h.bounded (A z)]
  nlinarith only [h1, hs, norm_nonneg (z - A z)]

/-- Energy of the product of two positive contractions. This is the
cross term in the radius calculation, paper.tex, lines 2225–2228. -/
theorem product_energy (hP : PositiveContraction P) (hT : PositiveContraction T)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : ‖z‖^2 - ⟪P z, z⟫_ℝ ≤ s^2) (ht' : ‖z‖^2 - ⟪T z, z⟫_ℝ ≤ t^2) :
    2 * (‖z‖^2 - ⟪z, P (T z)⟫_ℝ) ≤ 2*s^2 + 2*t^2 + 2*s*t := by
  have h := neg_le_of_abs_le ((abs_real_inner_le_norm (z - P z) (z - T z)).trans
    (mul_le_mul (hP.move hs hp) (hT.move ht ht') (norm_nonneg _) hs))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm (T z) z, hP.symm z (T z)] at h
  rw [real_inner_comm (P (T z)) z]
  linarith only [h, hp, ht']

/-- Energy after sandwiching A between the mean and its adjoint.
m is the mean of Gz, so its norm is at most the norm of z and the
mean square displacement equals 2(‖z‖² − ⟪m,z⟫). See lines 2215–2219. -/
theorem mean_energy (h : PositiveContraction A) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (he : ‖z‖^2 - ⟪A z, z⟫_ℝ ≤ ε^2) (hm : ‖m‖^2 ≤ ‖z‖^2)
    (hd : 2 * (‖z‖^2 - ⟪m,z⟫_ℝ) ≤ s^2) :
    ‖z‖^2 - ⟪A m, m⟫_ℝ ≤ (s + ε)^2 := by
  have hmsq : ‖m - z‖^2 ≤ s^2 := by
    rw [norm_sub_sq_real]
    linarith only [hd, hm]
  have hms : ‖m - z‖ ≤ s := by nlinarith only [hmsq, hs, norm_nonneg (m - z)]
  have hc := (real_inner_le_norm (z - A z) (m - z)).trans
    (mul_le_mul (h.move hε he) hms (norm_nonneg _) hε)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm m z] at hc
  have h0 := h.nonneg (m - z)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h.symm m z] at h0
  linarith only [hc, h0, hd, he]

/-- Positivity compares the energy of a conjugated average with that
of the average vector. -/
theorem PositiveContraction.jensen {ι : Type*} (h : PositiveContraction A)
    (I : Finset ι) (μ : ι → ℝ) (X : ι → E)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (hmass : ∑ i ∈ I, μ i = 1)
    (hm : m = ∑ i ∈ I, μ i • X i) :
    ⟪A m,m⟫_ℝ ≤ ∑ i ∈ I, μ i * ⟪A (X i), X i⟫_ℝ := by
  have hcross : ∑ i ∈ I, μ i * ⟪A m, X i⟫_ℝ = ⟪A m,m⟫_ℝ := by
    simp_rw [← real_inner_smul_right]
    rw [← inner_sum, ← hm]
  calc
    _ = ∑ i ∈ I, (2 * (μ i * ⟪A m, X i⟫_ℝ) - μ i * ⟪A m,m⟫_ℝ) := by
      rw [sum_sub_distrib, ← mul_sum, hcross, ← sum_mul, hmass]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have h0 := h.nonneg (X i - m)
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h.symm (X i) m] at h0
      linarith only [mul_nonneg (hμ i hi) h0]

/-- Both versions of the energy estimate in lines 2215–2223 follow from
one mean square displacement estimate. For P the two draws are independent,
for T the same draw is used on both sides. -/
theorem sandwich_energy {ι : Type*} (h : PositiveContraction A)
    (I : Finset ι) (μ : ι → ℝ) (X : ι → E)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (hmass : ∑ i ∈ I, μ i = 1)
    (hm : m = ∑ i ∈ I, μ i • X i) (hX : ∀ i ∈ I, ‖X i‖ = ‖z‖)
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (he : ‖z‖^2 - ⟪A z, z⟫_ℝ ≤ ε^2)
    (hd : (∑ i ∈ I, μ i * ‖X i - z‖^2) ≤ s^2) :
    ‖z‖^2 - ⟪A m,m⟫_ℝ ≤ (s + ε)^2 ∧
    ‖z‖^2 - (∑ i ∈ I, μ i * ⟪A (X i), X i⟫_ℝ) ≤ (s + ε)^2 := by
  have hid : PositiveContraction (LinearMap.id : E →ₗ[ℝ] E) :=
    ⟨fun x y => real_inner_comm y x, fun x => by simp,
      fun x => by simp⟩
  have hn : ‖m‖^2 ≤ ‖z‖^2 := by
    have b := hid.jensen I μ X hμ hmass hm
    simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq] at b
    refine b.trans_eq ?_
    calc
      _ = ∑ i ∈ I, μ i * ‖z‖^2 := sum_congr rfl fun i hi => by rw [hX i hi]
      _ = _ := by rw [← sum_mul, hmass, one_mul]
  have hmean : 2 * (‖z‖^2 - ⟪m,z⟫_ℝ) ≤ s^2 := by
    refine le_trans (le_of_eq ?_) hd
    calc
      _ = ∑ i ∈ I, (2 * (μ i * ‖z‖^2 - μ i * ⟪X i,z⟫_ℝ)) := by
        rw [← mul_sum, sum_sub_distrib, ← sum_mul, hmass, one_mul, hm, sum_inner]
        simp only [real_inner_smul_left]
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [norm_sub_sq_real, hX i hi]
        ring
  have hb := mean_energy h hs hε he hn hmean
  exact ⟨hb, le_trans (sub_le_sub_left (h.jensen I μ X hμ hmass hm) _) hb⟩

/-- A cost error at most t/10⁶ on each of the two factors is absorbed in
the allowance used for the mean in averaged_cosetread. -/
theorem energy_slack (hP : PositiveContraction P) (hT : PositiveContraction T)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ‖z‖^2 - ⟪P z, z⟫_ℝ ≤ (s + t/1000000)^2)
    (ht : ‖z‖^2 - ⟪T z, z⟫_ℝ ≤ (t + t/1000000)^2) :
    2 * (‖z‖^2 - ⟪z, P (T z)⟫_ℝ) ≤ radiusSq s t (1/20000) := by
  have ht0 := hs.trans hst
  refine (product_energy hP hT (by positivity) (by positivity) hp ht).trans ?_
  unfold radiusSq
  nlinarith [mul_le_mul_of_nonneg_right hst ht0]

/-- The Gram identity supplies positivity for a difference of two independent
masks, or for a power indexed by the difference of two independent draws. -/
theorem gram_positive (F : E → E) (hc : ∀ x, ‖F x‖^2 ≤ ‖x‖^2)
    (hg : ∀ x y, ⟪A x,y⟫_ℝ = ⟪F x,F y⟫_ℝ) : PositiveContraction A := by
  constructor
  · intro x y
    rw [hg, hg, real_inner_comm (F x) (F y)]
  · intro x
    rw [hg, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · intro x
    rw [hg, real_inner_self_eq_norm_sq]
    exact hc x

/-- Average the quadratic forms of contractions. A singleton index set
gives the sandwich by the mean operator used for P. -/
theorem sandwich_positive {ι : Type*} (h : PositiveContraction A)
    (I : Finset ι) (μ : ι → ℝ) (F : ι → E → E)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (hmass : ∑ i ∈ I, μ i = 1)
    (hc : ∀ i ∈ I, ∀ x, ‖F i x‖^2 ≤ ‖x‖^2)
    (hT : ∀ x y, ⟪T x,y⟫_ℝ = ∑ i ∈ I, μ i * ⟪A (F i x), F i y⟫_ℝ) :
    PositiveContraction T := by
  constructor
  · intro x y
    rw [hT, hT]
    exact sum_congr rfl fun i _ => by rw [h.symm (F i x) (F i y)]
  · intro x
    rw [hT]
    exact sum_nonneg fun i hi => mul_nonneg (hμ i hi) (h.nonneg _)
  · intro x
    rw [hT]
    calc
      _ ≤ ∑ i ∈ I, μ i * ‖x‖^2 := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left ((h.bounded _).trans (hc i hi x)) (hμ i hi)
      _ = _ := by rw [← sum_mul, hmass, one_mul]

/-- Convert the first moment of the recorded operator into the exact
unnormalised mean bound required by averaged_cosetread. -/
theorem record_mean {ι α : Type*} (I : Finset ι) (μ : ι → ℝ) (D : Finset α)
    (X : ι → α → E) (hmass : ∑ i ∈ I, μ i = 1)
    (hX : ∀ i ∈ I, ∀ p ∈ D, ‖X i p‖ = ‖z‖)
    (hm : (∑ i ∈ I, μ i • ∑ p ∈ D, X i p) = (D.card : ℝ) • P (T z))
    (hP : PositiveContraction P) (hT : PositiveContraction T)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ‖z‖^2 - ⟪P z, z⟫_ℝ ≤ (s + t/1000000)^2)
    (ht : ‖z‖^2 - ⟪T z, z⟫_ℝ ≤ (t + t/1000000)^2) :
    (∑ i ∈ I, μ i * ∑ p ∈ D, ‖X i p - z‖^2) ≤ radiusSq s t (1/20000) * (D.card : ℝ) := by
  have hx (i : ι) (hi : i ∈ I) : (∑ p ∈ D, ‖X i p - z‖^2) =
      2 * ((D.card : ℝ) * ‖z‖^2 - ⟪z, ∑ p ∈ D, X i p⟫_ℝ) := by
    calc
      _ = ∑ p ∈ D, 2 * (‖z‖^2 - ⟪z,X i p⟫_ℝ) := by
        refine sum_congr rfl fun p hp' => ?_
        rw [norm_sub_sq_real, hX i hi p hp', real_inner_comm z]
        ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, inner_sum]
  have hm' := congrArg (fun x => ⟪z,x⟫_ℝ) hm

  rw [inner_sum, real_inner_smul_right] at hm'
  simp only [real_inner_smul_right] at hm'
  calc
    _ = ∑ i ∈ I, 2 * (μ i * ((D.card : ℝ) * ‖z‖^2) -
        μ i * ⟪z, ∑ p ∈ D, X i p⟫_ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hx i hi]
      ring
    _ = 2 * (‖z‖^2 - ⟪z,P (T z)⟫_ℝ) * (D.card : ℝ) := by
      rw [← mul_sum, sum_sub_distrib, ← sum_mul, hmass, hm']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (energy_slack hP hT hs hst hp ht) (Nat.cast_nonneg _)

end Energy

end Six.RouteCoset
end

section
/- Six/WalkStabiliser.lean -/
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
end

section
/- Six/WalkPotentialLate.lean -/
/-!
# Thirty-six draws from a previous power block

Paper.tex, lines 1403–1407 and 2812–2829. A cost bound controls the
second moment of displacement and gives a separate deterministic bound
on ordinary length. To enter the ball for their maximum, the latter
bound is only needed when the probability estimate is positive.
-/

noncomputable section
namespace Six.WalkPotentialLate

open Finset Real Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.BlockGrid

variable {i : Fin 4} {y s r : ℝ}

/-- Change from the earlier scale s to the current radius r. -/
theorem scale_cost (i : Fin 4) (hs : 0 < s) (hy : 4 ≤ y) (hr : s * y ≤ r)
    (m : ℕ) :
    ((m:ℝ) + 1) * ((trials i y : ℝ) * (s ^ 2 / d i)) ≤
      ((m:ℝ) + 1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) * r ^ 2 := by
  have hy' : 0 < y := by linarith only [hy]
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  calc
    _ = ((m:ℝ) + 1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) * (s * y) ^ 2 := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by positivity)

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G → V →ₗᵢ[ℝ] V) (hρ : ∀ (g h : G) (x : V), ρ (g * h) x = ρ g (ρ h x))
    {μ : G → ℝ} {z : V}

include hρ in
/-- Displacement second moment, valid for any number of independent draws. -/
theorem moment (hμ : IsLaw μ) (hs : 0 < s) (hy : 4 ≤ y) (hr : s * y ≤ r)
    (hB : StepBound (meanOp ρ (gram μ)) z (s ^ 2 / d i)) (m : ℕ) :
    (∑ g, power (power (gram μ) (trials i y)) (m+1) g * ‖ρ g z - z‖ ^ 2) ≤
      ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) * r ^ 2 := by
  have h : StepBound (meanOp ρ (power (gram μ) (trials i y))) z
      ((trials i y : ℝ) * (s ^ 2 / d i)) := by
    rw [WalkPotential.mean_power ρ hρ]
    exact hB.pow _
  refine (power_cost ρ hρ (power_law (gram_law hμ) _) h (m+1)).trans ?_
  rw [Nat.cast_succ]
  exact scale_cost i hs hy hr m

omit [Group G] in
/-- Markov's inequality in a specified ball, allowing a support restriction. -/
theorem retained_of_support {ν : G → ℝ} (hν : IsLaw ν) {B : Finset G}
    {D : G → ℝ} {a : ℝ} (hr : 0 < r)
    (hcost : ∑ g, ν g * D g ^ 2 ≤ a * r ^ 2)
    (hball : ∀ g, ν g ≠ 0 → D g ≤ r → g ∈ B) :
    1 - a ≤ retained B ν := by
  let D' := fun g => if ν g = 0 then r + 1 else D g
  have hB (g : G) (hg : D' g ≤ r) : g ∈ B := by
    by_cases hx : ν g = 0
    · simp [D', hx] at hg
      exact False.elim (not_le.mpr zero_lt_one hg)
    · exact hball g hx (by simpa [D', hx] using hg)
  have hc : ∑ g, ν g * D' g ^ 2 = ∑ g, ν g * D g ^ 2 := by
    refine sum_congr rfl fun g _ => ?_
    by_cases hx : ν g = 0 <;> simp [D', hx]
  apply sub_le_comm.mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  exact (retained_bound hν D' r hr.le hB).trans (hc.trans_le hcost)

include hρ in
/-- Probability of the ball for the full length ℓ. The input on ordinary
length is the output of BlockNext.next_length for the past block. -/
theorem retained_powers (hμ : IsLaw μ) (hs : 0 < s) (hy : 4 ≤ y) (hr : s * y ≤ r)
    (hB : StepBound (meanOp ρ (gram μ)) z (s ^ 2 / d i))
    {R : ℝ} (hR : 0 < R) {L cost : G → ℝ}
    (hone : L 1 = 0) (hsub : ∀ g h, L (g * h) ≤ L g + L h)
    (hl : LengthBound L (gram μ) (R * (s ^ 2 / d i)))
    (hcost : ∀ g, cost g = max ‖ρ g z - z‖ (√(L g / R)))
    (m : ℕ) :
    1 - ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2)) ≤
      retained (ball cost r) (power (power (gram μ) (trials i y)) (m+1)) := by
  have hp := power_law (power_law (gram_law hμ) (trials i y)) (m+1)
  have hy' : 0 < y := by linarith only [hy]
  have hr' : 0 < r := (mul_pos hs hy').trans_le hr
  by_cases ha : 1 ≤ ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y ^ 2))
  · refine (sub_nonpos.mpr ha).trans (sum_nonneg fun g _ => ?_)
    split
    · exact hp.1 _
    · exact le_rfl
  apply retained_of_support hp hr' (moment ρ hρ hμ hs hy hr hB m)
  intro g hg hD
  have hlen := ((hl.power hone hsub (trials i y)).power hone hsub (m+1)) g hg
  rw [Nat.cast_succ] at hlen
  have hs' : ((m:ℝ)+1) * ((trials i y : ℝ) * (s ^ 2 / d i)) ≤ r ^ 2 := by
    refine (scale_cost i hs hy hr m).trans ?_
    exact (mul_le_mul_of_nonneg_right (not_le.mp ha).le (sq_nonneg r)).trans_eq (one_mul _)
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [hcost, max_le_iff]
  refine ⟨hD, Real.sqrt_le_iff.mpr ⟨hr'.le, (div_le_iff₀ hR).mpr ?_⟩⟩
  linarith only [hlen, mul_le_mul_of_nonneg_left hs' hR.le]

end Six.WalkPotentialLate
end
end

section
/- Six/WalkChain.lean -/
/-! The earlier blocks supply a long orbit list at every scale. The walk
index and the level are chosen from the actual chain, and the targets are
injective tuples in the peak class. See paper.tex lines 2808–2835, 3246. -/

noncomputable section
namespace Six.WalkChain

open Real Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.BlockGrid Six.WalkStabiliser

variable {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n J : ℕ} {row : ℕ → Fin 4} {s β : ℕ → ℝ} {t : ℕ → ℕ → ℕ}
  [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
  {m : Metric G V} {μ : ℕ → G → ℝ} {F : Finset (Fin n)}

/-- The law μ b at the beginning of block b has positive square gram (μ b).
The trace input ranges only over powers that belong to that block. -/
structure History (n J : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) (μ : ℕ → G → ℝ) (row : ℕ → Fin 4) (s β : ℕ → ℝ)
    (t : ℕ → ℕ → ℕ) : Prop where
  chain : BlockEntropy.Chain J row s β t
  law : ∀ b < J, IsLaw (μ b)
  cost : ∀ b < J, StepBound (meanOp m.ρ (gram (μ b))) m.z ((s b)^2 / d (row b))
  length : ∀ b < J, LengthBound m.L (gram (μ b)) (m.R * ((s b)^2 / d (row b)))
  trace : ∀ b < J, ∀ k, d (row b) ≤ k → k ≤ M (row b) →
    fixedTrace (Fin (t b k) ↪ Fin n) (power (gram (μ b)) k) ≤ 3/2


omit [DecidableEq G] in
/-- Choose one tuple with the longest list of images. -/
private theorem longest {k : ℕ} (m : Metric G V) (hk : 2*k ≤ F.card)
    {r : ℝ} (hr : 0 < r) :
    ∃ (w : Fin k ↪ Fin n) (T : Finset (Fin k ↪ Fin n)),
      T ⊆ orbit m w r ∧ T.Nonempty ∧ (∀ z ∈ T, ∀ i, z i ∈ F) ∧
      ∀ v, ((images (starts F k) (WalkStabiliser.ball m r) v).card : ℝ) ≤ exp (log T.card) := by
  let I := images (starts F k) (WalkStabiliser.ball m r)
  have hpos : 0 < (starts F k).card := by
    rw [starts, WalkCard.card_tuples_in]
    exact Nat.descFactorial_pos.mpr (by omega)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
    (fun v => (I v).card) ⟨u, Finset.mem_univ _⟩
  have hsu : (I u).Nonempty := by
    refine ⟨⟨u,hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,ball_one m hr.le,?_⟩⟩
    exact one_smul _ _
  have hsw := hsu.card_pos.trans_le (hw u (Finset.mem_univ _))
  let T := (I w).image (fun z => z.val)
  have hT : T.card = (I w).card := Finset.card_image_of_injective _ Subtype.val_injective
  have hT' : 0 < T.card := hsw.trans_eq hT.symm
  refine ⟨w,T,?_,Finset.card_pos.mp hT',?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr (Finset.mem_filter.mp ha).2
  · intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp a.property).2
  · intro v
    rw [exp_log (by positivity),hT]
    exact Nat.cast_le.mpr (hw v (Finset.mem_univ _))

/-- The list estimate at every radius of a block after the initial 200.
In particular, the targets in this theorem can be used in the stabiliser
count without a separate list-size hypothesis. -/
theorem targets (h : History n J m μ row s β t) (hj : 200 ≤ J)
    (hL : 1000000 ≤ log (n : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    (hN : (t J (d (row J)) : ℝ) ≤ (n:ℝ) ^ (13/100:ℝ)) :
    ∀ x ∈ Set.Icc (-100 : ℝ) 0, ∃ (k : ℕ) (w : Fin k ↪ Fin n)
      (T : Finset (Fin k ↪ Fin n)),
      T ⊆ orbit m w (WalkSupply.radius (row J) (s J) x) ∧ T.Nonempty ∧
      (∀ z ∈ T, ∀ i, z i ∈ F) ∧
      0.447 * (t J (d (row J)) * log (n:ℝ)) *
        exp (a (row J) * (x - log (WalkVolume.factor (row J)))) -
        131072 * log (n:ℝ) ≤ log (T.card : ℝ) := by
  intro x hx
  let r := WalkSupply.radius (row J) (s J) x
  let R := BlockGrid.radius (s J) (row J)
  have hs := (h.chain.bounds J le_rfl).1
  have hr := WalkSupply.radius_pos (row J) hs x
  have hR : 0 < R := by simpa [WalkSupply.radius,R,BlockGrid.radius] using
    WalkSupply.radius_pos (row J) hs 0
  have hr₁ : exp (-100) * R ≤ r := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx.1) hR.le
  have hr₂ : r ≤ R := mul_le_of_le_one_right hR.le (exp_le_one_iff.mpr hx.2)

  obtain ⟨b,k,_,hb,_,hy,hys,_,ht,ht',hprice⟩ :=
    BlockEntropy.entropy_window h.chain hj hr₁ hr₂
  have hlev := (Nat.cast_le (α := ℝ) |>.mpr ht').trans hN
  have hsize := WalkThirtySix.two_mul_le_of_level hL hlev hF
  obtain ⟨w,T,hT,hne,hpeak,hmax⟩ := longest m hsize hr
  refine ⟨_,w,T,hT,hne,hpeak,?_⟩
  have hρ : ∀ g u : G, ∀ v : V, m.ρ (g*u) v = m.ρ g (m.ρ u v) := by
    intro g u v
    rw [map_mul]
    rfl
  have hsb := (h.chain.bounds b hb.le).1
  have hsys : s b * mesh k ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hsb).mp hys
  obtain ⟨hlo,hhi⟩ := trials_range (row b) (mesh k)
  have p : WalkSupply.Past (len m) F (row J) (s J) x (t J (d (row J))) (log T.card) :=
    { i := row b
      y := mesh k
      hy := hy
      t := t b (2 * trials (row b) (mesh k))
      ht := ht
      ht' := hlev
      μ := power (gram (μ b)) (trials (row b) (mesh k))
      law := power_law (gram_law (h.law b hb)) _
      trace := by rw [gram_power]; exact h.trace b hb _ hlo hhi
      mass := fun l _ => WalkPotentialLate.retained_powers m.ρ hρ (h.law b hb) hsb hy
        hsys (h.cost b hb) m.pos m.unit m.sub (h.length b hb) (fun _ => rfl) l
      price := hprice
      images_le := hmax }
  exact p.lower hL (BlockEntropy.minimumSize_pos.trans_le (h.chain.bounds J le_rfl).2)
    hs hF (TraceQuotients.ell_inv m.ρ m.z m.L m.inv)

end Six.WalkChain
end
end

section
/- Six/WalkReading.lean -/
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
end

section
/- Six/WalkRun.lean -/
/-! Building the history needed to supply a uniform law, paper.tex
lines 2781–2835 and 3236–3246. A completed block stores only its own
walk, the cost and the traces. No later volume is part of the history. -/
noncomputable section
namespace Six.WalkRun

open Real Set Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.WalkStabiliser Six.WalkChain

variable {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n : ℕ} [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
  {m : Metric G V}

structure Completed (n : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) (i : Fin 4) (s : ℝ) (β : ℝ) (t : ℕ → ℕ) (μ : G → ℝ) : Prop where
  rate : 0 ≤ β ∧ β ≤ B i
  powers : ∀ k, d i ≤ k → k < M i →
    t (k+1) = ⌈(1 + β / ((k:ℝ)+1)) * (t k:ℝ)⌉₊
  law : IsLaw μ
  cost : StepBound (meanOp m.ρ (gram μ)) m.z (s^2 / d i)
  length : LengthBound m.L (gram μ) (m.R * (s^2 / d i))
  trace : ∀ k, d i ≤ k → k ≤ M i → fixedTrace (Fin (t k) ↪ Fin n)
    (power (gram μ) k) ≤ 3/2

/-- A run has an initial level and radius, with a possibly empty list of
completed blocks. The law at its last level is still to be constructed. -/
inductive Run (n : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) : Fin 4 → ℝ → ℕ → Fin 4 → ℝ → ℕ → Prop where
  | start {i s N} : Run n m i s N i s N
  | cons {i j k s r N β t μ} (hij : i ≤ j)
      (done : Completed n m i s β t μ)
      (tail : Run n m j (scale i j * s) (t (M i)) k r N) :
      Run n m i s (t (d i)) k r N

variable {i j k : Fin 4} {s r : ℝ} {N T : ℕ}

theorem rows (run : Run n m i s N j r T) : i ≤ j := by
  induction run with
  | start => exact le_rfl
  | cons h _ _ ih => exact h.trans ih

theorem append (run : Run n m i s N j r T)
    {β : ℝ} {t : ℕ → ℕ} {μ : G → ℝ} (hjk : j ≤ k)
    (done : Completed n m j r β t μ) (ht : T = t (d j)) :
    Run n m i s N k (scale j k * r) (t (M j)) := by
  induction run with
  | start => subst_vars; exact .cons hjk done .start
  | cons h hd _ ih => exact .cons h hd (ih hjk done ht)

private def prepend {α : Type*} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | b+1 => f b


/-- Index a path so the radius and entropy comparisons apply verbatim. -/
theorem history (run : Run n m i s N j r T) (hs : 0 < s)
    (hN : BlockRatio.minimumSize ≤ N) :
    ∃ (J : ℕ) (row : ℕ → Fin 4) (u β : ℕ → ℝ) (t : ℕ → ℕ → ℕ) (μ : ℕ → G → ℝ),
      History n J m μ row u β t ∧ row 0 = i ∧ u 0 = s ∧ t 0 (d (row 0)) = N ∧
        row J = j ∧ u J = r ∧ t J (d (row J)) = T := by
  induction run with
  | @start i s N =>
    refine ⟨0,fun _ => i,fun _ => s,fun _ => 0,fun _ _ => N,fun _ _ => 0,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    constructor
    · constructor
      · exact hs
      · exact hN
      all_goals intro k hk; omega
    all_goals intro k hk; omega
  | @cons i j k s r N b v ν hij done tail ih =>
    have ht := BlockRound.block_mono_ceil (d_lt_M i).le done.rate.1 done.powers
    obtain ⟨J,row,u,β,t,μ,h,hstart,hu,hv,hrow,hu',hv'⟩ :=
      ih (mul_pos (scale_pos _ _) hs) (hN.trans ht)
    refine ⟨J+1,prepend i row,prepend s u,prepend b β,prepend v t,prepend ν μ,
      ?_,rfl,rfl,rfl,hrow,hu',hv'⟩
    constructor
    · constructor
      · exact hs
      · exact hN
      · rintro (_|a) ha
        · exact hij.trans ((rows tail).trans_eq hrow.symm)
        · exact h.chain.row_le a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · change u 0 = scale i (row 0) * s
          rw [hstart, hu]
        · exact h.chain.radius_step a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · exact done.rate
        · exact h.chain.rate a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · exact done.powers
        · exact h.chain.power a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · exact hv
        · exact h.chain.join a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.law
      · exact h.law a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.cost
      · exact h.cost a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.length
      · exact h.length a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.trace
      · exact h.trace a (Nat.lt_of_succ_lt_succ ha)


/-- Uniform volume available at the starting level, lines 3238–3241. -/
structure Opening (n : ℕ) (m : Metric G V) (s : ℝ) (N : ℕ) where
  x : ℝ
  σ : ℝ
  u : ℝ
  gap : u + 0.001 ≤ σ
  scale : s = (n:ℝ) ^ σ
  level : N = ⌊(n:ℝ) ^ x / (log n)^2⌋₊
  stop : (n:ℝ) ^ x ≤ log ((WalkStabiliser.ball m ((n:ℝ) ^ u)).card : ℝ)
  large : BlockRatio.minimumSize ≤ N

open Six.WalkSigned Six.WalkSupply Six.WalkIntegral Six.WalkReading

/-- Finite inputs for the two readings, lines 2312–2335 and 2830. -/
structure Reading (n : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) (j : Fin 4) (s : ℝ) (N : ℕ) where
  w : G
  g : G
  d : ℕ
  M : ℕ
  ζ : ℝ
  θ : ℝ
  F : Finset (Fin n)
  peak : (n:ℝ) ^ (499999/1000000:ℝ) ≤ (F.card : ℝ)
  pos : 0 < M
  fixed : ∀ t (z : Fin t ↪ Fin n), (∀ i, z i ∈ F) → g ^ d • z = z

  small : ∀ x ∈ Icc (-100 : ℝ) 0, ∀ l : ℕ, 1 ≤ l → l ≤ 10000 →
    len m (g ^ (l*d)) ≤ 0.001 * radius j s x
  lift : ∀ x ∈ Icc (-100 : ℝ) 0, ∀ i < 6, ∀ l : ℕ, 1 ≤ l → l ≤ 10000 →
    RouteCoset.Lifts w (g ^ (l*d)) (WalkReading.B m j s (x + log (A i))) M
  nonneg : 0 ≤ θ
  error : 100 * (log 1000 + 6 * log (10000 * M) + 6 * (ζ + 131072 * log (n:ℝ))) +
    12 * θ ≤ 0.004 * (N * log (n:ℝ))
  read : ∀ k < 6, ∀ x ∈ Icc (-100 : ℝ) 0, Retained w (WalkReading.B m j s (x + log (A k)))
    (WalkReading.B m j s (x + log (b k))) (WalkReading.B m j s (x + log (long k))) ζ
  short : ∀ k < 6, ∀ x ∈ Icc (log (A k)) (log (b k)),
    Retained w (WalkReading.B m j s x) (WalkReading.B m j s x) (WalkReading.B m j s (x + log 2.46)) θ

omit [DecidableEq G] in
private theorem log_mono (m : Metric G V) :
    Monotone (fun x => log ((WalkStabiliser.ball m x).card : ℝ)) := by
  intro u v huv
  have h := Finset.card_le_card (ball_mono m huv)
  by_cases hu : (WalkStabiliser.ball m u).card = 0
  · simp only [hu, Nat.cast_zero, log_zero]
    by_cases hv : (WalkStabiliser.ball m v).card = 0
    · simp [hv]
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv)
  exact log_le_log (by positivity) (Nat.cast_le.mpr h)


def uniformSet (m : Metric G V) (j : Fin 4) (r : ℝ) :=
  WalkStabiliser.ball m (r / (BlockNext.D j * √(BlockNext.d j : ℝ)))

omit [DecidableEq G] [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)] in
theorem early {J : ℕ} {row : ℕ → Fin 4} {u β : ℕ → ℝ} {t : ℕ → ℕ → ℕ}
    (hn : 0 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ)) (w : Opening n m (u 0) (t 0 (d (row 0))))
    (h : BlockEntropy.Chain J row u β t) (hj : J < 200) :
    exp ((nu (row J) + 0.0001) * (t J (d (row J)) * log (n:ℝ))) ≤
      ((uniformSet m (row J) (u J)).card : ℝ) := by
  have hr := (h.bounds J le_rfl).1
  have hD := D_pos (row J)
  have hd := d_pos (row J)
  have hpos : 0 < ((uniformSet m (row J) (u J)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,ball_one m (by positivity)⟩)
  rw [← le_log_iff_exp_le hpos, ← mul_assoc]
  exact BlockEarly.early h hj hn hL w.gap w.scale w.level (log_mono m) w.stop

omit [DecidableEq G] [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)] in
theorem start_volume (hn : 0 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ)) (w : Opening n m s N)
    (i : Fin 4) : exp ((nu i + 0.0001) * (N * log (n:ℝ))) ≤
      ((uniformSet m i s).card : ℝ) := by
  have h : BlockEntropy.Chain 0 (fun _ => i) (fun _ => s) (fun _ => 0) (fun _ _ => N) := by
    constructor
    · rw [w.scale]; positivity
    · exact w.large
    all_goals intro k hk; omega
  exact early (J := 0) (row := fun _ => i) (u := fun _ => s) (β := fun _ => 0)
    (t := fun _ _ => N) hn hL w h (by decide)

/-- The word supply bound, switching from the opening volume to the
thirty-six-draw estimate after the first 200 blocks. -/
theorem volume (hn : 0 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ)) (w : Opening n m s N)
    (h : Run n m i s N j r T) (ht : (T:ℝ) ≤ (n:ℝ) ^ (13/100:ℝ))
    (q : Reading n m j r T) :
    exp ((nu j + 0.0001) * (T * log (n:ℝ))) ≤ ((uniformSet m j r).card : ℝ) := by
  have hs : 0 < s := by rw [w.scale]; positivity
  obtain ⟨J,row,u,β,t,μ,hh,_,h₀,h₁,rfl,rfl,rfl⟩ := history h hs w.large
  by_cases hj : J < 200
  · have w₀ : Opening n m (u 0) (t 0 (d (row 0))) := by rw [h₀,h₁]; exact w
    exact early (J := J) (m := m) (row := row) (u := u) (t := t) hn hL w₀ hh.chain hj
  apply WalkReading.supply m q.w (row J) (hh.chain.bounds J le_rfl).1
    (by linarith) (BlockEntropy.minimumSize_pos.trans_le (hh.chain.bounds J le_rfl).2)
    q.pos q.fixed q.small q.lift q.nonneg q.error q.read q.short
  exact targets hh (not_lt.mp hj) (by linarith only [hL]) q.peak ht

end Six.WalkRun
end
end

section
/- Six/WalkStateCore.lean -/
/-! Walk invariant for the actual alternating action. The earlier blocks
are retained so the volume of the next uniform ball follows from the
history and the two finite readings. See paper.tex 2781–2835, 3236–3246. -/

noncomputable section
namespace Six.WalkState
set_option maxHeartbeats 175000
open Real GroupDiameter Babai.Alt Diameter250 OnAlt CostWalk BlockNext
  WalkCondition WalkOrbit WalkPotential WithLp WalkRun BlockReady

/-- Ordinary word length and its scale in the combined length. -/
structure Ordinary (G : Type*) [Group G] where
  L : G → ℝ
  R : ℝ
  pos : 0 < R
  unit : L 1 = 0
  sub : ∀ g h, L (g*h) ≤ L g + L h
  inv : ∀ g, L g⁻¹ = L g

variable {n k t : ℕ} {x s ρ : ℝ} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {ν : A n → ℝ}

def metric (z : OnAlt.Vector n k) (ord : Ordinary (A n)) :
    WalkStabiliser.Metric (A n) (TraceFinal.Space (A n) k) :=
  ⟨TraceFinal.copies (A n) k, toLp 2 z, ord.L, ord.R, ord.pos, ord.unit, ord.sub, ord.inv⟩

structure State (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (x s : ℝ)
    (t : ℕ) (ν : A n → ℝ) : Prop where
  ready : Ready z x s t ν
  length : LengthBound ord.L (gram ν) (ord.R * (s^2 / d (index x)))
  support : ∀ m, m ≤ M (index x) → LengthBound (TraceFinal.D z)
    (power (gram ν) m) (s * (n : ℝ) ^ (0.002 : ℝ))
  path : ∃ i r N, Nonempty (Opening n (metric z ord) r N) ∧
    Run n (metric z ord) i r N (index x) s t

theorem inv_sub (ord : Ordinary (A n)) (g h : A n) :
    ord.L (g⁻¹ * h) ≤ ord.L g + ord.L h :=
  (ord.sub g⁻¹ h).trans_eq (by rw [ord.inv])


abbrev W (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (x s : ℝ) :=
  uniformSet (metric z ord) (index x) s

theorem W_bounds (g : A n) (hg : g ∈ W z ord x s) :
    TraceFinal.D z g ^ 2 ≤ s^2 / (D (index x)^2 * d (index x)) ∧
    ord.L g ≤ ord.R * (s^2 / (D (index x)^2 * d (index x))) := by
  have hb : max (TraceFinal.D z g) (√(ord.L g / ord.R)) ≤
      s / (D (index x) * √(d (index x) : ℝ)) := (WalkStabiliser.mem_ball (metric z ord) (r := s / (D (index x) * √(d (index x) : ℝ)))).mp hg
  have h := pow_le_pow_left₀ (le_max_of_le_left (show 0 ≤ TraceFinal.D z g from norm_nonneg _)) hb 2
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h
  refine ⟨(pow_le_pow_left₀ (show 0 ≤ TraceFinal.D z g from norm_nonneg _) (le_max_left _ (√(ord.L g / ord.R))) 2).trans h, ?_⟩
  rw [mul_comm, ← div_le_iff₀ ord.pos]
  have hr := (Real.sqrt_le_iff.mp (max_le_iff.mp hb).2).2
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hr
  exact hr

theorem ball_of_volume (hs : 0 < s)
    (hv : exp ((nu (index x)+0.0001) * (t * log (n:ℝ))) ≤ ((W z ord x s).card : ℝ)) :
    Ball z x s t (W z ord x s) := by
  have hd := d_pos (index x)
  have hD := D_pos (index x)
  refine ⟨⟨1,WalkStabiliser.ball_one (metric z ord) (by positivity)⟩,?_,hv,fun g hg => (W_bounds g hg).1⟩
  intro g hg
  apply (WalkStabiliser.mem_ball (metric z ord)).mpr
  rw [WalkStabiliser.len, TraceQuotients.ell_inv _ _ _ (metric z ord).inv]
  exact (WalkStabiliser.mem_ball (metric z ord)).mp hg

end Six.WalkState
end
end

section
/- Six/WalkState.lean -/
/-! Walk invariant for the actual alternating action. The earlier blocks
are retained so the volume of the next uniform ball follows from the
history and the two finite readings. See paper.tex 2781–2835, 3236–3246. -/

noncomputable section
namespace Six.WalkState
set_option maxHeartbeats 175000
open Real GroupDiameter Babai.Alt Diameter250 OnAlt CostWalk BlockNext
  WalkCondition WalkOrbit WalkPotential WithLp WalkRun BlockReady

variable {n k t : ℕ} {x s ρ : ℝ} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {ν : A n → ℝ}

/-- The stop volume and the walk before adding the first uniform law.
Only the ordinary length of this walk, its quadratic displacement and
one trace of its Gram law enter the initial step. -/
def Seed (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (a σ u : ℝ) : Prop :=
  let N := initial n a
  let s := (n:ℝ) ^ σ
  let i := index (Block.level (log n) N)
  BlockRatio.minimumSize ≤ N ∧
  (n:ℝ)^a ≤ log ((WalkStabiliser.ball (metric z ord) ((n:ℝ)^u)).card : ℝ) ∧
  ∃ ν : A n → ℝ, IsLaw ν ∧
    (∑ g, ν g * TraceFinal.D z g ^ 2) ≤ 0.04 * (s ^ 2 / d i) ∧
    fixedTrace (Tuple n N) (gram ν) ≤ 5/4 ∧
    LengthBound ord.L ν (ord.R * (s^2 / d i) / 4)

def Prepared (z : OnAlt.Vector n k) (ord : Ordinary (A n)) : Prop :=
  Seed z ord 0.0158 0.71865 0.71072 ∨ Seed z ord 0.04795 1.326 1.302

private theorem begin_seed (hn : Room n) {a σ u : ℝ} (ha : 0.0158 ≤ a)
    (ha' : a ≤ 0.04795) (hgap : u + 0.001 ≤ σ) (h : Seed z ord a σ u) :
    ∃ ν, State z ord (Block.level (log n) (initial n a)) ((n:ℝ)^σ) (initial n a) ν := by
  obtain ⟨hlarge,hstop,μ,hμ,hcost,htrace,hl⟩ := h
  obtain ⟨_,hlo,hhi⟩ := initial_bounds hn.one hn.long hn.logs
    (show 0.01 ≤ a by linarith)
  let y := Block.level (log n) (initial n a)
  let S := (n:ℝ)^σ
  have hs : 0 < S := rpow_pos_of_pos hn.pos _
  let o : Opening n (metric z ord) S (initial n a) :=
    ⟨a,σ,u,hgap,rfl,rfl,hstop,hlarge⟩
  have hb : Ball z y S (initial n a) (W z ord y S) :=
    ball_of_volume hs (start_volume hn.pos hn.long o (index y))
  have hready := begin_walk hn hs (show 0.0147 ≤ y by dsimp [y]; linarith)
    (show y ≤ 0.128 by dsimp [y]; linarith) rfl hlarge hμ hb hcost htrace
  refine ⟨_,hready,?_,BlockSupport.first hn hs z (W z ord y S) μ (index y),
    index y,S,initial n a,⟨o⟩,Run.start⟩
  exact (initial_length (TraceFinal.copies (A n) k) (z := toLp 2 z) (W := W z ord y S)
    (s := S) (k := 262144) (j := index y) ord.pos.le ord.unit ord.sub (inv_sub ord) hl
    (fun g hg => (W_bounds g hg).2)).1

theorem opening (hn : Room n) (h : Prepared z ord) :
    (∃ ν, State z ord (Block.level (log n) (initial n 0.0158)) ((n:ℝ)^(0.71865:ℝ))
        (initial n 0.0158) ν) ∨
    (∃ ν, State z ord (Block.level (log n) (initial n 0.04795)) ((n:ℝ)^(1.326:ℝ))
        (initial n 0.04795) ν) := by
  rcases h with h|h
  · exact Or.inl (begin_seed hn (u := 0.71072) (by norm_num) (by norm_num) (by norm_num) h)
  · exact Or.inr (begin_seed hn (u := 1.302) (by norm_num) (by norm_num) (by norm_num) h)

private theorem level_le (hn : Room n) (h : Ready z x s t ν) (hx : x < 0.125)
    (hl : 0.524 ≤ ρ) :
    (nextSize (index x) ρ x t : ℝ) ≤ (n:ℝ) ^ (13/100:ℝ) := by
  have hx' : 0 < x := by linarith only [h.lower]
  have hp : 0 < ρ := by linarith only [hl]
  have ht := nextSize_pos (index x) h.pos hx' hp
  have hadv := advance_size (ρ := ρ) (index x) h.pos h.level
  have hh := overshoot hn.plus hp hx' hadv
  have he : 262144 / log (n : ℝ) ≤ 0.003 := by
    rw [div_le_iff₀ hn.plus]
    linarith only [hn.long]
  have hb : Block.level (log n) (nextSize (index x) ρ x t) ≤ 13/100 := by
    linarith only [hx,hh,he]
  rw [Block.level, div_le_iff₀ hn.plus] at hb
  rw [← log_le_log_iff (Nat.cast_pos.mpr ht) (rpow_pos_of_pos hn.pos _), log_rpow hn.pos]
  exact hb

/-- Completed traces, with the same ceilings as the numerical step. -/
theorem completed (hn : Room n) (h : State z ord x s t ν)
    (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808) (data : Data ν x ρ t) :
    Completed n (metric z ord) (index x) s (Block.beta (index x) ρ x)
      (sizes (index x) ρ x t) ν := by
  have hx : 0 < x := by linarith only [h.ready.lower]
  have hp : 0 < ρ := by linarith only [hl]
  refine ⟨⟨le_min (by positivity) (B_pos _).le, min_le_right _ _⟩,
    sizes_step _ _ _ _, h.ready.law, h.ready.quadratic, h.length, ?_⟩
  exact fun m hm hm' => (traces hn h.ready hl hr data m hm hm').1


/-- A single step of the six-interval volume argument. The new ball is
constructed by the proof from the earlier history and the reading inputs. -/
theorem advance (hn : Room n) (h : State z ord x s t ν) (hs : 0 < s)
    (hx : x < 0.125) (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808) (data : Data ν x ρ t)
    (hread : Nonempty (Reading n (metric z ord) (index (target n x ρ t))
      (next_radius n x ρ t s) (nextSize (index x) ρ x t))) :
    ∃ μ, State z ord (target n x ρ t) (next_radius n x ρ t s)
      (nextSize (index x) ρ x t) μ := by
  let y := target n x ρ t
  let R := next_radius n x ρ t s
  let T := nextSize (index x) ρ x t
  have hy := index_mono (grows hn h.ready hl).le
  obtain ⟨i,r,N,⟨o⟩,p⟩ := h.path
  have p' : Run n (metric z ord) i r N (index y) R T :=
    WalkRun.append p hy (completed hn h hl hr data) (sizes_base _ _ _ _).symm
  obtain ⟨q⟩ := hread
  have hv := WalkRun.volume hn.pos hn.long o p' (level_le hn h.ready hx hl) q
  have hb : Ball z y R T (W z ord y R) :=
    ball_of_volume (mul_pos (scale_pos _ _) hs) hv
  have hrdy := BlockReady.advance hn h.ready hs hx hl hr data hb
  refine ⟨_,hrdy,?_,BlockSupport.next hn hs z (W z ord y R) ν (index x) (index y),
    i,r,N,⟨o⟩,p'⟩
  exact (next_length (TraceFinal.copies (A n) k) (z := toLp 2 z) (W := W z ord y R)
    (k := 262144) hy hs ord.pos.le ord.unit ord.sub (inv_sub ord) h.length
    (fun g hg => (W_bounds g hg).2)).1

end Six.WalkState
end
end

section
/- Six/BlockSpectrum.lean -/
/-!
# A common spectrum for all tuple powers

Paper.tex 1633–1643 and 2751–2777. Young's rule expresses each tuple trace
as the same finite list of eigenvalue powers with binomial multiplicities.
The list is independent of both the tuple length and the exponent.
-/

namespace Six.BlockSpectrum

open Finset Equiv GroupDiameter YoungDiagram UnitaryRep Babai.Alt OnAlt
  WalkCondition WalkOrbit WalkTraceLate BlockNext BlockReady CostWalk

noncomputable section

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem mass_mix (μ ν : Law G) : (μ * ν).mass = mix μ.mass ν.mass := by
  funext g
  change (μ.bind (fun h => ν.map (fun u => h * u))).mass g = _
  rw [Law.mass_bind, μ.ex_eq_sum_mass]
  refine Finset.sum_congr rfl fun h _ => congrArg (μ.mass h * ·) ?_
  rw [Law.mass_map, Law.mass]
  simp only [eq_inv_mul_iff_mul_eq]

theorem mass_power (μ : Law G) (m : ℕ) : (μ ^ m).mass = power μ.mass m := by
  induction m with
  | zero =>
    rw [pow_zero]
    funext g
    change (Law.pure (1 : G)).mass g = WalkKernel.oneLaw G g
    simp [WalkKernel.oneLaw, Law.mass_pure, eq_comm]
  | succ m ih =>
    rw [pow_succ', mass_mix, ih, power]

variable {n : ℕ}

abbrev Part (n k : ℕ) := ↥((ofCard n).filter fun Y => GroupDiameter.level Y = k)

abbrev Index (n : ℕ) :=
  Σ k : ↥(Icc 1 n), Σ Y : Part n k,
    Fin Y.val.tail.numTableaux × StandardTableau.OfShape n Y.val

variable {μ : Law (Perm (Fin n))}

def eig (pd : PositiveDefinite μ) (i : Index n) : ℝ :=
  (pd (specht n i.2.1.val)).1.eigenvalues i.2.2.2

theorem eig_nonneg (pd : PositiveDefinite μ) (i : Index n) : 0 ≤ eig pd i :=
  (pd (specht n i.2.1.val)).eigenvalues_nonneg i.2.2.2

theorem formula (pd : PositiveDefinite μ) {t : ℕ} (ht : 2 * t ≤ n) (m : ℕ) :
    fixedTuples t (μ ^ m) = WalkPower.trace (fun i : Index n => i.1.val) (eig pd) t m := by
  rw [fixedTuples_eq_sum_levels ht, WalkPower.trace, Fintype.sum_sigma]
  congr 1
  rw [← Finset.sum_coe_sort]
  refine sum_congr rfl fun k _ => ?_
  rw [levelTrace, ← Finset.sum_coe_sort, mul_sum, Fintype.sum_sigma]
  refine sum_congr rfl fun Y _ => ?_
  have e : tr (specht n Y.val) (μ ^ m) =
      ∑ i, (pd (specht n Y.val)).1.eigenvalues i ^ m := by
    rw [tr, map_pow, (pd (specht n Y.val)).1.sum_eigenvalues_pow]
    rfl
  rw [e, Fintype.sum_prod_type]
  change _ = ∑ _ : Fin Y.val.tail.numTableaux,
    ∑ i, (t.choose k : ℝ) * ((pd (specht n Y.val)).1.eigenvalues i) ^ m
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem common {ν : A n → ℝ} (hν : IsLaw ν) :
    ∃ (N : ℕ) (lev : Fin N → ℕ) (ev : Fin N → ℝ),
      (∀ i, 1 ≤ lev i) ∧ (∀ i, 0 ≤ ev i) ∧
      ∀ t m, 2 * t ≤ n → F n ν t m = WalkPower.trace lev ev t m := by
  let μ := symmetrize (Law.ofMass ν hν.1 hν.2)
  have hm : μ.mass = gram ν := by
    unfold μ
    rw [BlockMix.mass_symmetrize]
    exact congrArg gram (funext fun g => Law.mass_ofMass ν hν.1 hν.2 g)
  have pd : PositiveDefinite (extend μ) := by
    unfold μ
    rw [BlockMix.extend_symmetrize]
    exact positiveDefinite_symmetrize _
  let e := (Fintype.equivFin (Index n)).symm
  refine ⟨_, fun j => (e j).1.val, fun j => eig pd (e j),
    fun j => (mem_Icc.mp (e j).1.property).1, fun j => eig_nonneg pd (e j), ?_⟩
  intro t m ht
  have hf := formula pd ht m
  rw [extend_pow, BlockMix.tuple_trace, mass_power, hm] at hf
  rw [F, hf, WalkPower.trace, WalkPower.trace]
  congr 1
  exact (Equiv.sum_comp e (fun i => (t.choose i.1.val : ℝ) * eig pd i ^ m)).symm

variable {k t : ℕ} {z : OnAlt.Vector n k} {x s ρ : ℝ} {ν : A n → ℝ}

/-- All principal and auxiliary lengths fit the range of Young's rule. -/
theorem spectrum {i : Fin 4} {T : ℕ → ℕ} {β : ℝ}
    (hν : IsLaw ν) (ht : 3 * T (d i) ≤ n) (hcut : BlockAux.cutoff ≤ T (d i))
    (hb : 0 ≤ β) (hB : β ≤ B i)
    (hstep : ∀ m, d i ≤ m → m < M i → T (m+1) = WalkPower.nextSize β m (T m)) :
    Nonempty (Spectrum n ν i β T) := by
  obtain ⟨N, lev, ev, pos, nn, calcF⟩ := common hν
  have small (m : ℕ) (hd : d i ≤ m) (hm : m < M i) :
      2 * WalkLate.level β m (T m) ≤ n := by
    have hnu : nu i ≤ 3/2 := by fin_cases i <;> norm_num [nu]
    have h := (BlockAux.aux_bounds i (t := T) hb hB hcut hstep hd hm).2.le
    have hu : (WalkLate.level β m (T m) : ℝ) ≤ (3/2) * (T (d i) : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hnu (Nat.cast_nonneg _))
    have hh : (3:ℝ) * T (d i) ≤ n := by exact_mod_cast ht
    exact_mod_cast (show (2:ℝ) * WalkLate.level β m (T m) ≤ n by
      linarith only [hu,hh])
  refine ⟨⟨N, lev, ev, pos, nn, ?_, ?_⟩⟩
  · intro m hd hm
    apply calcF
    rcases eq_or_lt_of_le hd with rfl | h
    · omega
    cases m with
    | zero => omega
    | succ m =>
      have h : d i ≤ m := by omega
      have hz : T (m+1) ≤ WalkLate.level β m (T m) :=
        (BlockAux.aux_bounds i (t := T) hb hB hcut hstep h hm).1
      exact (Nat.mul_le_mul_left _ hz).trans (small m h hm)
  · intro m hd hm
    exact calcF _ _ (small m hd hm)

/-- The remaining per-power cycle and tensor information, before
the generating-function estimates of WalkTraceLate. -/
def Raw (ν : A n → ℝ) (x ρ : ℝ) (t : ℕ) : Prop :=
  let i := index x
  let β := Block.beta i ρ x
  let T := sizes i ρ x t
  ∀ m, d i ≤ m → m < M i → F n ν (T m) m ≤ 3/2 →
    Nonempty (RawCycleData n ρ x (power (gram ν) m 1) β m (T m)
      (F n ν (WalkLate.level β m (T m)) (m+1)))

theorem data (hn : Diameter250.Room n) (h : Ready z x s t ν)
    (hl : 0.524 ≤ ρ) (raw : Raw ν x ρ t) : Data ν x ρ t := by
  let i := index x
  let T := sizes i ρ x t
  have hb : 0 ≤ Block.beta i ρ x := by
    have hx : 0 < x := by linarith only [h.lower]
    have hp : 0 < ρ := by linarith only [hl]
    exact le_min (by positivity) (B_pos i).le
  have hB : Block.beta i ρ x ≤ B i := min_le_right _ _
  have he : T (d i) = t := sizes_base i ρ x t
  have ht : 3 * T (d i) ≤ n := by
    rw [he]
    exact tuple_third hn.one (by linarith only [hn.long]) h.pos (h.level ▸ h.upper)
  have hcut : BlockAux.cutoff ≤ T (d i) := by
    rw [he]
    exact (le_max_left _ _).trans h.size
  have hlog : x * Real.log (n : ℝ) ≤ Real.log (T (d i) : ℝ) := by
    rw [he, h.level, Block.level, div_mul_cancel₀ _ hn.plus.ne']
  exact ⟨spectrum h.law ht hcut hb hB (sizes_step i ρ x t),
    data_of_counts h.law (by linarith only [hn.long]) h.lower hlog hb hB hcut
      (by omega : 2 * T (d i) ≤ n) (sizes_step i ρ x t) raw⟩

end
end Six.BlockSpectrum
end
