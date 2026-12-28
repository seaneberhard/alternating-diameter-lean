import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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
