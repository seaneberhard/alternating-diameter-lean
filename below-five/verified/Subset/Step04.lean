import Subset.Step03

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/SplitEigen.lean -/
/-!
## Splitting a centred eigenvector in Section 4

Take w to be the walk on the original word ball and W its probability mass
function on the alternating group. Push the eigenvector forward by the
prefix map, without dividing by the fibre size. If this marginal is nonzero,
it is a centred eigenvector at the preceding degree. Otherwise use the
injective map to (prefix, last letter) and fill the forbidden entries
with zero. The resulting rows are the input to the angular estimate.
The symmetry hypothesis is used only to change the action convention
from Babai.Law.act to the inverse action on row coordinates.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.SplitEigen

variable {n p : ℕ} {B : Finset (A n)} {d e : ℝ}

section Marginals
variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
/-- Equivariant pushforward preserves the eigenvalue, allowing the zero vector. -/
lemma push_eigen [MulAction (A n) X] [MulAction (A n) Y]
    {w : Babai.Law B} {f : X → ℝ} (he : w.act f = (1-e) • f)
    (q : X → Y) (hq : ∀ (g : A n) x, q (g • x) = g • q x) :
    w.act (Babai.marginal q f) = (1-e) • Babai.marginal q f := by
  rw [w.act_marginal hq, he]
  funext y
  simp only [Babai.marginal, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- An improving Rayleigh quotient forces the prefix marginal to vanish. -/
lemma vanish [MulAction (A n) X] [MulAction (A n) Y]
    {w : Babai.Law B} {f : X → ℝ} (hf : Babai.centered f)
    (he : w.act f = (1-e) • f)
    (q : X → Y) (hq : ∀ (g : A n) x, q (g • x) = g • q x)
    (prev : ∀ g : Y → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (h : e < d) : Babai.marginal q f = 0 := by
  have le := prev _ (hf.marginal q)
  rw [push_eigen he q hq] at le
  have eq (g : Y → ℝ) :
      Babai.pairing g ((1-e) • g) = (1-e) * Babai.energy g := by
    rw [← Babai.pairing_self]
    simp only [Babai.pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq] at le
  apply Babai.energy_zero
  by_contra ne
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left h (1:ℝ))
    ((Babai.energy_nonneg _).lt_of_ne (Ne.symm ne))).not_ge le

lemma fst_sum (g : X × Y → ℝ) (z : X) :
    Babai.marginal Prod.fst g z = ∑ i, g (z,i) := by
  classical
  rw [Babai.marginal, Fintype.sum_prod_type, sum_eq_single z]
  · simp
  · intro a _ h
    simp [Babai.bit, h]
  · simp

end Marginals

def coords (t : Tuples n (p+1)) : Tuples n p × Fin n :=
  ((cut p 1 t).1, (cut p 1 t).2 0)

lemma coords_injective : Function.Injective (coords (n:=n) (p:=p)) := by
  intro t u h
  apply cut_inj p 1
  have first := congrArg Prod.fst h
  refine Prod.ext first ?_
  apply Function.Embedding.ext
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact congrArg Prod.snd h

lemma coords_action (g : A n) (t : Tuples n (p+1)) :
    coords (g • t) = g • coords t := rfl

lemma fresh (t : Tuples n (p+1)) :
    (coords t).2 ∉ Exceptional.underlying (coords t).1 := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_map.mp h
  change t (Fin.castAdd 1 i) = t (Fin.natAdd p (0 : Fin 1)) at hi
  have eq := congrArg Fin.val (t.injective hi)
  change i.val = p + 0 at eq
  exact i.isLt.ne (eq.trans (Nat.add_zero _))

lemma forbidden (f : Tuples n (p+1) → ℝ) (z : Tuples n p) (i : Fin n)
    (hi : i ∈ Exceptional.underlying z) : Babai.marginal coords f (z,i) = 0 := by
  apply sum_eq_zero
  intro t _
  have ne : coords t ≠ (z,i) := by
    intro h
    have no := fresh t
    rw [h] at no
    exact no hi
  rw [Babai.bit_no ne, zero_mul]

/-- Splitting one degree, with the old gap or nonzero centred rows as output.
No transitivity or waiting probability is required. -/
theorem split (W : Law (A n)) (w : Babai.Law B)
    (agree : ∀ b : A n → ℝ, W.ex b = w.mean b)
    (rev : ∀ b : A n → ℝ, W.ex (fun h => b h⁻¹) = W.ex b)
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.centered f) (hne : f ≠ 0)
    (he : w.act f = (1-e) • f) (_hp : p+1 ≤ n) :
    d ≤ e ∨ ∃ x : Tuples n p → Fin n → ℝ,
      (∃ z i, x z i ≠ 0) ∧
      (∀ z i, i ∈ Exceptional.underlying z → x z i = 0) ∧
      (∀ z, ∑ i, x z i = 0) ∧
      ∀ z i, W.ex (fun h => x (h⁻¹ • z) (h.val.symm i)) = (1-e) * x z i := by
  rcases le_or_gt d e with h | h
  · exact Or.inl h
  right
  let g := Babai.marginal coords f
  refine ⟨fun z i => g (z,i), ?_, forbidden f, ?_, ?_⟩
  · by_contra! all
    apply hne
    funext t
    exact (Babai.marginal_inj coords_injective f t).symm.trans
      (all (coords t).1 (coords t).2)
  · have hz : Babai.marginal (Prod.fst ∘ coords) f = 0 :=
      vanish hf he _ (fun _ _ => rfl) prev h
    intro z
    rw [← fst_sum g z]
    unfold g
    rw [Babai.marginal_comp, hz]
    rfl
  · intro z i
    let b (a : A n) := g (a • (z,i))
    change W.ex (fun h => b h⁻¹) = (1-e) * g (z,i)
    rw [rev b, agree]
    exact congrFun (push_eigen he coords coords_action) (z,i)


end Diameter250.Faster.Independent.SplitEigen
end

/- Sharper/IdentifyRow.lean -/
/-!
Section 4, from centred Euclidean rows to the coupled directions.

At a fixed nonzero row z take J to be the joint law of (D,v,b,b') and
m the law of bv. The letter actions of bv and b'v agree on the prefix,
so their relative permutation restricts to its complement. Both directions
are pulled back from the same target row along the two letter actions.
The counting norm agrees with the angular convention in RowGap because
the coordinate vectors are normalized before the inner product is taken.
-/

noncomputable section
open Finset Babai.Alt
open scoped InnerProductSpace

namespace Diameter250.Faster.Independent.IdentifyRow

open Exceptional RowGap

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n p : ℕ}

/-- Push a row vector forward along the permutation of letters. -/
def rot (g : A n) : E n →ₗᵢ[ℝ] E n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ g.val).toLinearIsometry

@[simp] theorem rot_apply (g : A n) (f : E n) (i : Fin n) :
    rot g f i = f (g.val.symm i) := rfl

/-- The simultaneous action on the ordered prefix. -/
def act (g : A n) : Equiv.Perm (Tuples n p) := MulAction.toPerm g

@[simp] theorem act_apply (g : A n) (z : Tuples n p) : act g z = g • z := rfl

theorem act_letter (g : A n) (z : Tuples n p) (i : Fin p) :
    act g z i = g.val (z i) := rfl

private lemma complement_sum (P : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i ∈ P, f i = 0) :
    (∑ i : ↥(Pᶜ), f i.val) = ∑ i, f i := by
  rw [← sum_subtype (p := fun i => i ∈ Pᶜ) Pᶜ (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ _) fun i _ hi => hf i (by simpa using hi)

private lemma direction_apply (f : E n) (i : Fin n) :
    direction f i = ‖f‖⁻¹ * f i := rfl

private lemma direction_unit (f : E n) (hf : f ≠ 0) :
    ‖direction f‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg f)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]

private lemma source (P : Finset (Fin n)) (f : E n)
    (hP : ∀ i ∈ P, f i = 0) (hz : ∑ i, f i = 0) (hf : f ≠ 0) :
    (∑ i : ↥(Pᶜ), (direction f i.val)^2) = 1 ∧
    (∑ i : ↥(Pᶜ), direction f i.val) = 0 := by
  have hp (i : Fin n) (hi : i ∈ P) : direction f i = 0 := by
    rw [direction_apply, hP i hi, mul_zero]
  constructor
  · rw [complement_sum P (fun i => (direction f i)^2) (fun i hi => by simp [hp i hi]),
      ← EuclideanSpace.real_norm_sq_eq, direction_unit f hf, one_pow]
  · rw [complement_sum P (fun i => direction f i) hp]
    simp only [direction_apply, ← mul_sum, hz, mul_zero]

/-- Even the zero target row is admissible. No calculation divides by its norm. -/
private lemma target (P : Finset (Fin n)) (g : A n) (f : E n) :
    (∑ i : ↥(Pᶜ), (direction f (g.val i.val))^2) ≤ 1 := by
  rw [← sum_subtype (p := fun i => i ∈ Pᶜ) Pᶜ (fun _ => Iff.rfl)
    (fun i => (direction f (g.val i))^2)]
  calc
    _ ≤ ∑ i, (direction f (g.val i))^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ i, (direction f i)^2 := Equiv.sum_comp g.val (fun i => (direction f i)^2)
    _ = ‖direction f‖^2 := (EuclideanSpace.real_norm_sq_eq _).symm
    _ ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (direction_norm_le f) 2

private lemma inner_rot (P : Finset (Fin n)) (g : A n) (a b : E n)
    (ha : ∀ i ∈ P, a i = 0) :
    (∑ i : ↥(Pᶜ), a i.val * b (g.val i.val)) = ⟪rot g a, b⟫_ℝ := by
  rw [complement_sum P (fun i => a i * b (g.val i))
    (fun i hi => by rw [ha i hi, zero_mul]), PiLp.inner_apply]
  refine Fintype.sum_equiv g.val _ _ fun i => ?_
  rw [rot_apply, g.val.symm_apply_apply, Real.inner_apply]

/-- If a and b agree on P, then b⁻¹a induces a permutation of the complement. -/
theorem relative (P : Finset (Fin n)) (a b : A n)
    (h : ∀ i ∈ P, a.val i = b.val i) :
    ∃ q : Equiv.Perm ↥(Pᶜ), ∀ i, a.val i.val = b.val (q i).val := by
  let r : Equiv.Perm (Fin n) := a.val.trans b.val.symm
  have fix (i : Fin n) (hi : i ∈ P) : r i = i := by
    change b.val.symm (a.val i) = i
    rw [h i hi, b.val.symm_apply_apply]
  have pres (i : Fin n) : r i ∈ Pᶜ ↔ i ∈ Pᶜ := by
    simp only [mem_compl]
    apply not_congr
    constructor
    · intro hi
      rwa [r.injective (fix (r i) hi)] at hi
    · intro hi
      rwa [fix i hi]
  refine ⟨r.subtypePerm (p := fun i => i ∈ Pᶜ) pres, fun i => ?_⟩
  exact (b.val.apply_symm_apply (a.val i.val)).symm

/-- A nonzero centred row supplies all the coordinates required by BallRows. -/
theorem identify {T : Kernel n} {x : Tuples n p → E n} {z : Tuples n p}
    (off : ∀ z i, i ∈ underlying z → x z i = 0)
    (centered : ∀ z, ∑ i, x z i = 0) (nz : x z ≠ 0)
    (J : Law (Finset (Fin n) × A n × A n × A n)) (m W : Law (A n))
    (left : J.map (fun o => o.2.2.1 * o.2.1) = m)
    (right : J.map (fun o => o.2.2.2 * o.2.1) = m)
    (same : ∀ o ∈ J.support, ∀ i ∈ underlying z,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i)
    (kernel : ∀ i j : Fin n, T (underlying z) i j =
      J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j))
    (dom : ∀ h, m.mass h ≤ 4 * W.mass h) :
    BallRows.CoupledRow T (underlying z) W (RowGap.angular W.mass act rot x z) := by
  classical
  let P := underlying z
  let L := fun o : Finset (Fin n) × A n × A n × A n => o.2.2.1 * o.2.1
  let R := fun o : Finset (Fin n) × A n × A n × A n => o.2.2.2 * o.2.1
  have perm : ∀ o, ∃ q : Equiv.Perm ↥(Pᶜ), o ∈ J.support →
      ∀ i, (L o).val i.val = (R o).val (q i).val := by
    intro o
    by_cases ho : o ∈ J.support
    · obtain ⟨q,hq⟩ := relative P (L o) (R o) (same o ho)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨Equiv.refl _, fun h => (ho h).elim⟩
  choose σ hσ using perm
  have src := source P (x z) (off z) (centered z) nz
  refine ⟨J,m,(fun i => direction (x z) i.val),
    (fun g i => direction (x (act g z)) (g.val i.val)), σ, src.1, src.2,
    (fun g => target P g (x (act g z))), left, right, ?_, ?_, dom, ?_⟩
  · intro o ho i
    have he : act (L o) z = act (R o) z := by
      refine Function.Embedding.ext fun k => ?_
      exact same o ho (z k) (mem_map.mpr ⟨k, mem_univ _, rfl⟩)
    change direction (x (act (L o) z)) ((L o).val i.val) =
      direction (x (act (R o) z)) ((R o).val (σ o i).val)
    rw [he, hσ o ho i]
  · intro i j _
    rw [kernel]
    refine J.pr_congr_support fun o ho => ?_
    change (L o).val i.val = (R o).val j.val ↔ σ o i = j
    rw [hσ o ho i]
    exact ⟨fun h => Subtype.ext ((R o).val.injective h), fun h => by rw [h]⟩
  · rw [Law.ex_eq_sum_mass, RowGap.angular]
    refine sum_congr rfl fun g _ => ?_
    refine congrArg (fun c : ℝ => W.mass g * (1 - c)) ?_
    exact inner_rot P g (direction (x z)) (direction (x (act g z)))
      (fun i hi => by rw [direction_apply, off z i hi, mul_zero])


end Diameter250.Faster.Independent.IdentifyRow
end

/- Sharper/PrefixVariance.lean -/
/-!
§4 of towards-five. Use the degree p Rayleigh inequality twice when
constructing BallRows.Rows. If summing the eigenfunction over each last
letter gives a nonzero function, eigen_bound gives the first disjunct.
Otherwise take σ to be the action on the ordered prefixes. The row norms
need not be centred, so use poincare for the preceding gap in the second
disjunct. Equality of expectations identifies the two presentations of
the same law. Neither comparison needs symmetry.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.PrefixVariance

variable {n p : ℕ} {B : Finset (A n)} {w : Babai.Law B} {W : Law (A n)}
  {d e : ℝ} {X : Type*} [Fintype X]

/-- Subtracting the same mean in both factors of a correlation. -/
private lemma subtract_mean (g h : X → ℝ) (m : ℝ)
    (hz : Babai.centered (fun x => g x - m)) (hs : ∑ x, h x = ∑ x, g x) :
    Babai.pairing (fun x => g x - m) (fun x => h x - m) =
      Babai.pairing g h - m * ∑ x, g x := by
  unfold Babai.centered at hz
  unfold Babai.pairing
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, hz, zero_mul, sub_zero]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hs]

variable [MulAction (A n) X]

/-- A surviving centred eigenvector at the preceding degree. -/
theorem eigen_bound
    (prev : ∀ g : X → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    {f : X → ℝ} (hf : Babai.centered f) (hne : f ≠ 0)
    (he : w.act f = (1-e) • f) : d ≤ e := by
  have pos : 0 < Babai.energy f :=
    lt_of_le_of_ne' (Babai.energy_nonneg f) (fun h => hne (Babai.energy_zero h))
  have h := prev f hf
  have eq : Babai.pairing f (w.act f) = (1-e) * Babai.energy f := by
    rw [he, ← Babai.pairing_self]
    simp only [Babai.pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq] at h
  exact (sub_le_sub_iff_left 1).mp ((mul_le_mul_iff_left₀ pos).mp h)

/-- Counting-measure Poincaré inequality on a finite action. -/
theorem variance [Nonempty X]
    (prev : ∀ f : X → ℝ, Babai.centered f →
      Babai.pairing f (w.act f) ≤ (1-d) * Babai.energy f) (g : X → ℝ) :
    d * ((Fintype.card X : ℝ) * Babai.energy g - (∑ i, g i)^2) ≤
      (Fintype.card X : ℝ) * (Babai.energy g - Babai.pairing g (w.act g)) := by
  let m := (Fintype.card X : ℝ)⁻¹ * ∑ i, g i
  let f := fun i => g i - m
  have hp : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card X : ℝ) * m = ∑ i, g i := mul_inv_cancel_left₀ hp _
  have hc : Babai.centered f := by
    rw [Babai.centered, show f = (fun i => g i - m) from rfl, sum_sub_distrib,
        sum_const, nsmul_eq_mul, card_univ, hm, sub_self]
  have ha : w.act f = fun i => w.act g i - m := by
    funext i
    unfold Babai.Law.act f
    rw [w.mean_sub, w.const]
  have en : Babai.energy f = Babai.energy g - m * ∑ i, g i := by
    rw [← Babai.pairing_self, ← Babai.pairing_self]
    exact subtract_mean g g m hc rfl
  have cor : Babai.pairing f (w.act f) = Babai.pairing g (w.act g) - m * ∑ i, g i := by
    rw [ha]
    exact subtract_mean g (w.act g) m hc (w.act_sum g)
  have gap : d * Babai.energy f ≤ Babai.energy f - Babai.pairing f (w.act f) := by
    linarith only [prev f hc]
  rw [en, cor, sub_sub_sub_cancel_right] at gap
  have h := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  rw [mul_left_comm _ d, mul_sub, ← mul_assoc _ m, hm, ← sq] at h
  exact h

/-- Convert the scalar gap to the row norm comparison on ordered prefixes. -/
theorem poincare (same : ∀ f, W.ex f = w.mean f)
    (prev : ∀ f : Tuples n p → ℝ, Babai.centered f →
      Babai.pairing f (w.act f) ≤ (1-d) * Babai.energy f)
    (hp : p ≤ n) {σ : A n → Equiv.Perm (Tuples n p)}
    (hσ : ∀ h z, σ h z = h • z) : RowGap.Poincare W.mass σ d := by
  have : Nonempty (Tuples n p) := ⟨Fin.castLEEmb hp⟩
  intro g
  have h : (∑ i, ∑ a, W.mass a * (g i * g (σ a i))) = Babai.pairing g (w.act g) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← W.ex_eq_sum_mass (fun a => g i * g (σ a i)), W.ex_const_mul, same]
    simp only [Babai.Law.act, hσ]
    rfl
  rw [h]
  exact variance prev g


end Diameter250.Faster.Independent.PrefixVariance
end

/- Sharper/OpenGap.lean -/
/-!
# The opening gap for the resampling walk

In Section 4 take m to be JointWords.forward S μ. The law v selects
a forward word or its inverse with equal probabilities, and w waits
with probability one half. The auxiliary law μ can be asymmetric.
For the opening gap, only its centred operator norm is needed. The
pointwise hypothesis for the later nested-set comparison stays separate.
-/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
open Babai (pairing energy centered pairing_self pairing_sq energy_nonneg)
namespace Diameter250.Faster.Independent.OpenGap

section Actions
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B C : Finset G} {μ : Babai.Law B} {w v : Babai.Law C} {m β : Law G}

private def correlation (f g : X → ℝ) (h : G) : ℝ :=
  ∑ x, f x * g (h • x)

private lemma mean_correlation (μ : Babai.Law B) (f g : X → ℝ) :
    pairing f (μ.act g) = μ.mean (correlation f g) := by
  unfold correlation pairing
  rw [μ.linear_sum univ (fun x h => f x * g (h • x))]
  exact sum_congr rfl fun x _ => (μ.scale (f x) (fun h => g (h • x))).symm

private lemma correlation_inv (f g : X → ℝ) (h : G) :
    correlation f g h⁻¹ = correlation g f h := by
  refine Fintype.sum_equiv (MulAction.toPerm h⁻¹ : Equiv.Perm X) _ _ fun x => ?_
  change f x * g (h⁻¹ • x) = g (h⁻¹ • x) * f (h • h⁻¹ • x)
  rw [smul_inv_smul,mul_comm]

private lemma lazy_formula
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f g : X → ℝ) :
    pairing f (w.act g) =
      (pairing f g + (m.ex (correlation f g) + m.ex (correlation g f))/2)/2 := by
  have iden : correlation f g (1:G) = pairing f g := by
    simp only [correlation,pairing,one_smul]
  have rev : (fun h : G => correlation f g h⁻¹) = correlation g f :=
    funext (correlation_inv f g)
  rw [mean_correlation,hw,hv,iden,rev]

omit [Fintype X] in
/-- This identity holds on every tuple action for the same lazy law. -/
theorem wait
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (f : X → ℝ) (x : X) :
    w.act f x = (f x + v.act f x)/2 := by
  rw [Babai.Law.act,hw,one_smul]
  rfl

/-- Self-adjointness needed both for the tuple spectrum and for the last
conversion from a Rayleigh bound to contraction. -/
theorem adjoint
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f g : X → ℝ) : pairing f (w.act g) = pairing (w.act f) g := by
  have comm (s t : X → ℝ) : pairing s t = pairing t s :=
    sum_congr rfl fun x _ => mul_comm (s x) (t x)
  rw [comm (w.act f) g,lazy_formula hw hv,lazy_formula hw hv,comm g f,
    add_comm (m.ex (correlation g f))]

/-- Left multiplication by a fixed b acts on the test before μ acts.
It preserves the mean and the counting energy exactly. -/
private theorem left_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : μ.Damps X (ρ^2))
    (f : X → ℝ) (hf : centered f) (b : G) :
    μ.mean (fun a => correlation f f (b*a)) ≤ ρ * energy f := by
  let g := fun x => f (b • x)
  have hg : centered g := (Equiv.sum_comp (MulAction.toPerm b) f).trans hf
  have eg : energy g = energy f :=
    Equiv.sum_comp (MulAction.toPerm b) (fun x => f x ^ 2)
  have eq : (fun a => correlation f f (b*a)) = correlation f g := by
    funext a
    simp only [correlation,g,mul_smul]
  rw [eq,← mean_correlation]
  apply le_of_sq_le_sq _ (mul_nonneg hρ (energy_nonneg _))
  apply (pairing_sq f (μ.act g)).trans
  apply (mul_le_mul_of_nonneg_left (hd g hg) (energy_nonneg f)).trans
  rw [eg]
  exact le_of_eq (by ring)

/-- A centred singular norm at most ρ gives lazy Rayleigh gap (1-ρ)/2.
Any law β for the independent left multiplier is allowed. -/
theorem opening_of_damps {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : μ.Damps X (ρ^2))
    (hm : ∀ φ : G → ℝ, m.ex φ = β.ex (fun b => μ.mean fun a => φ (b*a)))
    (hw : ∀ φ : G → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : G → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2)
    (f : X → ℝ) (hf : centered f) :
    pairing f (w.act f) ≤ (1-(1-ρ)/2) * energy f := by
  have bound : m.ex (correlation f f) ≤ ρ * energy f := by
    rw [hm]
    exact β.ex_le_const (left_bound hρ hd f hf)
  rw [lazy_formula hw hv,pairing_self]
  linarith only [bound]

/-- Apply to the second component of Opening.Maximal to compare the
attained gap with any lower bound proved by a Rayleigh inequality. -/
theorem le_gap {δ d : ℝ}
    (bound : ∀ f : X → ℝ, centered f → pairing f (w.act f) ≤ (1-δ) * energy f)
    (attained : ∃ f : X → ℝ, centered f ∧ f ≠ 0 ∧ w.act f = (1-d) • f) :
    δ ≤ d := by
  obtain ⟨f,hf,nz,eig⟩ := attained
  have pos : 0 < energy f :=
    lt_of_le_of_ne (energy_nonneg f) fun hz => nz (Babai.energy_zero hz.symm)
  have eq : pairing f ((1-d) • f) = (1-d) * energy f := by
    rw [pairing,energy,mul_sum]
    exact sum_congr rfl fun x _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
  have h := bound f hf
  rw [eig,eq] at h
  linarith only [(mul_le_mul_iff_left₀ pos).mp h]

end Actions

variable {n : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {R : ℝ} {m : Law (A n)} {w v : Babai.Law (ball S R)}

/-- The same conclusion holds simultaneously at every smaller level,
without extra products of the auxiliary law. -/
theorem opening_below {j k : ℕ} {ε : ℝ}
    (hk : k+2 ≤ n) (hj : j ≤ k) (he : 0 ≤ ε) (mix : μ.Mixes (Tuples n k) ε)
    (hm : ∀ φ : A n → ℝ, m.ex φ =
      (unifOn (ball S (BallSizes.radius n)) ⟨1,one_ball _ _⟩).ex
        (fun b => μ.mean fun a => φ (b*a)))
    (hw : ∀ φ : A n → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : A n → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2) :
    ∀ f : Tuples n j → ℝ, centered f →
      pairing f (w.act f) ≤ (1-(1-ε)/2) * energy f :=
  opening_of_damps he (marginal mix hk hj).damps hm hw hv

/-- Opening input for the induction starting at degree 8000. -/
theorem opening (hn : Room n) (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (hm : ∀ φ : A n → ℝ, m.ex φ =
      (unifOn (ball S (BallSizes.radius n)) ⟨1,one_ball _ _⟩).ex
        (fun b => μ.mean fun a => φ (b*a)))
    (hw : ∀ φ : A n → ℝ, w.mean φ = (φ 1 + v.mean φ)/2)
    (hv : ∀ φ : A n → ℝ, v.mean φ = (m.ex φ + m.ex (fun h => φ h⁻¹))/2) :
    ∀ f : Tuples n 8000 → ℝ, centered f →
      pairing f (w.act f) ≤ (1-1/8) * energy f := by
  have ep : precision n 8000 ≤ 3/4 :=
    (precision_small (by have := hn.size; omega) (by decide)).trans (by norm_num)
  rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
  exact opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4) (mix.weaken ep).damps hm hw hv

end Diameter250.Faster.Independent.OpenGap
end

/- Sharper/LargeBall.lean -/
/-! Section 4, instantiated on ordered tuples in the alternating group.
The only mathematical input besides the volume hypothesis and generation
in of_level is the fixed degree pointwise law. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.LargeBall
open BallSizes JointWords Opening IdentifyRow

variable {n p u : ℕ} {S B C : Finset (A n)} {r δ : ℝ}

theorem make_rows {μ : Babai.Law B} {W : Law (A n)} {w : Babai.Law C}
    (agree : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (dom : ∀ h, (forward S μ).mass h ≤ 4 * W.mass h)
    (hp : p ≤ u) (hu : u < n) {d e : ℝ}
    (prev : Maximal w p d) (curr : Maximal w (p+1) e) :
    BallRows.Rows S μ u p d e := by
  obtain ⟨f,hf,ne,he⟩ := curr.2
  rcases SplitEigen.split W w agree rev prev.1 f hf ne he (by omega) with h |
    ⟨row,nonzero,off,center,coord⟩
  · exact Or.inl h
  let x : Tuples n p → E n := fun z => WithLp.toLp 2 (row z)
  right
  refine ⟨E n, inferInstance, inferInstance, W, act, rot, x, ?_, ?_,
    PrefixVariance.poincare agree prev.1 (by omega) (fun _ _ => rfl), ?_⟩
  · intro z
    ext i
    let ev : E n →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) i
    change ev (∑ h, W.mass h • rot h (x ((act h).symm z))) = ev ((1-e) • x z)
    rw [map_sum,map_smul]
    simp only [map_smul,smul_eq_mul]
    have h := coord z i
    rw [Law.ex_eq_sum_mass] at h
    exact h
  · obtain ⟨z,i,h⟩ := nonzero
    exact ⟨z,fun q => h (congrArg (fun y : E n => y i) q)⟩
  · intro z nz
    obtain ⟨J,left,right,same,kernel⟩ := couple (S:=S) (P:=Exceptional.underlying z) μ
      (by rw [Exceptional.underlying_card]; exact hp) hu.le
    exact identify (T:=BallRows.trans S μ u) (x:=x) off center nz J _ W
      left right same kernel dom

end Diameter250.Faster.Independent.LargeBall
end
