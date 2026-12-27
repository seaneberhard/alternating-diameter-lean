import Reduction.Nested

/-!
The exceptional-prefix step of §4. Take T and H to be NestedTest.actual and
NestedTest.haar. NestedTest.comparison supplies hmean, with δ = Nest.rate.
The ordered and unordered proportions agree exactly. The alternate energy
test controls all row directions simultaneously and saves one power of n.
-/
noncomputable section
open Babai Babai.Alt Babai.Cube Finset Classical
namespace Diameter250.Faster.Independent.Exceptional

variable {n p : ℕ} {δ : ℝ}

def underlying (z : Tuples n p) : Finset (Fin n) := univ.map z

@[simp] theorem underlying_card (z : Tuples n p) : (underlying z).card = p := by
  simp [underlying]

/-- Every p-set has exactly p! orderings, including for p = 0. -/
theorem fibre_card {P : Finset (Fin n)} (hp : P.card = p) :
    (univ.filter (fun z : Tuples n p => underlying z = P)).card = p.factorial := by
  have h : (univ : Finset (Fin p ↪ ↥P)).card = p.factorial := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
        hp, Nat.descFactorial_self]
  rw [← h]
  symm
  refine card_bij (fun z _ => z.trans (Function.Embedding.subtype (· ∈ P))) ?_ ?_ ?_
  · intro z _
    refine mem_filter.mpr ⟨mem_univ _, eq_of_subset_of_card_le ?_ ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (z i).property
    · rw [underlying_card, hp]
  · intro z _ w _ heq
    exact Function.Embedding.ext fun i => Subtype.ext
      (congrArg (fun u : Tuples n p => u i) heq)
  · intro z hz
    have hm (i : Fin p) : z i ∈ P := by
      rw [← (mem_filter.mp hz).2]
      exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
    let w : Fin p ↪ ↥P := ⟨fun i => ⟨z i, hm i⟩,
      fun _ _ h' => z.injective (congrArg Subtype.val h')⟩
    exact ⟨w, mem_univ _, Function.Embedding.ext fun _ => rfl⟩

theorem ordered_avg (p : ℕ) (f : Finset (Fin n) → ℝ) :
    avg univ (fun z : Tuples n p => f (underlying z)) = avg (layer (Fin n) p) f := by
  have hm (z : Tuples n p) (_ : z ∈ univ) : underlying z ∈ layer (Fin n) p :=
    layer_mem.mpr (underlying_card z)
  have he : (∑ z : Tuples n p, f (underlying z)) =
      (p.factorial : ℝ) * ∑ P ∈ layer (Fin n) p, f P := by
    rw [← sum_fiberwise_of_maps_to' hm f, mul_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [sum_const, nsmul_eq_mul, fibre_card (layer_mem.mp hP)]
  have hfac : (p.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne'
  rw [avg, avg, he, card_univ, tuple_card, Nat.descFactorial_eq_factorial_mul_choose,
      layer_size, Fintype.card_fin, Nat.cast_mul, mul_inv, mul_comm (p.factorial : ℝ)⁻¹,
      mul_assoc, inv_mul_cancel_left₀ hfac]

def fraction {α : Type*} (s : Finset α) (E : α → Prop) : ℝ :=
  ((s.filter E).card : ℝ) / s.card

lemma fraction_eq_avg {α : Type*} (s : Finset α) (E : α → Prop) :
    fraction s E = avg s (fun x => if E x then 1 else 0) := by
  rw [avg, sum_boole, fraction, div_eq_inv_mul]

theorem ordered_fraction (p : ℕ) (E : Finset (Fin n) → Prop) :
    fraction univ (fun z : Tuples n p => E (underlying z)) = fraction (layer (Fin n) p) E := by
  rw [fraction_eq_avg, fraction_eq_avg]
  exact ordered_avg p (fun P => if E P then 1 else 0)

abbrev Kernel (n : ℕ) := Finset (Fin n) → Fin n → Fin n → ℝ
variable {T H : Kernel n}

def loss (T H : Kernel n) (P : Finset (Fin n)) : ℝ :=
  ∑ x, ∑ y, |T P x y - H P x y|

lemma loss_nonneg (T H : Kernel n) (P : Finset (Fin n)) : 0 ≤ loss T H P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma entry_le_loss (T H : Kernel n) (P : Finset (Fin n)) (x y : Fin n) :
    |T P x y - H P x y| ≤ loss T H P := by
  let L (i : Fin n) := ∑ j, |T P i j - H P i j|
  have hx : |T P x y - H P x y| ≤ L x :=
    single_le_sum (f := fun j => |T P x j - H P x j|) (fun _ _ => abs_nonneg _) (mem_univ y)
  exact hx.trans (single_le_sum (f := L)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x))

theorem mean_loss
    (hmean : ∀ x y, avg (layer (Fin n) p) (fun P => |T P x y - H P x y|) ≤ δ) :
    avg (layer (Fin n) p) (loss T H) ≤ (n : ℝ)^2 * δ := by
  calc
    _ = ∑ x, ∑ y, avg (layer (Fin n) p) (fun P => |T P x y - H P x y|) := by
      unfold avg loss
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum]
    _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, δ :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => hmean x y
    _ = _ := by rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, sq, mul_assoc]

/-- Simultaneous Markov bound. It is enough to charge each bad prefix
once to the sum of deficits. No independence across pairs is used. -/
theorem markov_union {c : ℝ} (hc : 0 ≤ c) {E : Finset (Fin n) → Prop}
    (hmean : ∀ x y, avg (layer (Fin n) p) (fun P => |T P x y - H P x y|) ≤ δ)
    (charge : ∀ P ∈ layer (Fin n) p, E P → 1 ≤ c * loss T H P) :
    fraction (layer (Fin n) p) E ≤ c * ((n : ℝ)^2 * δ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mean_loss hmean) hc)
  rw [fraction_eq_avg, avg, avg, mul_left_comm c, mul_sum _ _ c]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro P hP
  split
  · exact charge P hP ‹E P›
  · exact mul_nonneg hc (loss_nonneg T H P)

def fails (T : Kernel n) (P : Finset (Fin n)) : Prop :=
  ∃ x ∉ P, ∃ y ∉ P, x ≠ y ∧ T P x y < 1 / (7 * n : ℝ)

/-- Pointwise target 1/(7n) from the Haar minorisation 1/(6n). -/
theorem exceptional_sets (hn : 0 < n)
    (hmean : ∀ x y, avg (layer (Fin n) p) (fun P => |T P x y - H P x y|) ≤ δ)
    (hhaar : ∀ P ∈ layer (Fin n) p, ∀ x ∉ P, ∀ y ∉ P, x ≠ y →
      1 / (6 * n : ℝ) ≤ H P x y) :
    fraction (layer (Fin n) p) (fails T) ≤ 42 * (n : ℝ)^3 * δ := by
  rw [show 42 * (n : ℝ)^3 * δ = 42 * n * ((n : ℝ)^2 * δ) by ring]
  apply markov_union (by positivity) hmean
  rintro P hP ⟨x, hx, y, hy, hxy, hbad⟩
  have ha := (div_le_iff₀ (by positivity : 0 < (6 * n : ℝ))).mp (hhaar P hP x hx y hy hxy)
  have hb := (lt_div_iff₀ (by positivity : 0 < (7 * n : ℝ))).mp hbad
  have he := (neg_le_abs (T P x y - H P x y)).trans (entry_le_loss T H P x y)
  linarith only [ha, hb, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

theorem exceptional_tuples (hn : 0 < n)
    (hmean : ∀ x y, avg (layer (Fin n) p) (fun P => |T P x y - H P x y|) ≤ δ)
    (hhaar : ∀ P ∈ layer (Fin n) p, ∀ x ∉ P, ∀ y ∉ P, x ≠ y →
      1 / (6 * n : ℝ) ≤ H P x y) :
    fraction univ (fun z : Tuples n p => fails T (underlying z)) ≤
      42 * (n : ℝ)^3 * δ := by
  rw [ordered_fraction]
  exact exceptional_sets hn hmean hhaar


private lemma unnormalise {f : Tuples n p → ℝ} {a : ℝ} (hp : p ≤ n)
    (h : avg univ f ≤ a) : (∑ z, f z) ≤ a * Fintype.card (Tuples n p) := by
  have : Nonempty (Tuples n p) := ⟨Fin.castLEEmb hp⟩
  have hpos : 0 < (Fintype.card (Tuples n p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, card_univ, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hpos).mp h

/-- The unnormalised version expected by RowGap.exceptional_step. -/
theorem exceptional_count (hn : 0 < n) (hp : p ≤ n)
    (hmean : ∀ x y, avg (layer (Fin n) p) (fun P => |T P x y - H P x y|) ≤ δ)
    (hhaar : ∀ P ∈ layer (Fin n) p, ∀ x ∉ P, ∀ y ∉ P, x ≠ y →
      1 / (6 * n : ℝ) ≤ H P x y) :
    ((univ.filter (fun z : Tuples n p => fails T (underlying z))).card : ℝ) ≤
      42 * (n : ℝ)^3 * δ * Fintype.card (Tuples n p) := by
  have h := exceptional_tuples hn hmean hhaar
  rw [fraction_eq_avg] at h
  simpa only [sum_boole] using unnormalise hp h

/-! A simultaneous bound for the quadratic form instead of individual entries.
In Angle.minorisation_energy use a = 1/(6n), κ = 2 * loss T H P and
e = entryError T H P. Take the full Cauchy estimate only after clipping
the resulting relative angular shortfall to one. -/

def entryError (T H : Kernel n) (P : Finset (Fin n)) (x y : ↥(Pᶜ)) : ℝ :=
  |T P x.val y.val - H P x.val y.val|

theorem minorisation {P : Finset (Fin n)}
    (hhaar : ∀ x ∉ P, ∀ y ∉ P, x ≠ y → 1 / (6 * n : ℝ) ≤ H P x y)
    (x y : ↥(Pᶜ)) (hne : x ≠ y) :
    1 / (6 * n : ℝ) ≤ T P x.val y.val + entryError T H P x y := by
  have h := hhaar x.val (mem_compl.mp x.property) y.val (mem_compl.mp y.property)
    (fun e => hne (Subtype.ext e))
  unfold entryError
  linarith only [h, neg_le_abs (T P x.val y.val - H P x.val y.val)]

private lemma sum_restrict_le (s : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) : (∑ i : ↥s, f i.val) ≤ ∑ i, f i := by
  change (∑ i ∈ s.attach, f i.val) ≤ _
  rw [sum_attach]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => hf i

theorem incidence (T H : Kernel n) (P : Finset (Fin n)) (x : ↥(Pᶜ)) :
    (∑ y, entryError T H P x y) + (∑ y, entryError T H P y x) ≤ 2 * loss T H P := by
  let e := fun i j => |T P i j - H P i j|
  have row (i : Fin n) : 0 ≤ ∑ j, e i j := sum_nonneg fun _ _ => abs_nonneg _
  have col (j : Fin n) : 0 ≤ ∑ i, e i j := sum_nonneg fun _ _ => abs_nonneg _
  rw [two_mul]
  apply add_le_add
  · apply (sum_restrict_le Pᶜ (e x.val) fun _ => abs_nonneg _).trans
    exact single_le_sum (f := fun i => ∑ j, e i j) (fun i _ => row i) (mem_univ x.val)
  · apply (sum_restrict_le Pᶜ (fun i => e i x.val) fun _ => abs_nonneg _).trans
    rw [loss, sum_comm]
    exact single_le_sum (f := fun j => ∑ i, e i j) (fun j _ => col j) (mem_univ x.val)

def shortfall (T H : Kernel n) (P : Finset (Fin n)) : ℝ :=
  min 1 (24 * loss T H P)

/-- The bound hraw follows from Angle.minorisation_energy and
Angle.defect_of_energy with b = 2, keeping the forward quarter of W. -/
theorem angular_lower {P : Finset (Fin n)} {D : ℝ}
    (hn : 0 < n) (hp : n ≤ 2 * Pᶜ.card) (hD : 0 ≤ D)
    (hraw : 1 / (6 * n : ℝ) * (Pᶜ.card : ℝ) - 2 * loss T H P ≤ 16 * D) :
    1 / 192 * (1 - shortfall T H P) ≤ D := by
  have h : (n : ℝ) ≤ 2 * (Pᶜ.card : ℝ) := by exact_mod_cast hp
  have hratio : (1:ℝ) / 12 ≤ 1 / (6 * n : ℝ) * (Pᶜ.card : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [h]
  unfold shortfall
  rcases le_total 1 (24 * loss T H P) with h' | h'
  · simpa only [min_eq_left h', sub_self, mul_zero] using hD
  · rw [min_eq_right h']
    linarith only [hratio, hraw]

/-- Use directly for hz in RowGap.weighted_step with η = 1/192 and
ε = 24 n² δ. This is uniform in the choice of a centred row direction,
even when that choice depends on the ordered prefix. -/
theorem weighted_bound (hp : p ≤ n)
    (hmean : ∀ x y, avg (layer (Fin n) p) (fun P => |T P x y - H P x y|) ≤ δ) :
    (∑ z : Tuples n p, shortfall T H (underlying z) ^ 2) ≤
      24 * (n : ℝ)^2 * δ * Fintype.card (Tuples n p) := by
  have atom (P : Finset (Fin n)) : shortfall T H P ^ 2 ≤ 24 * loss T H P := by
    have h : 0 ≤ shortfall T H P :=
      le_min zero_le_one (mul_nonneg (by norm_num) (loss_nonneg T H P))
    rw [sq]
    exact (mul_le_of_le_one_right h (min_le_left _ _)).trans (min_le_right _ _)
  apply unnormalise hp
  rw [ordered_avg p (fun P => shortfall T H P ^ 2),
      show 24 * (n : ℝ)^2 * δ = 24 * ((n : ℝ)^2 * δ) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mean_loss hmean) (by norm_num))
  rw [avg, avg, mul_left_comm (24:ℝ), mul_sum _ _ (24:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun P _ => atom P) (by positivity)


end Diameter250.Faster.Independent.Exceptional
end
