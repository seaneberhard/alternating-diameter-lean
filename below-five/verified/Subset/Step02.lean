import Subset.Step01

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/RowGap.lean -/
/-!
## From angular separation to a gap, Section 4 of towards-five

Take I to be the ordered prefixes and E the real Euclidean space indexed by all
letters. Regard each row of the eigenfunction as an element of E by extending by
zero on its prefix. The common scaling from counting to uniform measure cancels.
For each walk atom h, σ h permutes prefixes and U h permutes coordinates of E.
Use the pushforward convention for the eigenfunction equation. In particular,
no change from incoming to outgoing weights needs an extra reversibility claim.

The input Poincare inequality is at the preceding degree. The angular input is
needed only on nonzero rows. In the paper it comes from coupling the forward
quarter of the walk, which gives D ≥ (n-p)/(112 n) ≥ 1/224. The theorem
'exceptional_step' then loses only four times the proportion of bad prefixes.
'weighted_step' also permits a variable angular shortfall of small mean square.
-/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Diameter250.Faster.Independent.RowGap

variable {I H E : Type*} [Fintype I] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def direction (x : E) : E := ‖x‖⁻¹ • x

theorem direction_norm_le (x : E) : ‖direction x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, direction]
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), le_refl]

theorem split_row (x : E) : ‖x‖ • direction x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem direction_inner (x : E) : ⟪x, direction x⟫_ℝ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [direction, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

def angular (μ : H → ℝ) (σ : H → Equiv.Perm I) (U : H → E →ₗᵢ[ℝ] E)
    (x : I → E) (i : I) : ℝ :=
  ∑ h, μ h * (1 - ⟪U h (direction (x i)), direction (x (σ h i))⟫_ℝ)

def Eigen (μ : H → ℝ) (σ : H → Equiv.Perm I) (U : H → E →ₗᵢ[ℝ] E)
    (x : I → E) (l : ℝ) : Prop :=
  ∀ j, (∑ h, μ h • U h (x ((σ h).symm j))) = l • x j

/-- The Dirichlet form in correlation form, after multiplying away denominators. -/
def Poincare (μ : H → ℝ) (σ : H → Equiv.Perm I) (δ : ℝ) : Prop :=
  ∀ g : I → ℝ, δ * ((Fintype.card I : ℝ) * (∑ i, g i ^ 2) - (∑ i, g i) ^ 2) ≤
    (Fintype.card I : ℝ) * ((∑ i, g i ^ 2) - ∑ i, ∑ h, μ h * (g i * g (σ h i)))

variable {μ : H → ℝ} {σ : H → Equiv.Perm I} {U : H → E →ₗᵢ[ℝ] E}
    {x : I → E} {l δ η ε : ℝ}

theorem angular_nonneg (hμ : ∀ h, 0 ≤ μ h) (i : I) : 0 ≤ angular μ σ U x i := by
  apply sum_nonneg
  intro h _
  apply mul_nonneg (hμ h)
  apply sub_nonneg.mpr
  apply (real_inner_le_norm _ _).trans
  rw [(U h).norm_map]
  exact mul_le_one₀ (direction_norm_le _) (norm_nonneg _) (direction_norm_le _)

/-- Test against any vector-valued row function, keeping the outgoing index i. -/
theorem test_eigen (hf : Eigen μ σ U x l) (y : I → E) :
    (∑ i, ∑ h, μ h * ⟪U h (x i), y (σ h i)⟫_ℝ) =
    l * ∑ i, ⟪x i, y i⟫_ℝ := by
  calc
    _ = ∑ j, ∑ h, μ h * ⟪U h (x ((σ h).symm j)), y j⟫_ℝ := by
      rw [sum_comm, sum_comm (s := (univ : Finset I)) (t := (univ : Finset H))]
      refine sum_congr rfl fun h _ => ?_
      simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp (σ h)
        (fun j => μ h * ⟪U h (x ((σ h).symm j)), y j⟫_ℝ)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← real_inner_smul_left (x j) (y j) l, ← hf j, sum_inner]
      simp only [real_inner_smul_left]

/-- The linear row weights are essential for handling concentrated eigenfunctions. -/
theorem angular_identity (hm : ∑ h, μ h = 1) (hf : Eigen μ σ U x l) :
    (∑ i, ‖x i‖ * angular μ σ U x i) = (1-l) * ∑ i, ‖x i‖ := by
  have htest := test_eigen hf (fun i => direction (x i))
  simp only [direction_inner] at htest
  rw [sub_mul, one_mul, ← htest, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hterm (h : H) :
      ‖x i‖ * (μ h * (1 - ⟪U h (direction (x i)), direction (x (σ h i))⟫_ℝ)) =
      μ h * ‖x i‖ - μ h * ⟪U h (x i), direction (x (σ h i))⟫_ℝ := by
    have hw : ‖x i‖ * ⟪U h (direction (x i)), direction (x (σ h i))⟫_ℝ =
        ⟪U h (x i), direction (x (σ h i))⟫_ℝ := by
      rw [← real_inner_smul_left, ← (U h).map_smul, split_row]
    rw [← hw]
    ring
  simp only [angular, mul_sum, hterm, sum_sub_distrib, ← sum_mul, hm, one_mul]

/-- Taking row norms only lowers the Dirichlet form, by Cauchy on each edge. -/
theorem norm_comparison (hμ : ∀ h, 0 ≤ μ h) (hf : Eigen μ σ U x l) :
    ((∑ i, ‖x i‖ ^ 2) - ∑ i, ∑ h, μ h * (‖x i‖ * ‖x (σ h i)‖)) ≤
      (1-l) * ∑ i, ‖x i‖ ^ 2 := by
  have htest := test_eigen hf x
  simp only [real_inner_self_eq_norm_sq] at htest
  rw [sub_mul, one_mul, ← htest]
  apply sub_le_sub_left
  refine sum_le_sum fun i _ => sum_le_sum fun h _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hμ h)
  simpa only [(U h).norm_map] using real_inner_le_norm (U h (x i)) (x (σ h i))

/-- Cauchy for soft exceptions. Here z can be an indicator, or any relative
shortfall for the angular estimate. No lower bound on individual row norms. -/
theorem mean_control {g d z : I → ℝ} (hg : ∀ i, 0 ≤ g i) (hη : 0 < η)
    (hs : 1-l ≤ η/2) (hid : (∑ i, g i * d i) = (1-l) * ∑ i, g i)
    (hd : ∀ i, g i ≠ 0 → η * (1-z i) ≤ d i)
    (hz : (∑ i, z i ^ 2) ≤ ε * (Fintype.card I : ℝ)) :
    (∑ i, g i) ^ 2 ≤ 4 * ε * ((Fintype.card I : ℝ) * ∑ i, g i ^ 2) := by
  have hg' : 0 ≤ ∑ i, g i := sum_nonneg fun i _ => hg i
  have lower : η * ((∑ i, g i) - ∑ i, g i * z i) ≤ ∑ i, g i * d i := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : g i = 0
    · simp [h]
    linarith only [mul_le_mul_of_nonneg_left (hd i h) (hg i)]
  have bound : (∑ i, g i) ≤ 2 * ∑ i, g i * z i := by
    apply (mul_le_mul_iff_right₀ hη).mp
    linarith only [lower, hid, mul_le_mul_of_nonneg_right hs hg']
  have hsq : 0 ≤ ∑ i, g i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [pow_le_pow_left₀ hg' bound 2, sum_mul_sq_le_sq_mul_sq univ g z,
    mul_le_mul_of_nonneg_left hz hsq]

/-- Parameterized angular estimate, valid even if the walk is asymmetric, for
every real eigenpair in the pushforward convention. -/
theorem weighted_step {z : I → ℝ} (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ) (hη : 0 < η)
    (ha : ∀ i, x i ≠ 0 → η * (1-z i) ≤ angular μ σ U x i)
    (hz : (∑ i, z i ^ 2) ≤ ε * (Fintype.card I : ℝ)) :
    min (η/2) ((1-4*ε)*δ) ≤ 1-l := by
  rcases le_total (η/2) (1-l) with h | h
  · exact (min_le_left _ _).trans h
  apply (min_le_right _ _).trans
  have hh := mean_control (g := fun i => ‖x i‖) (fun _ => norm_nonneg _) hη h
    (angular_identity hm hf) (fun i hi => ha i (norm_ne_zero_iff.mp hi)) hz
  obtain ⟨i, hi⟩ := hx
  have hI : 0 < (Fintype.card I : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hQ : 0 < ∑ j, ‖x j‖ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩
  apply (mul_le_mul_iff_left₀ (mul_pos hI hQ)).mp
  linarith only [mul_le_mul_of_nonneg_left hh hδ, hp (fun j => ‖x j‖),
    mul_le_mul_of_nonneg_left (norm_comparison hμ hf) hI.le]

/-- Section 4, with the exact exceptional fraction loss. -/
theorem exceptional_step (bad : Finset I) (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ)
    (ha : ∀ i, i ∉ bad → x i ≠ 0 → 1/224 ≤ angular μ σ U x i)
    (hb : (bad.card : ℝ) ≤ ε * (Fintype.card I : ℝ)) :
    min (1/448) ((1-4*ε)*δ) ≤ 1-l := by
  classical
  rw [show (1:ℝ)/448 = 1/224/2 by norm_num]
  refine weighted_step (z := fun i => if i ∈ bad then 1 else 0) hμ hm hf hx hδ hp
    (by norm_num) ?_ ?_
  · intro i hi
    by_cases e : i ∈ bad
    · simpa only [if_pos e, sub_self, mul_zero] using
        (angular_nonneg (σ := σ) (U := U) (x := x) hμ i)
    simpa only [if_neg e, sub_zero, mul_one] using ha i e hi
  · have eq : (∑ i, (if i ∈ bad then (1:ℝ) else 0) ^ 2) = bad.card := by
      simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp
    exact eq.trans_le hb

/-- Absolute angular errors can be clipped before Cauchy. This avoids requiring
a uniform estimate or a separate Markov threshold at each pair of letters. -/
theorem mean_step {b : I → ℝ} (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ) (hη : 0 < η)
    (ha : ∀ i, x i ≠ 0 → η * (1-b i) ≤ angular μ σ U x i)
    (hb : ∀ i, 0 ≤ b i) (hs : (∑ i, b i) ≤ ε * (Fintype.card I : ℝ)) :
    min (η/2) ((1-4*ε)*δ) ≤ 1-l := by
  refine weighted_step (z := fun i => min (b i) 1) hμ hm hf hx hδ hp hη ?_ ?_
  · intro i hi
    rcases le_total (b i) 1 with he | he
    · rw [min_eq_left he]
      exact ha i hi
    rw [min_eq_right he, sub_self, mul_zero]
    exact angular_nonneg hμ i
  apply le_trans _ hs
  refine sum_le_sum fun i _ => ?_
  have h0 := le_min (hb i) zero_le_one
  calc
    _ = min (b i) 1 * min (b i) 1 := sq _
    _ ≤ min (b i) 1 * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) h0
    _ ≤ b i := by rw [mul_one]; exact min_le_left _ _

/-- With off-diagonal reference probability 1/(6n), at least n/2 letters in
the complement, and endpoint factor 8, the incidence bound of Angle gives
1/12 - κ ≤ 16 D. Take ν to bound the mean total positive entry deficit.
Twice the sum of all deficits bounds the incidence of any one letter.
If the mean error per pair is r we can therefore take ν = n² r. -/
theorem incidence_step {κ : I → ℝ} {ν : ℝ} (hμ : ∀ h, 0 ≤ μ h) (hm : ∑ h, μ h = 1)
    (hf : Eigen μ σ U x l) (hx : ∃ i, x i ≠ 0) (hδ : 0 ≤ δ)
    (hp : Poincare μ σ δ)
    (ha : ∀ i, x i ≠ 0 → 1/12 - κ i ≤ 16 * angular μ σ U x i)
    (hk : ∀ i, 0 ≤ κ i) (hs : (∑ i, κ i) ≤ 2 * ν * (Fintype.card I : ℝ)) :
    min (1/384) ((1-96*ν)*δ) ≤ 1-l := by
  rw [show (1:ℝ)/384 = 1/192/2 by norm_num, show 96*ν = 4*(24*ν) by ring]
  refine mean_step (b := fun i => 12 * κ i) hμ hm hf hx hδ hp (by norm_num) ?_
    (fun i => mul_nonneg (by norm_num) (hk i)) ?_
  · intro i hi
    linarith only [ha i hi]
  rw [← mul_sum]
  linarith only [hs]


end Diameter250.Faster.Independent.RowGap
end

/- Sharper/Exceptional.lean -/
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

/- Sharper/NestedTest.lean -/
/-!
The resampling step of the large ball proof. Take K U to be the joint
law of the pair (b,b') resampled over U, and g (b,b') = (b'⁻¹ b).val.
For this choice the test is definitionally RandomPrefix.arrow, and
Exceptional.exceptional_tuples can use comparison directly. Only the
two fixed images v x and v y are queried after the set U has been given.
No independence of the resampled pair from U is required.
-/
noncomputable section
set_option maxHeartbeats 240000
open Babai.Alt Babai.Cube Finset Real
namespace Diameter250.Faster.Independent.NestedTest

variable {n k p u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {I : Type*} (K : Finset (Fin n) → Law I) (g : I → Sym n)

/-- Conditional probability for the conjugated relative word. -/
def test (x y : Fin n) (U : Finset (Fin n)) (v : Sym n) : ℝ :=
  (K U).pr (fun i => (v⁻¹ * g i * v) x = y)

lemma test_eq (x y : Fin n) (U : Finset (Fin n)) (v : Sym n) :
    test K g x y U v = (K U).pr (fun i => g i (v x) = v y) :=
  Law.pr_congr _ (fun _ => v.symm_apply_eq)

lemma queries (x y : Fin n) (U : Finset (Fin n)) :
    Queries {x,y} (test K g x y U) := by
  intro v w hv
  rw [test_eq,test_eq,hv x (by simp),hv y (by simp)]

/-- The preimage under b' disappears when testing one arrow of the pair.
Use K U = Resample.joint (unifOn B hB) (Resample.restrict Subtype.val U). -/
lemma resample_eq (κ : Finset (Fin n) → Law (A n × A n))
    (x y : Fin n) (U : Finset (Fin n)) (v : Sym n) :
    test κ (fun t => t.2.val⁻¹ * t.1.val) x y U v =
      (κ U).pr (fun t => t.1.val (v x) = t.2.val (v y)) := by
  rw [test_eq]
  exact Law.pr_congr _ (fun t => t.2.val.symm_apply_eq)

def actual (μ : Babai.Law B) (u : ℕ) (P : Finset (Fin n)) (x y : Fin n) : ℝ :=
  avg (above u P) (fun D => μ.mean fun v => test K g x y (Nest.rename v.val D) v.val)

def haar (u : ℕ) (P : Finset (Fin n)) (x y : Fin n) : ℝ :=
  avg (above u P) (fun D => (randomPerm n).mean fun v => test K g x y (Nest.rename v D) v)

/-- A single fixed pair costs two queries, hence degree k - 1 is available. -/
theorem comparison (r : Nest.Range n k p u (k-1))
    (mix : μ.Mixes (Tuples n k) (precision n k)) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      Nest.rate n k p u (k-1) := by
  have card : ({x,y} : Finset (Fin n)).card ≤ 2 := card_le_two
  have size (U : Finset (Fin n)) (v : Sym n) : |test K g x y U v| ≤ (n:ℝ) := by
    rw [test,abs_of_nonneg ((K U).pr_nonneg _)]
    exact ((K U).pr_le_one _).trans (Nat.one_le_cast.mpr (by have := r.large; omega))
  have bound := Nest.larger r mix (by omega : k-1 ≤ k+1-({x,y} : Finset (Fin n)).card)
    (queries K g x y) size
  simpa only [avg,actual,haar,Nest.discrepancy,sum_sub_distrib,mul_sub] using bound

/-- The rate calculation with variable degree, target exponent and
separation between the prefix and resampling exponents. -/
theorem rate_bound {a σ : ℝ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-σ))
    (low : a + 4 ≤ 9*(k:ℝ)) (high : 2*(a+5) ≤ σ*((k:ℝ)-1)) :
    Nest.rate n k p u (k-1) ≤ 2*(n:ℝ)^(-a) := by
  have hn1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hk1 : 1 ≤ k := by omega
  rw [Nest.rate,mul_add,two_mul]
  apply add_le_add
  · rw [precision,← rpow_natCast,← rpow_natCast,← rpow_natCast,
      ← rpow_neg np.le,← rpow_add np,← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith only [low]
  · apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt ratio) (k-1))
      (by positivity : 0 ≤ (n:ℝ)^5)).trans
    rw [sqrt_eq_rpow,← rpow_mul np.le,← rpow_mul_natCast np.le,← rpow_natCast,
      ← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith only [high]


/-- The parameters used in the large-ball proof. -/
theorem large_ball (r : Nest.Range n 8000 p u 7999)
    (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(1/100:ℝ))) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      2*(n:ℝ)^(-(34:ℝ)) := by
  exact (comparison K g (k:=8000) r mix x y).trans
    (rate_bound (k:=8000) (by have := r.large; omega) (by norm_num) ratio
      (by norm_num) (by norm_num))

/-- For u ≥ n^(a+1/400), p ≤ n^a, multiplying by the Markov and union
factor 42 n³ gives 84/n per level, summable through o(n) levels. This
reduces u in the nested transition only, not in the grid argument. -/
theorem smaller_u {a : ℝ} (r : Nest.Range n 8000 p u 7999)
    (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (hp : (p:ℝ) ≤ (n:ℝ)^a) (hu : (n:ℝ)^(a+1/400) ≤ (u:ℝ)) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      2*(n:ℝ)^(-(4:ℝ)) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := r.large; omega)
  have ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(1/400:ℝ)) := by
    apply (div_le_div₀ (by positivity) hp (by positivity) hu).trans
    rw [← rpow_sub np,show a-(a+1/400) = -(1/400:ℝ) by ring]
  exact (comparison K g (k:=8000) r mix x y).trans
    (rate_bound (k:=8000) (by have := r.large; omega) (by norm_num) ratio
      (by norm_num) (by norm_num))


/-- Using the unit bound of the test before Nest.cost removes three
powers of n from the high-degree term and allows arbitrary precision ε. -/
theorem comparison_penalty {ε : ℝ} (r : Nest.Range n k p u (k-1)) (he : 0 ≤ ε)
    (mix : μ.Mixes (Tuples n k) ε) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      penalty n p u (k-1) (ε*(2*1)) (2*1) := by
  have card : ({x,y} : Finset (Fin n)).card ≤ 2 := card_le_two
  have size (U : Finset (Fin n)) (v : Sym n) : |test K g x y U v| ≤ 1 := by
    rw [test,abs_of_nonneg ((K U).pr_nonneg _)]
    exact (K U).pr_le_one _
  have low := Nest.low_queries mix r.hk (r.pos.trans r.ab) r.bn he
    (by omega : k-1 ≤ k+1-({x,y} : Finset (Fin n)).card) r.degree (queries K g x y) size
  have bound := down_average r.pos r.ab (by rw [Fintype.card_fin]; exact r.bn)
    (Nest.magnitude μ size) (by positivity) low
  rw [Fintype.card_fin] at bound
  simpa only [avg,actual,haar,Nest.discrepancy,sum_sub_distrib,mul_sub] using bound

theorem tight_rate {a σ ε : ℝ} (hn : 1 ≤ n) (hk : 2 ≤ k) (he : 0 ≤ ε)
    (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-σ)) (low : ε ≤ (n:ℝ)^(-((k:ℝ)+a+2)))
    (high : 2*(a+2) ≤ σ*((k:ℝ)-1)) :
    penalty n p u (k-1) (ε*(2*1)) (2*1) ≤ 24*(n:ℝ)^(-a) := by
  have hn1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hk1 : 1 ≤ k := by omega
  have low' : (n:ℝ)^3 * ((n:ℝ)^(k-1)*ε) ≤ (n:ℝ)^(-a) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low
      (by positivity : 0 ≤ (n:ℝ)^(k-1))) (by positivity : 0 ≤ (n:ℝ)^3)).trans
    rw [← rpow_natCast,← rpow_natCast,← rpow_add np,← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith
  have high' : (n:ℝ)^2 * (√((p:ℝ)/u))^(k-1) ≤ (n:ℝ)^(-a) := by
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt ratio) (k-1))
      (by positivity : 0 ≤ (n:ℝ)^2)).trans
    rw [sqrt_eq_rpow,← rpow_mul np.le,← rpow_mul_natCast np.le,← rpow_natCast,
      ← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith only [high]
  have up : (n:ℝ)+1 ≤ 2*n := by linarith
  unfold penalty
  calc
    _ ≤ (2*(n:ℝ))^2 * (ε*(2*1) * (2*n*(n:ℝ)^(k-1)) + (√((p:ℝ)/u))^(k-1)*(2*1)) := by
      gcongr <;> exact up
    _ ≤ _ := by linarith only [low',high']

/-- With the weighted exceptional estimate, an exponent gap of 1/799
already gives a summable loss at degree 8000 for sublinear levels. -/
theorem tighter_u {ε : ℝ} (r : Nest.Range n 8000 p u 7999)
    (mix : μ.Mixes (Tuples n 8000) ε) (he : 0 ≤ ε)
    (hε : ε ≤ (n:ℝ)^(-(8005:ℝ))) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(1/799:ℝ)))
    (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      24*(n:ℝ)^(-(3:ℝ)) := by
  apply (comparison_penalty K g (k:=8000) r he mix x y).trans
  exact tight_rate (k:=8000) (by have := r.large; omega) (by norm_num)
    he ratio (by rw [show (↑(8000:ℕ):ℝ)+3+2 = 8005 by norm_num]; exact hε) (by norm_num)


end Diameter250.Faster.Independent.NestedTest
end

/- Sharper/RandomPrefix.lean -/
/-!
Haar step of the large-ball prefix argument. At each U choose an arbitrary
conditional law K U, with readout g. Sample the entire table once using
Law.pi. Only the entry at U = vD is inspected. This makes Arrows.invariant
applicable without making the conditional law independent of vD.

In the application the coins are the pair (b,b') from resampling over U,
and g (b,b') = b'⁻¹ b. The expected displacement may be averaged over
the sets U. In particular the exact arrow formula also works for a
restricted set of words with few occupied restrictions on average.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Babai.Alt.Nest
namespace Diameter250.Faster.Independent.RandomPrefix

variable {n u : ℕ} {P : Finset (Fin n)} {x y : Fin n}
  {I : Type*} {T : Finset I} {μ : Babai.Law T} {Y : I → Babai.Alt.Sym n}

/-- The exact off-diagonal probability uses ordered distinct pairs in the
complement. There is no lower bound on the support of an individual word. -/
theorem exact_mass (c : SymmetricOff P μ Y) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (fix : ∀ i ∈ T, ∀ a ∈ P, Y i a = a) :
    μ.mean (fun i => ((Y i).support.card : ℝ)) =
    (Pᶜ.card : ℝ) * (((Pᶜ.card - 1 : ℕ) : ℝ) * μ.prob (fun i => Y i x = y)) := by
  classical
  let q := μ.prob (fun i => Y i x = y)
  have eq (z w : Fin n) :
      μ.prob (fun i => z ≠ w ∧ Y i z = w) =
      if z ∈ Pᶜ then (if w ∈ Pᶜ.erase z then q else 0) else 0 := by
    by_cases h : z ∈ Pᶜ ∧ w ∈ Pᶜ.erase z
    · rw [ite_eq_left h.1, ite_eq_left h.2]
      obtain ⟨hw,hc⟩ := mem_erase.mp h.2
      refine Eq.trans ?_ (c.arrows (mem_compl.mp h.1) (mem_compl.mp hc) hw.symm hx hy hne)
      exact μ.prob_congr fun _ _ => ⟨And.right,fun e => ⟨hw.symm,e⟩⟩
    have no (i) (hi : i ∈ T) : ¬(z ≠ w ∧ Y i z = w) := by
      rintro ⟨ne,e⟩
      apply h
      exact ⟨mem_compl.mpr (fun hz => ne ((fix i hi _ hz).symm.trans e)),
        mem_erase.mpr ⟨ne.symm,mem_compl.mpr (fun hw =>
          ne ((Y i).injective (e.trans (fix i hi _ hw).symm)))⟩⟩
    have zero : μ.prob (fun i => z ≠ w ∧ Y i z = w) = 0 :=
      (μ.congr (f := fun i => Babai.bit (z ≠ w ∧ Y i z = w)) (g := fun _ => 0)
        fun i hi => Babai.bit_no (no i hi)).trans (μ.const 0)
    by_cases hz : z ∈ Pᶜ
    · rw [zero,ite_eq_left hz,ite_eq_right (fun hw => h ⟨hz,hw⟩)]
    rw [zero,ite_eq_right hz]
  have row (z : Fin n) :
      (∑ w, μ.prob (fun i => z ≠ w ∧ Y i z = w)) =
        if z ∈ Pᶜ then ((Pᶜ.card - 1 : ℕ) : ℝ) * q else 0 := by
    simp_rw [eq]
    by_cases hz : z ∈ Pᶜ
    · simp only [ite_eq_left hz, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        nsmul_eq_mul, card_erase_of_mem hz]
    simp [hz]
  simp_rw [← moved_sum, μ.linear_sum]
  change (∑ z, ∑ w, μ.prob (fun i => z ≠ w ∧ Y i z = w)) = _
  simp only [row, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, q]

/-- Present a finite distribution from Shared as a positive linear mean in Reduction. -/
def asMean (π : Law I) : Babai.Law π.support where
  mean :=
    { toFun := π.ex
      map_add' := fun f g => π.ex_add f g
      map_smul' := fun c f => π.ex_const_mul c f }
  cap _ _ h := π.ex_le_const_support h

variable (K : Finset (Fin n) → Law I) (g : I → A n)

def disp (U : Finset (Fin n)) : ℝ :=
  (K U).ex fun i => ((g i).val.support.card : ℝ)

def arrow (x y : Fin n) (U : Finset (Fin n)) (v : Babai.Alt.Sym n) : ℝ :=
  (K U).pr fun i => (v⁻¹ * (g i).val * v) x = y

def haar (u : ℕ) (P : Finset (Fin n)) (x y : Fin n) : ℝ :=
  avg (above u P) fun D => (randomPerm n).mean fun v => arrow K g x y (rename v D) v

def meanDisp (u : ℕ) (P : Finset (Fin n)) : ℝ :=
  avg (above u P) fun D => (randomPerm n).mean fun v => disp K g (rename v D)

/-- The same conditional kernel is used for every prefix. In particular the
two fixed queries suffice when comparing the Haar and short-word means. -/
lemma queries (x y : Fin n) (U : Finset (Fin n)) : Queries {x,y} (arrow K g x y U) := by
  intro v w h
  apply Law.pr_congr
  intro i
  change v.symm ((g i).val (v x)) = y ↔ w.symm ((g i).val (w x)) = y
  rw [v.symm_apply_eq,w.symm_apply_eq,h x (by simp),h y (by simp)]

theorem haar_exact (a : (above u P).Nonempty)
    (fix : ∀ U : Finset (Fin n), U.card = u → ∀ i ∈ (K U).support, ∀ z ∈ U, (g i).val z = z)
    (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y) :
    meanDisp K g u P = (Pᶜ.card : ℝ) * (((Pᶜ.card - 1 : ℕ) : ℝ) * haar K g u P x y) := by
  let ν := (Babai.Law.uniform a).independent (randomPerm n)
  let π := asMean (Law.pi K)
  let Y (p : (Finset (Fin n) × Babai.Alt.Sym n) × (Finset (Fin n) → I)) :=
    Arrows.readout (g ∘ p.2) p.1.1 p.1.2
  have c : SymmetricOff P (ν.independent π) Y := by
    intro v hv f
    change ν.mean (fun t => π.mean (fun i => f (v * Y (t,i) * v⁻¹))) =
      ν.mean (fun t => π.mean (fun i => f (Y (t,i))))
    rw [ν.swap π (fun t i => f (v * Y (t,i) * v⁻¹)),ν.swap π (fun t i => f (Y (t,i)))]
    exact π.congr fun i _ => Arrows.invariant a (g ∘ i) v hv f
  have ff (p : (Finset (Fin n) × Babai.Alt.Sym n) × (Finset (Fin n) → I))
      (hp : p ∈ (above u P ×ˢ univ) ×ˢ (Law.pi K).support)
      (z : Fin n) (hz : z ∈ P) : Y p z = z := by
    obtain ⟨ht,hi⟩ := mem_product.mp hp
    obtain ⟨hc,hs⟩ := above_mem.mp (mem_product.mp ht).1
    change Arrows.readout (g ∘ p.2) p.1.1 p.1.2 z = z
    apply Arrows.readout_apply.mpr
    exact fix _ ((renamed_card p.1.2 _).trans hc) _ ((Law.mem_support_pi (μ := K)).mp hi (rename p.1.2 p.1.1))
      _ ((renamed_mem _ _ _).mpr (hs hz))
  have dd : (ν.independent π).mean (fun i => ((Y i).support.card : ℝ)) =
      meanDisp K g u P := by
    change ν.mean (fun t => π.mean (fun i => ((Y (t,i)).support.card : ℝ))) =
      ν.mean (fun t => disp K g (rename t.2 t.1))
    apply ν.congr
    rintro ⟨D,v⟩ _
    refine Eq.trans ?_ (Law.ex_pi_apply K (rename v D) (fun i => ((g i).val.support.card : ℝ)))
    apply π.congr
    intro i _
    have e := Equiv.Perm.support_conj (τ := (g (i (rename v D))).val) (σ := v⁻¹)
    rw [inv_inv] at e
    change ((v⁻¹ * (g (i (rename v D))).val * v).support.card : ℝ) = _
    rw [e,card_map]
  have pp : (ν.independent π).prob (fun i => Y i x = y) = haar K g u P x y := by
    change ν.mean (fun t => π.prob (fun i => Y (t,i) x = y)) =
      ν.mean (fun t => arrow K g x y (rename t.2 t.1) t.2)
    apply ν.congr
    rintro ⟨D,v⟩ _
    exact Law.pr_pi_apply K (rename v D) (fun i => (v⁻¹ * (g i).val * v) x = y)
  rw [← dd, ← pp]
  exact exact_mass c hx hy hne ff

/-- The kernel argument of NestedTest.comparison. With this choice its
Haar observable agrees definitionally with haar above. -/
def kernel (U : Finset (Fin n)) : Babai.Law (univ : Finset (Babai.Alt.Sym n)) :=
  (asMean ((K U).map (fun i => (g i).val))).enlarge (subset_univ _)

theorem arrow_kernel (x y : Fin n) (U : Finset (Fin n)) (v : Babai.Alt.Sym n) :
    arrow K g x y U v = (kernel K g U).prob (fun h => (v⁻¹ * h * v) x = y) := rfl

lemma meanDisp_eq (a : (above u P).Nonempty) :
    meanDisp K g u P = avg (layer (Fin n) u) (disp K g) := by
  rw [meanDisp,as_law a]
  refine Eq.trans ?_ ((Babai.Law.uniform a).const _)
  apply Babai.Law.congr
  intro D hD
  rw [rename_mean,(above_mem.mp hD).1]

/-- A single averaged displacement estimate suffices for all prefixes.
Here neither pointwise movement nor a minimum size of the fibres is assumed. -/
theorem haar_lower (a : (above u P).Nonempty)
    (fix : ∀ U : Finset (Fin n), U.card = u → ∀ i ∈ (K U).support, ∀ z ∈ U, (g i).val z = z)
    (moves : (n : ℝ)/6 ≤ avg (layer (Fin n) u) (disp K g))
    (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y) :
    1 / (6 * (n : ℝ)) ≤ haar K g u P x y := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos x)
  have hq : 0 ≤ haar K g u P x y := by
    rw [haar, as_law a]
    apply Babai.Law.lower
    intro D _
    apply Babai.Law.lower
    intro v _
    exact (K _).pr_nonneg _
  have hc : Pᶜ.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ Pᶜ
  have c1 : (Pᶜ.card : ℝ) ≤ n := Nat.cast_le.mpr hc
  have c2 : ((Pᶜ.card - 1 : ℕ) : ℝ) ≤ n :=
    Nat.cast_le.mpr ((Nat.sub_le _ _).trans hc)
  rw [← meanDisp_eq K g a, haar_exact K g a fix hx hy hne] at moves
  have bound : (n : ℝ)/6 ≤ n * (n * haar K g u P x y) := by
    apply moves.trans
    exact mul_le_mul c1 (mul_le_mul_of_nonneg_right c2 hq) (by positivity) hn.le
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [bound]

section Resampled
variable {L : Finset (Fin n) → Law (A n × A n)}

/-- Relative word of a resampled pair. -/
def relative (p : A n × A n) : A n := p.2⁻¹ * p.1

/-- For a uniform word ball, use Resample.on_letters to discharge the
agreement and diagonal premises, and the small-support exit for movement.
The averaged diagonal premise can alternatively use Resample.diagonal_exact
with actual occupied restrictions, without a lower bound on ball size. -/
theorem resampled_lower (a : (above u P).Nonempty)
    (agree : ∀ U : Finset (Fin n), U.card = u → ∀ p ∈ (L U).support, ∀ z ∈ U,
      p.1.val z = p.2.val z)
    (big : ∀ U : Finset (Fin n), U.card = u → ∀ p ∈ (L U).support, p.1 ≠ p.2 →
      n ≤ 5 * (relative p).val.support.card)
    (diag : avg (layer (Fin n) u) (fun U => (L U).pr (fun p => p.1 = p.2)) ≤ 1/6)
    (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y) :
    1 / (6 * (n : ℝ)) ≤ haar L relative u P x y := by
  refine haar_lower L relative a ?_ ?_ hx hy hne
  · intro U hu p hp z hz
    change p.2.val.symm (p.1.val z) = z
    rw [agree U hu p hp z hz,Equiv.symm_apply_apply]
  · obtain ⟨D,hD⟩ := a
    have b : (layer (Fin n) u).Nonempty := ⟨D,layer_mem.mpr (above_mem.mp hD).1⟩
    let ν := Babai.Law.uniform b
    have low : ν.mean (fun U => (n : ℝ)/5 * (1 - (L U).pr (fun p => p.1 = p.2))) ≤
        ν.mean (disp L relative) := by
      apply ν.mono
      intro U hu
      rw [← Law.pr_not]
      change (n : ℝ)/5 * (L U).ex (fun p => Babai.bit (p.1 ≠ p.2)) ≤ _
      rw [← Law.ex_const_mul, disp]
      apply Law.ex_mono_support
      intro p hp
      by_cases he : p.1 = p.2
      · rw [Babai.bit_no (not_not.mpr he), mul_zero]
        exact Nat.cast_nonneg _
      rw [Babai.bit_yes he,mul_one,div_le_iff₀ (by norm_num : (0:ℝ)<5), mul_comm]
      exact_mod_cast big U (layer_mem.mp hu) p hp he
    rw [ν.scale,ν.mean_sub,ν.const] at low
    rw [as_law b] at diag
    apply le_trans _ low
    linarith only [mul_le_mul_of_nonneg_left diag (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Restricted alternative. A subset B of the short ball may have only d
possible images of each letter. For the uniform law on B, the exact diagonal
formula in Resample then gives the preceding premise when 6*d^u ≤ #B.
This does not assert that such a subset always exists. -/
theorem restricted_count {d : ℕ} {B : Finset (A n)}
    (width : ∀ x : Fin n, (B.image (fun b => b.val x)).card ≤ d)
    (U : Finset (Fin n)) (R : A n → (↥U ↪ Fin n))
    (restriction : ∀ b ∈ B, ∀ i : U, R b i = b.val i) :
    (B.image R).card ≤ d ^ U.card := by
  classical
  let S (i : U) := B.image (fun b => b.val i)
  have h : (B.image R).card ≤ (Fintype.piFinset S).card := by
    refine card_le_card_of_injOn (fun f : ↥U ↪ Fin n => (fun i => f i)) ?_ ?_
    · intro f hf
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
      exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨b,hb,(restriction b hb i).symm⟩
    · intro f _ g _ he
      exact Function.Embedding.ext fun i => congrFun he i
  rw [Fintype.card_piFinset] at h
  calc
    _ ≤ ∏ i : U, (S i).card := h
    _ ≤ ∏ _i : U, d := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => width i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_coe]

end Resampled
end Diameter250.Faster.Independent.RandomPrefix
end

/- Sharper/Angle.lean -/
/-!
Good prefixes in "From a fixed degree to the collision test".

For one fixed prefix P take X to be its complement. Divide each row direction
by √|X| to use counting norms, leaving every normalised inner product unchanged.
For the draw h let t h x be the scaled target direction at hP, evaluated at hx.
In a joint draw o = (v,D,b,b'), put L o = bv and R o = b'v. The restriction
σ o of (R o)⁻¹ (L o) to X is a permutation. The equality of the two image
prefixes gives exactly the common-target identity below. Zero target rows are
allowed. The proof only needs a bound on the sum of the two marginal measures
and a bound on the energy of this particular direction. The incidence estimate
also permits some missing off-diagonal transitions at every source and target.
-/

noncomputable section
open Finset

namespace Diameter250.Faster.Independent.Angle

variable {X H Ω : Type*} [Fintype X] [Fintype H] [Fintype Ω]

def defect (w t : X → ℝ) : ℝ := 1 - ∑ x, w x * t x

theorem distance_le (w t : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (ht : ∑ x, t x ^ 2 ≤ 1) :
    ∑ x, (w x - t x)^2 ≤ 2 * defect w t := by
  calc
    _ = (∑ x, w x ^ 2) + (∑ x, t x ^ 2) - 2 * ∑ x, w x * t x := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := by unfold defect; linarith only [hw, ht]

theorem defect_nonneg (w t : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (ht : ∑ x, t x ^ 2 ≤ 1) : 0 ≤ defect w t := by
  have hp : 0 ≤ ∑ x, (w x - t x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hp, distance_le w t hw ht]

theorem common_target (w u v : X → ℝ) (σ : Equiv.Perm X)
    (hw : ∑ x, w x ^ 2 = 1) (hu : ∑ x, u x ^ 2 ≤ 1) (hv : ∑ x, v x ^ 2 ≤ 1)
    (hs : ∀ x, u x = v (σ x)) :
    ∑ x, (w x - w (σ x)) ^ 2 ≤ 4 * (defect w u + defect w v) := by
  calc
    _ ≤ ∑ x, 2 * ((w x - u x)^2 + (w (σ x) - v (σ x))^2) := by
      refine sum_le_sum fun x _ => ?_
      rw [hs x]
      linarith only [sq_nonneg (w x + w (σ x) - 2 * v (σ x))]
    _ = 2 * ((∑ x, (w x - u x)^2) + ∑ x, (w x - v x)^2) := by
      rw [← mul_sum, sum_add_distrib, Equiv.sum_comp σ (fun x => (w x - v x)^2)]
    _ ≤ _ := by linarith only [distance_le w u hw hu, distance_le w v hw hv]

/-- The endpoint bound allows subcouplings with unequal marginals. -/
def Endpoints (C : Ω → ℝ) (L R : Ω → H) (μ : H → ℝ) (b : ℝ) : Prop :=
  ∀ f : H → ℝ, (∀ h, 0 ≤ f h) →
    ∑ o, C o * (f (L o) + f (R o)) ≤ b * ∑ h, μ h * f h

theorem endpoints_of_marginals (C : Ω → ℝ) (L R : Ω → H) (μ : H → ℝ)
    (hl : ∀ f : H → ℝ, ∑ o, C o * f (L o) = ∑ h, μ h * f h)
    (hr : ∀ f : H → ℝ, ∑ o, C o * f (R o) = ∑ h, μ h * f h) :
    Endpoints C L R μ 2 := by
  intro f _
  simp only [mul_add, sum_add_distrib, hl f, hr f, two_mul, le_refl]

/-- A lower bound on just this row's energy suffices. -/
theorem defect_of_energy
    (w : X → ℝ) (t : H → X → ℝ) (C : Ω → ℝ) (L R : Ω → H) (μ : H → ℝ)
    (σ : Ω → Equiv.Perm X) {b d : ℝ}
    (hw : ∑ x, w x ^ 2 = 1) (ht : ∀ h, ∑ x, t h x ^ 2 ≤ 1)
    (hc : ∀ o, 0 ≤ C o) (hm : Endpoints C L R μ b)
    (hs : ∀ o, C o ≠ 0 → ∀ x, t (L o) x = t (R o) (σ o x))
    (hd : 2 * d ≤ ∑ o, C o * ∑ x, (w x - w (σ o x))^2) :
    d ≤ 2 * b * ∑ h, μ h * defect w (t h) := by
  let f := fun h => defect w (t h)
  have a := hm f (fun h => defect_nonneg w (t h) hw (ht h))
  have e : 2 * d ≤ 4 * ∑ o, C o * (f (L o) + f (R o)) := by
    apply hd.trans
    rw [mul_sum]
    refine sum_le_sum fun o _ => ?_
    by_cases h : C o = 0
    · simp [h]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (common_target w _ _ (σ o) hw (ht (L o)) (ht (R o)) (hs o h)) (hc o)
  change d ≤ 2 * b * ∑ h, μ h * f h
  linarith only [a, e]

theorem centred_energy (w : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (hz : ∑ x, w x = 0) :
    (∑ x, ∑ y, (w x - w y)^2) = 2 * (Fintype.card X : ℝ) := by
  have eq (x : X) : (∑ y, (w x - w y)^2) =
      (Fintype.card X : ℝ) * w x ^ 2 + 1 := by
    calc
      _ = (∑ _y : X, w x^2) + (∑ y, w y^2) - 2 * w x * ∑ y, w y := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by simp [hw, hz]
  simp_rw [eq]
  rw [sum_add_distrib, ← mul_sum, hw]
  simp [two_mul]

/-- Incidence of the missing edges controls their quadratic form. -/
theorem loss_energy (w : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (e : X → X → ℝ) {κ : ℝ} (he : ∀ x y, 0 ≤ e x y)
    (hk : ∀ x, (∑ y, e x y) + (∑ y, e y x) ≤ κ) :
    ∑ x, ∑ y, e x y * (w x - w y)^2 ≤ 2 * κ := by
  calc
    _ ≤ ∑ x, ∑ y, (2 * e x y * w x^2 + 2 * e x y * w y^2) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      linarith only [mul_nonneg (he x y) (sq_nonneg (w x + w y))]
    _ = ∑ x, 2 * ((∑ y, e x y) + (∑ y, e y x)) * w x^2 := by
      simp only [sum_add_distrib, mul_add, add_mul, mul_sum, sum_mul]
      rw [sum_comm (f := fun x y => 2 * e x y * w y^2)]
    _ ≤ ∑ x, (2 * κ) * w x^2 := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith only [hk x]
    _ = _ := by rw [← mul_sum, hw, mul_one]

variable [DecidableEq X]

def transition (C : Ω → ℝ) (σ : Ω → Equiv.Perm X) (x y : X) : ℝ :=
  ∑ o, if σ o x = y then C o else 0

theorem transition_energy (w : X → ℝ) (C : Ω → ℝ) (σ : Ω → Equiv.Perm X) :
    (∑ x, ∑ y, transition C σ x y * (w x - w y)^2) =
      ∑ o, C o * ∑ x, (w x - w (σ o x))^2 := by
  simp only [transition, sum_mul, mul_sum]
  rw [sum_comm (f := fun o x => C o * (w x - w (σ o x))^2)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [ite_mul]

theorem minorisation_energy
    (w : X → ℝ) (C : Ω → ℝ) (σ : Ω → Equiv.Perm X)
    (hw : ∑ x, w x ^ 2 = 1) (hz : ∑ x, w x = 0)
    (e : X → X → ℝ) {a κ : ℝ} (he : ∀ x y, 0 ≤ e x y)
    (hk : ∀ x, (∑ y, e x y) + (∑ y, e y x) ≤ κ)
    (ha : ∀ x y, x ≠ y → a ≤ transition C σ x y + e x y) :
    2 * (a * Fintype.card X - κ) ≤ ∑ o, C o * ∑ x, (w x - w (σ o x))^2 := by
  have h : a * (∑ x, ∑ y, (w x - w y)^2) ≤
      (∑ x, ∑ y, transition C σ x y * (w x - w y)^2) +
      (∑ x, ∑ y, e x y * (w x - w y)^2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : x = y
    · simp [h]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (ha x y h) (sq_nonneg _)
  rw [centred_energy w hw hz, transition_energy] at h
  linarith only [h, loss_energy w hw e he hk]

/-- In the checkout's probability notation, only the two pushforwards
and the common target on the joint support are needed. -/
theorem forward_defect
    (w : X → ℝ) (t : H → X → ℝ) (π : Law Ω) (L R : Ω → H) (μ : Law H)
    (σ : Ω → Equiv.Perm X)
    (hw : ∑ x, w x ^ 2 = 1) (hz : ∑ x, w x = 0) (ht : ∀ h, ∑ x, t h x ^ 2 ≤ 1)
    (hl : π.map L = μ) (hr : π.map R = μ)
    (hs : ∀ o ∈ π.support, ∀ x, t (L o) x = t (R o) (σ o x))
    (e : X → X → ℝ) {a κ : ℝ} (he : ∀ x y, 0 ≤ e x y)
    (hk : ∀ x, (∑ y, e x y) + (∑ y, e y x) ≤ κ)
    (ha : ∀ x y, x ≠ y → a ≤ π.pr (fun o => σ o x = y) + e x y) :
    (a * Fintype.card X - κ) / 4 ≤ μ.ex (fun h => defect w (t h)) := by
  have hm : Endpoints π.mass L R μ.mass 2 := by
    refine endpoints_of_marginals _ _ _ _ (fun f => ?_) (fun f => ?_)
    · rw [← μ.ex_eq_sum_mass f, ← hl, Law.ex_map, Law.ex_eq_sum_mass]
    · rw [← μ.ex_eq_sum_mass f, ← hr, Law.ex_map, Law.ex_eq_sum_mass]
  have ha' (x y : X) (h : x ≠ y) : a ≤ transition π.mass σ x y + e x y := by
    simpa only [Law.pr_eq, Law.ex_eq_sum_mass, mul_ite, mul_one, mul_zero, transition]
      using ha x y h
  have h := defect_of_energy w t π.mass L R μ.mass σ hw ht π.mass_nonneg hm
    (fun o ho => hs o (Law.mem_support.mpr ho))
    (minorisation_energy w π.mass σ hw hz e he hk ha')
  rw [Law.ex_eq_sum_mass]
  linarith only [h]

/-- The actual walk W need only contain a quarter of the forward law μ.
For an atom h the remaining mass contributes nonnegative angular defect. -/
theorem good_row
    (w : X → ℝ) (t : H → X → ℝ) (π : Law Ω) (L R : Ω → H) (μ W : Law H)
    (σ : Ω → Equiv.Perm X) {n : ℝ} (hn : 0 < n) (hX : n ≤ 2 * (Fintype.card X : ℝ))
    (hw : ∑ x, w x ^ 2 = 1) (hz : ∑ x, w x = 0) (ht : ∀ h, ∑ x, t h x ^ 2 ≤ 1)
    (hl : π.map L = μ) (hr : π.map R = μ)
    (hs : ∀ o ∈ π.support, ∀ x, t (L o) x = t (R o) (σ o x))
    (ha : ∀ x y, x ≠ y → 1 / (7 * n) ≤ π.pr (fun o => σ o x = y))
    (hq : ∀ h, μ.mass h ≤ 4 * W.mass h) :
    1 / 224 ≤ W.ex (fun h => defect w (t h)) := by
  have h := forward_defect w t π L R μ σ hw hz ht hl hr hs (fun _ _ => 0)
    (a := 1 / (7*n)) (κ := 0) (fun _ _ => le_rfl) (by simp)
    (fun x y hxy => by simpa using ha x y hxy)
  have m : 1 / 14 ≤ 1 / (7 * n) * (Fintype.card X : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (by linarith only [hn] : 0 < 7 * n)).mpr
    linarith only [hX]
  have q : μ.ex (fun h => defect w (t h)) ≤ 4 * W.ex (fun h => defect w (t h)) := by
    rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq i) (defect_nonneg w (t i) hw (ht i))
  linarith only [h,m,q]


end Diameter250.Faster.Independent.Angle
end
