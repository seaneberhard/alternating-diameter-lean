import Formation.Step33
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin
import Reduction.Nested
import Shared.Probability.Product

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/BlockSquare.lean -/
/-!
# Cycle generating function of a uniform square (paper.tex 1659–1664)

Under insertion the cycle count grows only if the new letter is fixed.
Every orbit splits into at most two orbits on squaring.
-/

namespace Six.BlockSquare

noncomputable section
open Real Finset Equiv Equiv.Perm BlockFibres

set_option maxHeartbeats 220000
variable {h : ℕ}

abbrev Orb (g : Perm (Fin h)) := Quotient (SameCycle.setoid g)
abbrev orbit (g : Perm (Fin h)) := Quotient.mk (SameCycle.setoid g)

theorem twice (g : Perm (Fin h)) : (g^2).numCycles ≤ 2 * g.numCycles := by
  let lab : Bool × Orb g → Orb (g^2) := fun ⟨b,q⟩ =>
    orbit (g^2) (if b then g q.out else q.out)
  have sur : Function.Surjective lab := by
    rintro ⟨x⟩
    let q := orbit g x
    have hq : g.SameCycle q.out x := Quotient.exact (Quotient.out_eq q)
    obtain ⟨k,hk⟩ := hq
    have factor : (g^2 : Perm (Fin h))^(k/2) = g^(2*(k/2)) := by
      rw [zpow_mul, show g^(2:ℤ) = g^(2:ℕ) by norm_num]
    by_cases he : k = 2 * (k/2)
    · refine ⟨⟨false,q⟩, Quot.sound (show (g^2).SameCycle q.out x from ⟨k/2, ?_⟩)⟩
      rw [factor, ← he, hk]
    refine ⟨⟨true,q⟩, Quot.sound (show (g^2).SameCycle (g q.out) x from ⟨k/2, ?_⟩)⟩
    rw [factor, ← mul_apply, ← zpow_add_one, show 2 * (k/2) + 1 = k by omega, hk]
  rw [numCycles_eq_card_quotient, numCycles_eq_card_quotient]
  have := Nat.card_le_card_of_surjective lab sur
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] using this

theorem insert (p : Fin (h+1)) (g : Perm (Fin h)) :
    (decomposeFin.symm (p,g)).numCycles ≤ g.numCycles + (if p = 0 then 1 else 0) := by
  let f := decomposeFin.symm (p,g)
  let tag : Fin h → Orb f := fun x => orbit f x.succ
  have zero : f 0 = p := decomposeFin_symm_apply_zero p g
  have invariant (x : Fin h) : tag (g x) = tag x := by
    apply Quot.sound
    have h1 : f x.succ = swap 0 p (g x).succ := decomposeFin_symm_apply_succ g p x
    have h2 := f.sameCycle_apply_self x.succ
    rw [h1] at h2
    by_cases he : (g x).succ = p
    · rw [he, swap_apply_right] at h2
      have hh := f.sameCycle_apply_self 0
      rw [zero, ← he] at hh
      exact (h2.trans hh).symm
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) he] at h2
    exact h2.symm
  let lift : Orb g → Orb f :=
    Quotient.lift tag fun _ _ h => SameCycle.apply_eq_of_invariant h invariant
  rw [numCycles_eq_card_quotient, numCycles_eq_card_quotient]
  by_cases hp : p = 0
  · rw [ite_eq_left hp, ← Finite.card_option]
    apply Nat.card_le_card_of_surjective (fun q : Option (Orb g) => q.elim (orbit f 0) lift)
    rintro ⟨x⟩
    refine Fin.cases ?_ (fun i => ?_) x
    · exact ⟨none,rfl⟩
    · exact ⟨some (orbit g i), rfl⟩
  rw [ite_eq_right hp, Nat.add_zero]
  apply Nat.card_le_card_of_surjective lift
  rintro ⟨x⟩
  refine Fin.cases ?_ (fun i => ⟨orbit g i, rfl⟩) x
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero hp
  have h1 := f.sameCycle_apply_self 0
  rw [zero, ← hi] at h1
  exact ⟨orbit g i, Quot.sound h1.symm⟩

theorem uniform (u : ℝ) (hu : 1 ≤ u) (h : ℕ) :
    ((unif (Perm (Fin h))).ex fun g => u^g.numCycles) ≤
      ∏ i ∈ range h, (1 + (u-1)/((i:ℝ)+1)) := by
  induction h with
  | zero =>
    rw [range_zero, prod_empty]
    apply Law.ex_le_const
    intro g
    rw [show g = 1 from Subsingleton.elim _ _, numCycles_one, Nat.card_fin, pow_zero]
  | succ h ih =>
    let e := (@decomposeFin h).symm
    rw [← ex_unif_equiv e, ex_unif_pair, prod_range_succ]
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    calc
      _ ≤ (unif (Fin (h+1))).ex (fun p =>
          ((unif (Perm (Fin h))).ex fun g => u^g.numCycles) * (if p = 0 then u else 1)) := by
        refine Law.ex_mono _ fun p => ?_
        rw [← Law.ex_mul_const]
        refine Law.ex_mono _ fun g => (pow_le_pow_right₀ hu (insert p g)).trans_eq ?_
        rw [pow_add]
        split <;> simp
      _ = ((unif (Perm (Fin h))).ex fun g => u^g.numCycles) *
          (1 + (u-1)/((h:ℝ)+1)) := by
        rw [Law.ex_const_mul, ex_unif (Fin (h+1)), Fin.sum_univ_succ]
        simp only [ite_true, Fin.succ_ne_zero, ite_false, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by have := sub_nonneg.mpr hu; positivity)

theorem generating (h : ℕ) : Generating (squares h) := by
  intro u hu
  rw [squares, Law.ex_map]
  refine le_trans ?_ (uniform u hu h)
  refine Law.ex_mono _ fun g => ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hu
  have ht : ((g^2).numCycles : ℝ) ≤ 2 * g.numCycles := by exact_mod_cast twice g
  linarith only [ht]

end
end Six.BlockSquare
end

section
/- Six/BlockActual.lean -/
/-!
# The power-block data from fixed letters

Paper.tex 1633–1687 and 2751–2777. Combining the two independent matching
laws with the uniform-square law eliminates the per-power cycle hypotheses.
-/

namespace Six.BlockActual

open Equiv GroupDiameter Babai.Alt OnAlt WalkCondition WalkOrbit CostWalk
  BlockNext BlockReady BlockFibres

noncomputable section

theorem facts (n : ℕ) : BlockInput.Facts n := by
  refine ⟨BlockMatching.matching, BlockSquare.generating, ?_⟩
  intro ν hν m a h _ hh χ hc
  obtain ⟨α,β,he,ha,hb,_,ht,_,_,hl,hr⟩ := BlockSplit.split χ hc
  refine ⟨_,_,hl,hr,BlockSplitBound.trace_bound hν m hh hc he ha hb ht ?_⟩
  exact BlockOrbit.avg_bound hν m hh ha hb rfl rfl hl.1 hr.1
    (Fin.castLEEmb hl.2.1.le) (Fin.castLEEmb hr.2.1.le)

variable {n k t : ℕ} {ν : A n → ℝ} {z : OnAlt.Vector n k} {x s ρ : ℝ}

theorem data (hn : Diameter250.Room n) (h : Ready z x s t ν)
    (hl : 0.524 ≤ ρ) (few : ∀ m ≤ M (index x), BlockDelete.Few ν m ρ) :
    Data ν x ρ t :=
  BlockCounts.data hn h hl (BlockInput.derived hn h hl few (facts n))

end
end Six.BlockActual
end

section
/- Six/RouteExitRows.lean -/
/-!
# Weighted tuple gap, row estimates

These proofs are taken from the Sharper directory at af8021f. The original
imports also pull in the unrelated growth theorem through Faster.Main.
The extracts retain their proofs, move declarations to Six.RouteExitKernel
and omit unused applications. Local edits update deprecated names and remove
unused arguments and tactics. An asterisk denotes all non-import lines.
-/

open Diameter250 Diameter250.Faster
/- Sharper/RowGap.lean at af8021f, lines *. -/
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
namespace Six.RouteExitKernel.RowGap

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

omit [Fintype I] in
theorem angular_nonneg (hμ : ∀ h, 0 ≤ μ h) (i : I) : 0 ≤ angular μ σ U x i := by
  apply sum_nonneg
  intro h _
  apply mul_nonneg (hμ h)
  apply sub_nonneg.mpr
  apply (real_inner_le_norm _ _).trans
  rw [(U h).norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (direction_norm_le _)).trans (direction_norm_le _)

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
    · simpa only [ite_eq_left e, sub_self, mul_zero] using
        (angular_nonneg (σ := σ) (U := U) (x := x) hμ i)
    simpa only [ite_eq_right e, sub_zero, mul_one] using ha i e hi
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


end Six.RouteExitKernel.RowGap
end

/- Sharper/Exceptional.lean at af8021f, lines *. -/
/-!
The exceptional-prefix step of §4. Take T and H to be NestedTest.actual and
NestedTest.haar. NestedTest.comparison supplies hmean, with δ = Nest.rate.
The ordered and unordered proportions agree exactly. The alternate energy
test controls all row directions simultaneously and saves one power of n.
-/
noncomputable section
open Babai Babai.Alt Babai.Cube Finset Classical
namespace Six.RouteExitKernel.Exceptional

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


end Six.RouteExitKernel.Exceptional
end

/- Sharper/NestedTest.lean at af8021f, lines *. -/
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
namespace Six.RouteExitKernel.NestedTest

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
      gcongr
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


end Six.RouteExitKernel.NestedTest
end

/- Sharper/RandomPrefix.lean at af8021f, lines *. -/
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
namespace Six.RouteExitKernel.RandomPrefix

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
end Six.RouteExitKernel.RandomPrefix
end

/- Sharper/Resample.lean at af8021f, lines 14-57,86-91,192-n. -/
noncomputable section

open Finset
namespace Six.RouteExitKernel.Resample

variable {W V : Type*}

/-- Draw x from μ and draw y afresh given f y = f x. -/
def joint (μ : Law W) (f : W → V) : Law (W × W) :=
  μ.bind fun x => (μ.cond (f · = f x)).map (Prod.mk x)

theorem coupling (μ : Law W) (f : W → V) : (joint μ f).IsCoupling μ μ := by
  constructor
  · apply Law.ext'
    intro φ
    simp only [joint, Law.ex_map, Law.ex_bind, Law.ex_const]
  · exact μ.map_bind_cond f

theorem mem_joint {μ : Law W} {f : W → V} {x y : W} :
    (x,y) ∈ (joint μ f).support ↔ x ∈ μ.support ∧ y ∈ μ.support ∧ f x = f y := by
  constructor
  · intro h
    obtain ⟨a,ha,hmap⟩ := Law.mem_support_bind.mp h
    obtain ⟨b,hb,e⟩ := Law.mem_support_map.mp hmap
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨hy,he⟩ := (Law.mem_support_cond (Law.pr_fiber_pos f ha)).mp hb
    exact ⟨ha,hy,he.symm⟩
  · rintro ⟨hx,hy,e⟩
    exact Law.mem_support_bind.mpr ⟨x,hx,Law.mem_support_map.mpr
      ⟨y,(Law.mem_support_cond (Law.pr_fiber_pos f hx)).mpr ⟨hy,e.symm⟩,rfl⟩⟩

/-- The probability of drawing the same word twice conditional on the first word. -/
theorem diagonal (μ : Law W) (f : W → V) :
    (joint μ f).pr (fun p => p.1 = p.2) =
      μ.ex (fun x => μ.mass x / (μ.map f).mass (f x)) := by
  classical
  rw [joint, Law.pr_bind]
  refine μ.ex_congr_support fun x hx => ?_
  rw [Law.pr_map]
  change (μ.cond (f · = f x)).pr (fun y => x = y) = _
  rw [Law.pr_congr _ (E := fun y => x = y) (F := fun y => y = x) (fun _ => eq_comm)]
  change (μ.cond (f · = f x)).mass x = _
  rw [Law.mass_cond (Law.pr_fiber_pos f hx), ite_eq_left rfl, Law.mass_map]

variable {n : ℕ}

/-- Restrict a permutation to the set of all sampled letters. -/
def restrict (act : W → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (w : W) : D ↪ Fin n :=
  ⟨fun i => act w i, fun _ _ e => Subtype.ext ((act w).injective e)⟩

end Six.RouteExitKernel.Resample
end

/- Sharper/Angle.lean at af8021f, lines *. -/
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

namespace Six.RouteExitKernel.Angle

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


end Six.RouteExitKernel.Angle
end

/- Sharper/GapChain.lean at af8021f, lines *. -/
/-!
Section 4, from the row estimates to a uniform spectral gap.

Take G p d to mean that d is a Poincaré lower bound at level p, or
simply that d ≤ gap p, where gap p is the gap on ordered p-tuples.
For a nonconstant eigenvector at level p+1, if its projection onto prefix
functions is nonzero, its loss is at least the preceding bound d. Otherwise
RowGap.exceptional_step gives exactly min (1/448) ((1-4*ε)*d).
The lemma either_row handles these two alternatives. The bad fraction ε may
also be the mean squared relative shortfall in RowGap.weighted_step.
No independence between exceptional sets is used.

Use section_four with k = 8000, t = ⌈n^.49⌉, the opening gap δ of the
lazy walk, and any uniform constant C in the O(n^(-31)) exceptional fraction.
The opening gap is capped once. It need not exceed 1/448.
Use uniform_budget for a weaker error bound, or chain for varying errors.
-/

namespace Six.RouteExitKernel.GapChain

variable {k t n : ℕ} {δ ε C cap : ℝ}
  {G : ℕ → ℝ → Prop} {gap err spent : ℕ → ℝ}

/-- Input from the two invariant spaces of the walk. -/
theorem either_row {d loss : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ ε)
    (h : d ≤ loss ∨ min cap ((1-4*ε)*d) ≤ loss) :
    min cap ((1-4*ε)*d) ≤ loss := by
  rcases h with h | h
  · exact (min_le_right _ _).trans ((mul_le_of_le_one_left hd
      (by linarith only [hb])).trans h)
  · exact h

/-- Cumulative budget for four times the bad fractions. Works directly
    with Poincaré inequalities without choosing an optimal gap at each step. -/
theorem chain (hc : 0 ≤ cap) (hδ : 0 ≤ δ) (hkt : k ≤ t)
    (weak : ∀ p, k ≤ p → p ≤ t → ∀ a b, 0 ≤ a → a ≤ b → G p b → G p a)
    (opening : G k δ)
    (budget : ∀ p, k ≤ p → p ≤ t → 0 ≤ spent p ∧ spent p ≤ 1)
    (rows : ∀ p, k ≤ p → p < t → 0 ≤ err p ∧
      spent p + 4 * err p ≤ spent (p+1) ∧
      ∀ d, 0 ≤ d → G p d → G (p+1) (min cap ((1-4*err p)*d))) :
    G t (min δ cap * (1-spent t)) := by
  let D := min δ cap
  have hD : 0 ≤ D := le_min hδ hc
  have pos (p : ℕ) (hkp : k ≤ p) (hpt : p ≤ t) :
      0 ≤ D * (1-spent p) := mul_nonneg hD (sub_nonneg.mpr (budget p hkp hpt).2)
  have upper (p : ℕ) (hkp : k ≤ p) (hpt : p ≤ t) :
      D * (1-spent p) ≤ D :=
    mul_le_of_le_one_right hD (sub_le_self 1 (budget p hkp hpt).1)
  suffices aux : ∀ q, k ≤ q → q ≤ t → G q (D * (1-spent q)) from aux t hkt le_rfl
  intro q hkq
  induction q, hkq using Nat.le_induction with
  | base =>
    intro h
    exact weak k le_rfl h _ _ (pos k le_rfl h)
      ((upper k le_rfl h).trans (min_le_left _ _)) opening
  | succ p hkp ih =>
    intro h
    have hpt : p ≤ t := (Nat.le_succ p).trans h
    have hks := Nat.le_succ_of_le hkp
    obtain ⟨he, hspend, step⟩ := rows p hkp h
    have hrow := step _ (pos p hkp hpt) (ih hpt)
    refine weak (p+1) hks h _ _ (pos (p+1) hks h) ?_ hrow
    apply le_min ((upper (p+1) hks h).trans (min_le_right _ _))
    have pay : 1 - spent (p+1) ≤ (1 - spent p) * (1 - 4 * err p) := by
      linarith only [hspend, mul_nonneg (budget p hkp hpt).1 he]
    linarith only [mul_le_mul_of_nonneg_left pay hD]

/-- A uniform exceptional proportion ε through t-k new levels. -/
theorem uniform_budget (hc : 0 ≤ cap) (hδ : 0 ≤ δ) (hkt : k ≤ t)
    (opening : δ ≤ gap k) (hε : 0 ≤ ε) (cost : 8 * ((t:ℝ) - k) * ε ≤ 1)
    (rows : ∀ p, k ≤ p → p < t → 0 ≤ gap p →
      min cap ((1-4*ε)*gap p) ≤ gap (p+1)) :
    min δ cap / 2 ≤ gap t := by
  let spent (p : ℕ) := 4 * ((p:ℝ) - k) * ε
  have budget (p : ℕ) (hkp : k ≤ p) (hpt : p ≤ t) : 0 ≤ spent p ∧ spent p ≤ 1 := by
    have a : (k:ℝ) ≤ p := by exact_mod_cast hkp
    have b : (p:ℝ) ≤ t := by exact_mod_cast hpt
    unfold spent
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr a)) hε
    · linarith only [cost, mul_le_mul_of_nonneg_right b hε]
  have goal : min δ cap * (1 - spent t) ≤ gap t := by
    refine chain (G := fun p d => d ≤ gap p) (err := fun _ => ε) hc hδ hkt
      (fun _ _ _ _ _ _ h h' => le_trans h h') opening budget ?_
    intro p hkp hpt
    have pay : spent p + 4 * ε ≤ spent (p+1) := by
      unfold spent
      rw [Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    refine ⟨hε, pay, ?_⟩
    intro d hd bound
    have small : 0 ≤ 1 - 4 * ε := by
      linarith only [pay, (budget p hkp hpt.le).1,
        (budget (p+1) (Nat.le_succ_of_le hkp) hpt).2]
    exact le_trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left bound small))
      (rows p hkp hpt (hd.trans bound))
  apply le_trans _ goal
  have room : (1:ℝ)/2 ≤ 1 - spent t := by
    unfold spent
    linarith only [cost]
  linarith only [mul_le_mul_of_nonneg_left room (le_min hδ hc)]

/-- For every t ≤ n the loss costs at most half the capped opening gap
    once n^30 ≥ 8C. In particular this is uniform for a fixed positive δ. -/
theorem section_four (hδ : 0 < δ) (hC : 0 ≤ C) (hn : 0 < n)
    (hkt : k ≤ t) (htn : t ≤ n) (size : 8 * C ≤ (n:ℝ)^30)
    (opening : δ ≤ gap k)
    (rows : ∀ p, k ≤ p → p < t → 0 ≤ gap p →
      min (1/448) ((1-4*(C / (n:ℝ)^31))*gap p) ≤ gap (p+1)) :
    0 < min δ (1/448) / 2 ∧ min δ (1/448) / 2 ≤ gap t := by
  have cost : 8 * ((t:ℝ) - k) * (C / (n:ℝ)^31) ≤ 1 := by
    have le : (t:ℝ) - k ≤ (n:ℝ) :=
      (sub_le_self (t:ℝ) (Nat.cast_nonneg k)).trans (by exact_mod_cast htn)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul,
      show (n:ℝ)^31 = (n:ℝ)^30 * n by exact pow_succ (n:ℝ) 30]
    linarith only [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right le hC]
  exact ⟨div_pos (lt_min hδ (by norm_num)) (by norm_num),
    uniform_budget (by norm_num : (0:ℝ) ≤ 1/448) hδ.le hkt opening
      (by positivity) cost rows⟩

end Six.RouteExitKernel.GapChain

/- Sharper/BallRows.lean at af8021f, lines 10-14,75-100,166-n. -/
noncomputable section
open Real Finset Filter Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Six.RouteExitKernel.BallRows
open RandomPrefix Exceptional
variable {n p u : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
/-- Coordinates for the two occurrences of a row at the same image prefix.
The identities, including the marginal and transition identities, are inputs. -/
def CoupledRow (T : Kernel n) (P : Finset (Fin n)) (W : Law (A n)) (angle : ℝ) : Prop :=
  ∃ (jointLaw : Law (Finset (Fin n) × A n × A n × A n)) (m : Law (A n))
    (w : ↥(Pᶜ) → ℝ) (y : A n → ↥(Pᶜ) → ℝ)
    (σ : (Finset (Fin n) × A n × A n × A n) → Equiv.Perm ↥(Pᶜ)),
    (∑ i, w i ^ 2) = 1 ∧ (∑ i, w i) = 0 ∧ (∀ h, ∑ i, y h i ^ 2 ≤ 1) ∧
    jointLaw.map (fun o => o.2.2.1 * o.2.1) = m ∧ jointLaw.map (fun o => o.2.2.2 * o.2.1) = m ∧
    (∀ o ∈ jointLaw.support, ∀ i, y (o.2.2.1 * o.2.1) i = y (o.2.2.2 * o.2.1) (σ o i)) ∧
    (∀ i j : ↥(Pᶜ), i ≠ j → T P i.val j.val = jointLaw.pr (fun o => σ o i = j)) ∧
    (∀ h, m.mass h ≤ 4 * W.mass h) ∧ W.ex (fun h => Angle.defect w (y h)) = angle

theorem defect {T : Kernel n} {P : Finset (Fin n)} {W : Law (A n)} {angle : ℝ}
    (hn : 0 < n) (hp : 2*P.card ≤ n)
    (good : ¬fails T P) (row : CoupledRow T P W angle) : 1 / 224 ≤ angle := by
  obtain ⟨jointLaw,m,w,y,σ,hw,hz,hy,left,right,same,law,dom,eq⟩ := row
  rw [← eq]
  refine Angle.good_row w y jointLaw (fun o => o.2.2.1 * o.2.1)
    (fun o => o.2.2.2 * o.2.1) m W σ (Nat.cast_pos.mpr hn) ?_ hw hz hy
    left right same ?_ dom
  · rw [Fintype.card_coe,card_compl,Fintype.card_fin]
    exact_mod_cast (show n ≤ 2*(n-P.card) by omega)
  · intro i j h
    rw [← law i j h]
    exact le_of_not_gt fun bad => good ⟨i.val,mem_compl.mp i.property,j.val,
      mem_compl.mp j.property,fun e => h (Subtype.ext e),bad⟩
end Six.RouteExitKernel.BallRows
end

/- Sharper/SplitEigen.lean at af8021f, lines *. -/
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
namespace Six.RouteExitKernel.SplitEigen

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


end Six.RouteExitKernel.SplitEigen
end

/- Sharper/IdentifyRow.lean at af8021f, lines *. -/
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

namespace Six.RouteExitKernel.IdentifyRow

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


end Six.RouteExitKernel.IdentifyRow
end

/- Sharper/PrefixVariance.lean at af8021f, lines *. -/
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
namespace Six.RouteExitKernel.PrefixVariance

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


end Six.RouteExitKernel.PrefixVariance
end
end
