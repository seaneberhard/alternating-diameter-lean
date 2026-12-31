import Formation.Step32
import GroupDiameter.TwistedTraces
import Improved.Filter
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Type
import Shared.Algebra.Groups.Cycles
import Shared.Probability.Conditioning
import Shared.Probability.Uniform

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/BlockIndicator.lean -/
/-!
The square of a uniform place permutation detects every irreducible
summand once. This is the input to the tensor calculation in paper.tex,
lines 1638–1642, 1680–1687 and 2768–2778.
-/

noncomputable section
namespace Six.BlockIndicator

open Equiv Equiv.Perm Finset UnitaryRep Matrix GroupDiameter Diameter250.Parts
open scoped ComplexOrder

variable {h : ℕ}

theorem young_real (g : Perm (Fin h)) (i j : StandardTableau h) :
    star (young h g i j) = young h g i j := by
  induction g using Perm.adjacent_induction generalizing i j with
  | one => simp [Matrix.one_apply]
  | adjacent i j h =>
    rw [young_swap h]
    simp only [Young.swapMatrix, of_apply]
    split_ifs <;> simp [Young.stay, Young.move]
  | mul g h hg hh =>
    rw [_root_.map_mul, Matrix.mul_apply, star_sum]
    exact sum_congr rfl fun i _ => by rw [star_mul, hg, hh, mul_comm]

theorem square_sum {G X : Type} [Fintype G] [Group G] [Fintype X] [DecidableEq X]
    (φ : UnitaryRep G X) (irr : φ.IsIrreducible)
    (real : ∀ g i j, star (φ g i j) = φ g i j) :
    ∑ g, φ.character (g^2) = (Fintype.card G : ℂ) := by
  have row (i j : X) :
      ∑ g, φ g i j * φ g j i =
        if j = i then (Fintype.card G / Fintype.card X : ℂ) else 0 := by
    simpa only [real, eq_comm (a := i), and_self] using irr.orthogonality i j j i
  have hc : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr irr.card_pos.ne'
  simp only [character, pow_two, _root_.map_mul, Matrix.trace, diag_apply, Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset X)), row]
  simp [mul_div_cancel₀ _ hc]

theorem square_ex {X : Type} [Fintype X] [DecidableEq X]
    (φ : UnitaryRep (Perm (Fin h)) X) (irr : φ.IsIrreducible)
    (real : ∀ g i j, star (φ g i j) = φ g i j) :
    ((unif (Perm (Fin h))).ex fun g => (φ.character (g^2)).re) = 1 := by
  rw [ex_unif, ← Complex.re_sum, square_sum φ irr real, Complex.natCast_re]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

abbrev family (h : ℕ) := fun Y : ↥(YoungDiagram.ofCard h) => specht h Y.val

theorem indicator {X : Type} [Fintype X] [DecidableEq X]
    (V : UnitaryRep (Perm (Fin h)) X) :
    ((unif (Perm (Fin h))).ex fun g => (V.character (g^2)).re) = count (family h) V := by
  have e (Y : ↥(YoungDiagram.ofCard h)) :=
    square_ex (specht h Y.val) ((isCompleteFamily_specht h).isIrreducible Y)
      (fun g i j => young_real g i.val j.val)
  simp only [(isCompleteFamily_specht h).character_eq_sum V, Complex.re_sum,
    Complex.natCast_re, Complex.natCast_im,
    Complex.mul_re, zero_mul, sub_zero, Law.ex_sum, Law.ex_const_mul, e, mul_one,
    count, family, Nat.cast_sum]

end Six.BlockIndicator
end
end

section
/- Six/BlockFrame.lean -/
noncomputable section
namespace Six.BlockTensor

open Equiv Equiv.Perm Finset UnitaryRep Matrix GroupDiameter Diameter250.Parts
open scoped ComplexOrder
open BlockIndicator WalkLate
variable {m h ℓ : ℕ} {X : Type} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 200000 in
theorem decompose (R : UnitaryRep (Perm (Fin ℓ)) X)
    {Y : Matrix X X ℂ} (hp : Y.PosSemidef)
    (comm : ∀ π, Y * R π = R π * Y)
    (e : Fin h ↪ Fin ℓ) (m : ℕ) :
    ∃ (L : Finset ℝ) (a : ℝ → ℕ) (V : ∀ b : ℝ, UnitaryRep (Perm (Fin ℓ)) (Fin (a b))),
      (∀ b ∈ L, 0 ≤ b) ∧
      ((Y^(m+1)).trace.re = ∑ b ∈ L, b^(m+1) * a b) ∧
      (((unif (Perm (Fin h))).ex fun g => (Y^m * R (viaEmbeddingHom e (g^2))).trace.re) =
        ∑ b ∈ L, b^m * count (family h) ((V b).comp (viaEmbeddingHom e))) := by
  let L := univ.image hp.1.eigenvalues
  let P (b : ℝ) := cfc (fun x => if x = b then 1 else 0) Y
  have proj (b : ℝ) : IsStarProjection (P b) := hp.1.isProjection_cfc (· = b)
  choose V char using fun b =>
    exists_subrepresentation R (proj b) fun g => hp.1.commute_cfc (comm g) _
  let W (b) := (V b).comp (viaEmbeddingHom e)
  have expansion (q : ℕ) : Y^q = ∑ b ∈ L, b^q • P b :=
    (hp.1.cfc_pow_id q).symm.trans (hp.1.cfc_eq_sum_projections _)
  have nn : ∀ b ∈ L, 0 ≤ b := forall_mem_image.2 fun i _ => hp.eigenvalues_nonneg i
  have trace : (Y^(m+1)).trace.re = ∑ b ∈ L, b^(m+1) * (P b).rank := by
    rw [expansion]; simp [trace_sum,(proj _).trace_eq_rank,-Complex.ofReal_pow]
  have formula (g : Perm (Fin h)) :
      (Y^m * R (viaEmbeddingHom e (g^2))).trace.re =
        ∑ b ∈ L, b^m * ((W b).character (g^2)).re := by
    rw [expansion]
    simp [Finset.sum_mul, trace_sum, W, char, -Complex.ofReal_pow]
  refine ⟨L, fun b => (P b).rank, V, nn, trace, ?_⟩
  simp only [formula, Law.ex_sum, Law.ex_const_mul, indicator]
  rfl

end Six.BlockTensor
end
end

section
/- Six/BlockTensor.lean -/
/-! The joint multiplicities on the m+1 disjoint blocks of places.
See paper.tex 473–477, 1680–1687 and 2771–2778. -/
noncomputable section
namespace Six.BlockTensor

open Equiv Equiv.Perm Finset UnitaryRep Matrix GroupDiameter Diameter250.Parts
open scoped ComplexOrder
open BlockIndicator WalkLate

variable {m : ℕ}

theorem assemble {B J : Type} [Fintype B] [Fintype J] {T Z : ℝ}
    (s : B → ℝ) (w : B → (Fin (m+1) → J) → ℕ) (D : J → ℕ)
    (hs : ∀ b, 0 ≤ s b) (hd : ∀ j, 0 < D j)
    (ht : T = ∑ b, s b ^ (m+1) * ((∑ a, w b a * ∏ i, D (a i) : ℕ) : ℝ))
    (hz : ∀ i, Z = ∑ b, s b ^ m * ((∑ a, w b a * others D a i : ℕ) : ℝ)) :
    Nonempty (SquareData m T Z) := by
  let I := Σ b, Σ a, Fin (w b a)
  let e := (Fintype.equivFin I).symm
  let dim (u : I) (i : Fin (m+1)) := D (u.2.1 i)
  let wt (u : I) := s u.1
  refine ⟨⟨Fintype.card I, wt ∘ e, dim ∘ e, fun u => hs _, fun u i => hd _, ?_, ?_⟩⟩
  · rw [ht]
    refine Eq.trans ?_ (Equiv.sum_comp e (fun u => wt u ^ (m+1) * ∏ i, (dim u i : ℝ))).symm
    simp only [I, Fintype.sum_sigma, wt, dim, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    ring
  · intro i
    rw [hz i]
    apply le_of_eq
    refine Eq.trans (Equiv.sum_comp e (fun u =>
      wt u ^ m * ((∏ j, (dim u j : ℝ)) / dim u i))) ?_
    have ratio (a : Fin (m+1) → J) :
        (∏ j, (D (a j) : ℝ)) / (D (a i) : ℝ) = (others D a i : ℝ) := by
      rw [← prod_erase_mul _ _ (mem_univ i), mul_div_cancel_right₀ _
        (Nat.cast_ne_zero.mpr (hd _).ne'), others, Nat.cast_prod]
    simp only [I, Fintype.sum_sigma, wt, dim, ratio, Nat.cast_sum, Nat.cast_mul,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    ring

variable {h ℓ : ℕ} {X : Type} [Fintype X] [DecidableEq X]

theorem dimensions (V : UnitaryRep (Perm (Fin ℓ)) X)
    (e : Fin h ↪ Fin ℓ) (enough : (m+1) * h ≤ ℓ) :
    ∃ w : (Fin (m+1) → ↥(YoungDiagram.ofCard h)) → ℕ,
      (Fintype.card X = ∑ a, w a * ∏ i, Fintype.card (StandardTableau.OfShape h (a i).val)) ∧
      ∀ i, count (family h) (V.comp (viaEmbeddingHom e)) =
        ∑ a, w a * others (fun k => Fintype.card (StandardTableau.OfShape h k.val)) a i := by
  obtain ⟨f⟩ : Nonempty ((Fin (m+1) × Fin h) ↪ Fin ℓ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using enough)
  let H := (viaEmbeddingHom f).comp (allBlocks (Fin (m+1)) (Fin h))
  obtain ⟨w,dim,c⟩ := weights (family h) (isCompleteFamily_specht h) (V.comp H)
  refine ⟨w,dim,fun i => Eq.trans ?_ (c i)⟩
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair e (piece f i) e.injective (piece f i).injective
  have same : (V.comp (viaEmbeddingHom e)).character =
      ((V.comp H).comp (axis _ i)).character := by
    funext π
    simp only [character_comp,H,MonoidHom.comp_apply,one_block]
    exact (V.character_conj _ τ).symm.trans (by rw [←viaEmbeddingHom_conj hτ,mul_inv_cancel_right])
  exact sum_congr rfl (fun _ _ => multiplicity_congr_right _ same)

set_option maxHeartbeats 160000 in
/-- Spectral projections are representations of the place permutations.
The square indicator counts the constituents on each single factor. -/
theorem matrix (R : UnitaryRep (Perm (Fin ℓ)) X)
    {Y : Matrix X X ℂ} (hp : Y.PosSemidef)
    (comm : ∀ π, Y * R π = R π * Y)
    (e : Fin h ↪ Fin ℓ) (enough : (m+1)*h ≤ ℓ) :
    Nonempty (SquareData m (Y^(m+1)).trace.re
      ((unif (Perm (Fin h))).ex fun g => (Y^m * R (viaEmbeddingHom e (g^2))).trace.re)) := by
  obtain ⟨L, rank, V, nn, trace, total⟩ := decompose R hp comm e m
  choose w dim cnt using fun b => dimensions (V b) e enough
  let D := fun k : ↥(YoungDiagram.ofCard h) =>
    Fintype.card (StandardTableau.OfShape h k.val)
  have hd (k) : 0 < D k := ((isCompleteFamily_specht h).isIrreducible k).card_pos
  refine assemble (m := m) (fun b : ↥L => b.val) (fun b => w b.val) D
    (fun b => nn _ b.property) hd ?_ ?_
  · rw [trace, ← sum_coe_sort]
    refine sum_congr rfl fun b _ => congrArg (fun v : ℕ => b.val ^ (m+1) * (v : ℝ)) ?_
    simpa only [Fintype.card_fin] using dim b.val
  · intro i
    rw [total, ← sum_coe_sort]
    refine sum_congr rfl fun b _ => congrArg (fun v : ℕ => b.val ^ m * (v : ℝ)) ?_
    exact cnt b.val i

/-- Applied to any positive law on permutations. -/
theorem square {n : ℕ} {μ : Law (Perm (Fin n))} (pd : PositiveDefinite μ)
    (e : Fin h ↪ Fin ℓ) (enough : (m+1)*h ≤ ℓ) :
    Nonempty (SquareData m (fixedTuples ℓ (μ^(m+1)))
      ((unif (Perm (Fin h))).ex fun g => twistedTrace (μ^m) (viaEmbeddingHom e (g^2)))) := by
  simp only [fixedTuples_eq_tr, tr, twistedTrace_eq_trace, map_pow (transform (tuples n ℓ))]
  exact matrix (reorder n ℓ) (pd (tuples n ℓ)) transform_mul_reorder e enough

end Six.BlockTensor
end
end

section
/- Six/BlockCounts.lean -/
/-! After the common spectrum and tensor decompositions are derived, the
remaining data for the power step are the two cycle distributions in
paper.tex 1638–1687. -/
noncomputable section
namespace Six.BlockCounts

open Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition WalkOrbit
  WalkTraceLate WalkMean WalkLate CostWalk BlockNext BlockReady BlockSpectrum

variable {n k m t : ℕ} {ν : A n → ℝ} {z : OnAlt.Vector n k} {x s ρ β : ℝ}

def symLaw (hν : IsLaw ν) : Law (A n) :=
  symmetrize (Law.ofMass ν hν.1 hν.2)

theorem symLaw_mass (hν : IsLaw ν) : (symLaw hν).mass = gram ν := by
  rw [symLaw, BlockMix.mass_symmetrize]
  exact congrArg gram (funext fun g => Law.mass_ofMass ν hν.1 hν.2 g)

theorem positive (hν : IsLaw ν) : PositiveDefinite (extend (symLaw hν)) := by
  rw [symLaw, BlockMix.extend_symmetrize]
  exact positiveDefinite_symmetrize _

def mean (hν : IsLaw ν) (m a : ℕ) : ℝ :=
  let h := a / (m+1)
  let e := Fin.castLEEmb (Nat.div_le_self a (m+1))
  (unif (Perm (Fin h))).ex fun g =>
    twistedTrace ((extend (symLaw hν))^m) (viaEmbeddingHom e (g^2))

theorem tensor (hν : IsLaw ν) (m a : ℕ) :
    Nonempty (SquareData m (F n ν a (m+1)) (mean hν m a)) := by
  have h := BlockTensor.square (positive hν) (Fin.castLEEmb (Nat.div_le_self a (m+1)))
    (Nat.mul_div_le a (m+1))
  rw [extend_pow, BlockMix.tuple_trace, mass_power, symLaw_mass] at h
  exact h

def PairData (hν : IsLaw ν) (x ρ β : ℝ) (m t : ℕ) : Prop :=
  let a := WalkLate.level β m t
  let p := power (gram ν) m 1
  ∃ W : ℕ → ℝ, (∀ k, 0 ≤ W k) ∧
    (∀ k, k < a / (m+1) → Even k →
      Nonempty (Counts n (Real.log n) ρ x p a (a-t) k W (W k))) ∧
    Nonempty (Counts n (Real.log n) ρ x p a (a-t) (a / (m+1)) W (mean hν m a))

def Input (hν : IsLaw ν) (x ρ : ℝ) (t : ℕ) : Prop :=
  let i := index x
  let β := Block.beta i ρ x
  let T := sizes i ρ x t
  ∀ m, d i ≤ m → m < M i → F n ν (T m) m ≤ 3/2 → PairData hν x ρ β m (T m)

theorem raw (hν : IsLaw ν) (counts : Input hν x ρ t) : Raw ν x ρ t := by
  intro m hd hm htr
  obtain ⟨W, hp, matchings, ⟨squares⟩⟩ := counts m hd hm htr
  exact ⟨⟨W, _, hp, matchings, squares, (tensor hν m _).some⟩⟩

theorem data (hn : Diameter250.Room n) (h : Ready z x s t ν) (hl : 0.524 ≤ ρ)
    (counts : Input h.law x ρ t) : Data ν x ρ t :=
  BlockSpectrum.data hn h hl (raw h.law counts)

end Six.BlockCounts
end
end

section
/- Six/BlockDelete.lean -/
/-! # Removing the h places

Paper.tex 1667–1675. A representative of each cycle recovers every
deleted entry. The identity is treated separately when extending a tuple.
-/

namespace Six.BlockDelete
noncomputable section
open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkTraceLate
    WalkCondition WalkOrbit BlockCounts

set_option maxHeartbeats 120000
variable {n h a t m : ℕ} {ν : A n → ℝ} {ρ : ℝ}

def letters (σ : A n) := (univ.filter (fun i : Fin n => σ.val i = i)).card

theorem count (σ : A n) (t : ℕ) :
    (∑ w : Tuple n t, if σ • w = w then (1 : ℝ) else 0) =
      ((letters σ).descFactorial t : ℝ) := by
  rw [letters, ← WalkCard.card_tuples_in, sum_boole]
  congr 2
  ext w
  simp only [mem_filter, mem_univ, true_and]
  exact Function.Embedding.ext_iff

theorem extend_desc (r t l : ℕ) (ht : t ≤ l) :
    r.descFactorial l ≤ r.descFactorial t * r ^ (l-t) := by
  induction ht with
  | refl => simp
  | @step k h ih =>
    rw [Nat.descFactorial_succ, Nat.succ_sub h, pow_succ, ← mul_assoc, mul_comm (r-k)]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

theorem indicator (hν : IsLaw ν) (m t : ℕ) :
    fixedTuples t ((extend (symLaw hν))^m) = F n ν t m := by
  rw [extend_pow, BlockMix.tuple_trace, BlockSpectrum.mass_power, symLaw_mass]
  rfl

theorem falling (ν : A n → ℝ) (m t : ℕ) :
    F n ν t m = ∑ σ, power (gram ν) m σ * ((letters σ).descFactorial t : ℝ) := by
  unfold F fixedTrace
  exact sum_congr rfl fun σ _ => congrArg (power (gram ν) m σ * ·) (count σ t)

def Few (ν : A n → ℝ) (m : ℕ) (ρ : ℝ) : Prop :=
  ∀ g : A n, g ≠ 1 → power (gram ν) m g ≠ 0 → (letters g : ℝ) < (n : ℝ) ^ ρ

theorem extend_upper (hn : 1 ≤ (n : ℝ)) (hν : IsLaw ν)
    (hf : Few ν m ρ) (ht : t ≤ n) (htr : F n ν t m ≤ 3/2) (l : ℕ) :
    F n ν l m ≤ 3/2 * (n : ℝ) ^ (ρ * ((l-t : ℕ) : ℝ)) +
      power (gram ν) m 1 * (n : ℝ) ^ l := by
  have np := zero_lt_one.trans_le hn
  let q := power (gram ν) m
  have law : IsLaw q := power_law (gram_law hν) m
  rcases le_total l t with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (law.1 _) (by positivity))
    rw [← indicator hν] at htr ⊢
    exact (((positive hν).pow m).fixedTuples_mono h ht).trans htr
  rw [Real.rpow_mul_natCast np.le]
  let c := ((n : ℝ) ^ ρ) ^ (l - t)
  have upper (σ : A n) :
      q σ * ((letters σ).descFactorial l : ℝ) ≤
      q σ * ((letters σ).descFactorial t : ℝ) * c +
        (if σ = 1 then q 1 * (n:ℝ)^l else 0) := by
    by_cases hσ : σ = 1
    · subst σ
      rw [ite_eq_left rfl]
      apply le_add_of_nonneg_of_le (mul_nonneg
        (mul_nonneg (law.1 _) (Nat.cast_nonneg _)) (by unfold c; positivity))
      apply mul_le_mul_of_nonneg_left _ (law.1 _)
      have hn' : letters (1 : A n) ≤ n := by simp [letters]
      exact_mod_cast (Nat.descFactorial_le_pow _ l).trans (Nat.pow_le_pow_left hn' _)
    rw [ite_eq_right hσ, add_zero, mul_assoc]
    by_cases hq : q σ = 0
    · simp [hq]
    apply mul_le_mul_of_nonneg_left _ (law.1 _)
    have hh : ((letters σ).descFactorial l : ℝ) ≤
        ((letters σ).descFactorial t : ℝ) * (letters σ : ℝ) ^ (l-t) := by
      exact_mod_cast extend_desc (letters σ) t l h
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hf σ hσ hq).le _) (Nat.cast_nonneg _))
  have hsum := sum_le_sum (s := univ) (fun σ _ => upper σ)
  rw [sum_add_distrib, ← Finset.sum_mul, sum_ite_eq', ite_eq_left (mem_univ _)] at hsum
  rw [falling] at htr ⊢
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_right htr (by unfold c; positivity)) le_rfl)

theorem remove (hn : 1 ≤ (n : ℝ)) {μ : Law (Perm (Fin n))} (pd : PositiveDefinite μ)
    (ha : a ≤ n) (e : Fin h ↪ Fin a) (χ : Perm (Fin h)) :
    twistedTrace μ (viaEmbeddingHom e χ) ≤
      (n:ℝ)^χ.numCycles * fixedTuples (a-h) μ := by
  have hha : h ≤ a := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨R, hR, long⟩ := exists_long_cycles χ (m := χ.numCycles) le_rfl
  rw [Fintype.card_fin] at long
  refine (twistedTrace_le_of_cycles pd _ (R.map e) (t := a-h) (by omega) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ fixedTuples_nonneg)
  · rw [Fintype.card_fin]
    by_cases hp : h = 0
    · omega
    let _ : Nonempty (Quotient (Perm.SameCycle.setoid χ)) :=
      ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have cyc_pos : 0 < χ.numCycles := χ.numCycles_eq_card_quotient ▸ Nat.card_pos
    have hh := Nat.le_of_mul_le_mul_left long cyc_pos
    refine (show a ≤ a-h + h by omega).trans (Nat.add_le_add_left (hh.trans ?_) _)
    refine card_le_card_of_injOn e (fun i hi => ?_) e.injective.injOn
    obtain ⟨r, hr, cycle⟩ : ∃ r ∈ R, χ.SameCycle r i := by simpa using hi
    simpa using ⟨r, hr, sameCycle_viaEmbeddingHom cycle⟩
  · rw [card_map]
    exact pow_le_pow_right₀ hn hR

theorem small (hn : 1 ≤ (n : ℝ)) (hν : IsLaw ν) (hf : Few ν m ρ)
    (ht : t ≤ a) (ha : a ≤ n) (htr : F n ν t m ≤ 3/2)
    (e : Fin h ↪ Fin a) (χ : Perm (Fin h)) :
    twistedTrace ((extend (symLaw hν))^m) (viaEmbeddingHom e χ) ≤
      (n:ℝ) ^ (χ.numCycles : ℝ) *
        (3 / 2 * (n:ℝ) ^ (ρ * (((a - t) - h : ℕ) : ℝ)) +
          power (gram ν) m 1 * (n:ℝ) ^ ((a:ℝ) - h)) := by
  have hha : h ≤ a := by simpa using Fintype.card_le_of_embedding e
  rw [Real.rpow_natCast, ← Nat.cast_sub hha, Real.rpow_natCast,
    show a - t - h = a - h - t by omega]
  apply (remove hn ((positive hν).pow m) ha e χ).trans
  rw [indicator]
  exact mul_le_mul_of_nonneg_left (extend_upper hn hν hf (ht.trans ha) htr _) (by positivity)

end
end Six.BlockDelete
end

section
/- Six/BlockFibres.lean -/
/-!
# The two finite cycle distributions (paper.tex 1640–1675)

We sample two independent matchings or square one uniform permutation.
Conditioning on the number of cycles recovers the recurrence in WalkMean.
The choice of smaller indices can depend on the permutation. On each
fibre we use the indices of a point with at least the conditional mean.
-/

namespace Six.BlockFibres

noncomputable section
open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit WalkMean BlockCounts

set_option maxHeartbeats 220000

variable {n h a m t : ℕ} {ν : A n → ℝ} {ρ x : ℝ}

def matchLaw (h : ℕ) : Law (Perm (Fin h)) :=
  (unif (Perm (Fin h))).cond fun τ => τ^2 = 1 ∧ ∀ i, τ i ≠ i

def pairs (h : ℕ) := matchLaw h * matchLaw h

def squares (h : ℕ) := (unif (Perm (Fin h))).map (fun g => g^2)

def price (hν : IsLaw ν) (m : ℕ) (ha : h ≤ a) (χ : Perm (Fin h)) : ℝ :=
  twistedTrace ((extend (symLaw hν))^m) (viaEmbeddingHom (Fin.castLEEmb ha) χ)

def W (hν : IsLaw ν) (m a h : ℕ) : ℝ :=
  if ha : h ≤ a then (pairs h).ex (price hν m ha) else 0

theorem W_nonneg (hν : IsLaw ν) (m a h : ℕ) : 0 ≤ W hν m a h := by
  unfold W
  split
  · exact Law.ex_nonneg _ _ fun _ => twistedTrace_nonneg _
  · exact le_rfl

def admissible (h b k : ℕ) := Even k ∧ k < h ∧ h ≤ k + (b+1)

def PairBound (a h b : ℕ) (w : ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ l r, admissible h b l ∧ admissible h b r ∧
    z ≤ exp (2 * b * log (exp 1 * a / b)) * √(w l * w r)

def Generating (μ : Law (Perm (Fin h))) : Prop :=
  ∀ u : ℝ, 1 ≤ u →
    (μ.ex fun χ => u ^ ((χ.numCycles : ℝ) / 2)) ≤
      ∏ i ∈ range h, (1 + (u - 1) / ((i : ℝ) + 1))

theorem count (hn : 1 ≤ (n : ℝ)) (hν : IsLaw ν) (hf : BlockDelete.Few ν m ρ)
    (ht : t ≤ a) (ha : a ≤ n) (htr : WalkTraceLate.F n ν t m ≤ 3/2)
    (hh : h ≤ a) (μ : Law (Perm (Fin h))) (hg : Generating μ)
    (hp : ∀ χ : Perm (Fin h), (a:ℝ)/(log n)^2 ≤ χ.numCycles →
      PairBound a h χ.numCycles (W hν m a) (price hν m hh χ)) :
    Nonempty (Counts n (log n) ρ x (power (gram ν) m 1) a (a-t) h
      (W hν m a) (μ.ex (price hν m hh))) := by
  classical
  let c : Perm (Fin h) → ℕ := fun χ => χ.numCycles
  let q := μ.map c
  let f := price hν m hh
  let v := fun b => (μ.cond (c · = b)).ex f
  have rep (b : ℕ) (hb : b ∈ q.support) : ∃ χ, c χ = b ∧ v b ≤ f χ := by
    have hpos : 0 < μ.pr (c · = b) := by
      obtain ⟨χ, hχ, eq⟩ := Law.mem_support_map.mp hb
      exact Law.pr_pos_iff.mpr ⟨χ,hχ,eq⟩
    obtain ⟨χ,hχ,hle⟩ := (μ.cond (c · = b)).exists_mem_ex_le f
    exact ⟨χ, ((Law.mem_support_cond hpos).mp hχ).2, hle⟩
  have large (b : ℕ) : ∃ l r, b ∈ q.support → (a:ℝ)/(log n)^2 ≤ b →
      admissible h b l ∧ admissible h b r ∧
        v b ≤ exp (2 * b * log (exp 1 * a / b)) * √(W hν m a l * W hν m a r) := by
    by_cases H : b ∈ q.support ∧ (a:ℝ)/(log n)^2 ≤ b
    · obtain ⟨χ,eq,le⟩ := rep b H.1
      subst b
      obtain ⟨l,r,hl,hr,bnd⟩ := hp χ H.2
      exact ⟨l,r,fun _ _ => ⟨hl,hr,le.trans bnd⟩⟩
    exact ⟨0,0,fun hb he => (H ⟨hb,he⟩).elim⟩
  choose left right both using large
  refine ⟨⟨q.support,q.mass,v,fun b _ => q.mass_nonneg b,q.sum_support_mass,
    ?_,h,fun i => (i:ℝ)+1,le_rfl,fun _ _ => le_rfl,?_,?_,left,right,
    fun b hb hhi => (both b hb hhi).1,fun b hb hhi => (both b hb hhi).2.1,
    fun b hb hhi => (both b hb hhi).2.2⟩⟩
  · rw [← q.ex_eq_sum_support v]
    exact (μ.ex_ex_cond c (fun _ => f)).symm
  · intro u hu
    rw [← q.ex_eq_sum_support (fun b => u ^ ((b:ℝ)/2))]
    exact (Law.ex_map ..).trans_le (hg u hu)
  · intro b hb _
    obtain ⟨χ,eq,le⟩ := rep b hb
    subst b
    exact le.trans (BlockDelete.small hn hν hf ht ha htr (Fin.castLEEmb hh) χ)

end
end Six.BlockFibres
end

section
/- Six/BlockOrbit.lean -/
/-! Counting in the two-matching estimate of paper.tex 1640–1657.
We conjugate the second matching on all h places, retaining singleton
places throughout. The fibres of the product of the two centralizers
inject into the centralizer of the target permutation. -/

namespace Six.BlockOrbit
open Finset Equiv Equiv.Perm GroupDiameter Babai.Alt Six.WalkCondition Six.BlockFibres
noncomputable section
section Group
variable {G : Type} [Group G] [Fintype G]

abbrev cent (x : G) := Subgroup.centralizer ({x} : Set G)
def prod (a b : G) (p : cent a × cent b) : G := (p.1 : G) * p.2

theorem fibre_card (a b u : G) :
    Nat.card {p : cent a × cent b // prod a b p = u} ≤ Nat.card (cent (a⁻¹ * b)) := by
  classical
  let Y := {p : cent a × cent b // prod a b p = u}
  cases isEmpty_or_nonempty Y with
  | inl he =>
    change Nat.card Y ≤ _
    simp
  | inr he =>
    obtain ⟨r⟩ := he
    have eq (p : Y) : (r.val.1 : G)⁻¹ * (p.val.1 : G) =
        (r.val.2 : G) * (p.val.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact p.property.trans r.property.symm
    have mem (p : Y) : (r.val.1 : G)⁻¹ * (p.val.1 : G) ∈ cent (a⁻¹ * b) := by
      have ha : (r.val.1 : G)⁻¹ * (p.val.1 : G) ∈ cent a :=
        (cent a).mul_mem ((cent a).inv_mem r.val.1.property) p.val.1.property
      have hb : (r.val.1 : G)⁻¹ * (p.val.1 : G) ∈ cent b := by
        rw [eq p]
        exact (cent b).mul_mem r.val.2.property ((cent b).inv_mem p.val.2.property)
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        ((Subgroup.mem_centralizer_singleton_iff.mp ha).inv_right.mul_right
          (Subgroup.mem_centralizer_singleton_iff.mp hb))
    let f : Y → cent (a⁻¹ * b) := fun p => ⟨_, mem p⟩
    apply Nat.card_le_card_of_injective f
    intro p q hpq
    have e : (r.val.1 : G)⁻¹ * (p.val.1 : G) = (r.val.1 : G)⁻¹ * (q.val.1 : G) :=
      congrArg Subtype.val hpq
    have h1 := mul_left_cancel e
    rw [eq p, eq q] at e
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext (inv_injective (mul_left_cancel e))))

def avg (F : G → ℝ) (a b : G) : ℝ :=
  (unif G).ex (fun u => F (a⁻¹ * (u * b * u⁻¹)))

/-- Conjugation by a product of centralizer elements gives the requested
cycle type. All other terms in the mean are nonnegative. -/
theorem count (a b : G) (F : G → ℝ) (hpos : ∀ x, 0 ≤ F x)
    (hconj : ∀ u x, F (u * x * u⁻¹) = F x) :
    (Nat.card (cent a) : ℝ) * Nat.card (cent b) * F (a⁻¹ * b) ≤
      (Fintype.card G : ℝ) * Nat.card (cent (a⁻¹ * b)) * avg F a b := by
  classical
  let P := cent a × cent b
  let : Fintype P := Fintype.ofFinite _
  let c (u : G) := (univ.filter (fun p : P => prod a b p = u)).card
  have hc (u : G) : c u ≤ Nat.card (cent (a⁻¹ * b)) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, c] using fibre_card a b u
  have hsum : Nat.card (cent a) * Nat.card (cent b) = ∑ u, c u := by
    rw [← Nat.card_prod]
    change Nat.card P = _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact card_eq_sum_card_fiberwise (s := univ) (f := prod a b) (t := univ)
      (fun _ _ => mem_univ _)
  let f := fun u : G => F (a⁻¹ * (u * b * u⁻¹))
  have hf (p : P) : f (prod a b p) = F (a⁻¹ * b) := by
    let x : G := p.1
    let y : G := p.2
    have ha : Commute x a := Subgroup.mem_centralizer_singleton_iff.mp p.1.property
    have hb : Commute y b := Subgroup.mem_centralizer_singleton_iff.mp p.2.property
    change F (a⁻¹ * (x * y * b * (x * y)⁻¹)) = _
    rw [mul_assoc x y b, hb.eq, ← mul_assoc x b y, mul_inv_rev, mul_assoc (x * b),
      mul_inv_cancel_left, ← mul_assoc a⁻¹, ← mul_assoc a⁻¹ x b, ← ha.inv_right.eq, mul_assoc x a⁻¹, hconj]
  have hpoint (u : G) :
      (c u : ℝ) * F (a⁻¹ * b) ≤ (Nat.card (cent (a⁻¹ * b)) : ℝ) * f u := by
    by_cases h : c u = 0
    · rw [h, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (hpos _)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have he : prod a b p = u := (mem_filter.mp hp).2
    rw [show f u = F (a⁻¹ * b) from he ▸ hf p]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc u)) (hpos _)
  rw [← Nat.cast_mul, hsum, Nat.cast_sum, Finset.sum_mul]
  refine (sum_le_sum (fun u _ => hpoint u)).trans_eq ?_
  rw [← Finset.mul_sum, sum_eq_card_mul_ex_unif f]
  unfold avg
  rw [mul_left_comm, ← mul_assoc]

/-- This average depends only on the two individual conjugacy classes. -/
theorem avg_conj {F : G → ℝ} (hconj : ∀ u x, F (u * x * u⁻¹) = F x)
    {a b a' b' : G} (ha : IsConj a a') (hb : IsConj b b') :
    avg F a' b' = avg F a b := by
  obtain ⟨p, rfl⟩ := isConj_iff.mp ha
  obtain ⟨q, rfl⟩ := isConj_iff.mp hb
  let e := (Equiv.mulLeft p⁻¹).trans (Equiv.mulRight q)
  unfold avg
  rw [← ex_unif_equiv e (fun u => F (a⁻¹ * (u * b * u⁻¹)))]
  apply Law.ex_congr
  intro u
  change _ = F (a⁻¹ * (p⁻¹ * u * q * b * (p⁻¹ * u * q)⁻¹))
  rw [← hconj p (a⁻¹ * (p⁻¹ * u * q * b * (p⁻¹ * u * q)⁻¹))]
  congr 1
  group

end Group

end
end Six.BlockOrbit
end

section
/- Six/BlockCentral.lean -/
/-!
# Centralizer estimates for two-match counting (paper.tex 1643–1656)

A commuting permutation is determined by the image of one point per cycle.
For an involution the exact centralizer formula gives a factorial for its
fixed points and another for the unordered two-cycles.
-/

namespace Six.BlockCentral
open Classical Equiv Equiv.Perm Nat

variable {h u : ℕ}

theorem upper (χ : Perm (Fin h)) :
    Fintype.card (Subgroup.centralizer ({χ} : Set (Perm (Fin h)))) ≤ h ^ χ.numCycles := by
  let Q := Quotient (SameCycle.setoid χ)
  let C := Subgroup.centralizer ({χ} : Set (Perm (Fin h)))
  let enc : C → Q → Fin h := fun g q => g.val q.out
  have inj : Function.Injective enc := by
    intro α β eq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let q : Q := Quotient.mk _ x
    have hq : χ.SameCycle q.out x := Quotient.exact (Quotient.out_eq q)
    obtain ⟨k,hk⟩ := hq
    have swap (γ : C) : γ.val x = (χ^k) (enc γ q) := by
      have comm : Commute γ.val χ := Subgroup.mem_centralizer_singleton_iff.mp γ.property
      exact (congrArg γ.val hk.symm).trans
        (congrArg (fun g : Perm (Fin h) => g q.out) (comm.zpow_right k).eq)
    rw [swap α,swap β,eq]
  rw [← Nat.card_eq_fintype_card, χ.numCycles_eq_card_quotient]
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective enc inj

theorem lower (χ : Perm (Fin h)) (hsq : χ^2=1) (hc : χ.support.card = 2*u) :
    (h-2*u)! * 2^u * u ! ≤ Fintype.card (Subgroup.centralizer ({χ} : Set (Perm (Fin h)))) := by
  have ht := cycleType_of_pow_prime_eq_one hsq
  have hs := χ.sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, hc] at hs
  have eq : χ.cycleType = Multiset.replicate u 2 := by
    rwa [show χ.cycleType.card = u by omega] at ht
  rw [← Nat.card_eq_fintype_card, nat_card_centralizer, Fintype.card_fin, χ.sum_cycleType, hc,
    eq, Multiset.prod_replicate]
  cases u with
  | zero => simp
  | succ u =>
    rw [Multiset.toFinset_replicate, ite_eq_right (Nat.succ_ne_zero _), Finset.prod_singleton,
      Multiset.count_replicate_self]

end Six.BlockCentral
end

section
/- Six/BlockFactorial.lean -/
/-!
The factorial estimate for two matchings in paper.tex 1643–1656.
We use all h places, so b counts singleton cycles as well.
-/

namespace Six.BlockFactorial

open Real

/-- At fixed even sum the product of the factorials is smallest in the middle. -/
theorem balanced_factorial {f g b : ℕ} (h : f + g = b + b) :
    b.factorial * b.factorial ≤ f.factorial * g.factorial := by
  have hc := Nat.choose_le_middle g (f + g)
  rw [show (f + g) / 2 = b by omega] at hc
  apply le_of_mul_le_mul_left _ (Nat.choose_pos (show g ≤ f + g by omega))
  calc
    _ ≤ (f + g).choose b * (b.factorial * b.factorial) := Nat.mul_le_mul_right _ hc
    _ = (f + g).factorial := by rw [h, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
    _ = _ := by rw [← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]

theorem matching_factorial (u v : ℕ) :
    (u + v).factorial ≤ 2 ^ (u + v) * u.factorial * v.factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial u v]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

/-- The exponential series gives the needed factorial estimate without asymptotics. -/
theorem power_bound {h a b : ℕ} (hb : 0 < b) (hha : h ≤ a) :
    (h : ℝ)^b ≤ (exp 1 * a / b)^b * (b.factorial : ℝ) := by
  have hp : 0 < (b : ℝ) := by exact_mod_cast hb
  have hq := Real.pow_div_factorial_le_exp (b : ℝ) hp.le b
  have hf : 0 < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hr := (div_le_iff₀ hf).mp hq
  have he : exp (b : ℝ) = exp 1 ^ b := by rw [← Real.exp_nat_mul, mul_one]
  rw [he] at hr
  rw [div_pow, mul_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hp b)).mpr
  calc
    _ ≤ (a : ℝ)^b * (exp 1 ^ b * (b.factorial : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hha) _) hr
        (by positivity) (by positivity)
    _ = _ := by ring

theorem factorial_bound_pos {h a b u v : ℕ} (hb : 0 < b) (hbh : b ≤ h) (hha : h ≤ a)
    (huv : u + v = h - b) (hu : 2 * u ≤ h) (hv : 2 * v ≤ h) :
    (h.factorial : ℝ) * (h : ℝ)^b ≤ exp (2 * b * log (exp 1 * a / b)) *
      (((h - 2 * u).factorial * 2^u * u.factorial : ℕ) : ℝ) *
      (((h - 2 * v).factorial * 2^v * v.factorial : ℕ) : ℝ) := by
  have hab : 0 < a := hb.trans_le (hbh.trans hha)
  have hq : 0 < exp 1 * a / b := by positivity
  have he : exp (2 * b * log (exp 1 * a / b)) = ((exp 1 * a / b)^b)^2 := by
    rw [mul_assoc, two_mul, exp_add, Real.exp_nat_mul, Real.exp_log hq, pow_two]
  have hd : (h.factorial : ℝ) ≤ ((h - b).factorial : ℝ) * (h : ℝ)^b := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hbh).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow h b))
  have hm : (h - b).factorial * b.factorial^2 ≤
      ((h - 2 * u).factorial * 2^u * u.factorial) *
      ((h - 2 * v).factorial * 2^v * v.factorial) := by
    rw [← huv, pow_two]
    apply (Nat.mul_le_mul (matching_factorial u v) (balanced_factorial
      (f := h - 2 * u) (g := h - 2 * v) (b := b) (by omega))).trans
    rw [pow_add]
    exact le_of_eq (by ring)
  rw [he, mul_assoc]
  calc
    _ ≤ ((h - b).factorial : ℝ) * ((h : ℝ)^b)^2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ ((h - b).factorial : ℝ) * ((exp 1 * a / b)^b * (b.factorial : ℝ))^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (power_bound hb hha) 2) (by positivity)
    _ = ((exp 1 * a / b)^b)^2 * (((h - b).factorial : ℝ) * (b.factorial : ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)

theorem factorial_bound {h a b u v : ℕ} (hb : 2 ≤ b) (hbh : b ≤ h) (hha : h ≤ a)
    (huv : u + v = h - b) (hu : 2 * u ≤ h) (hv : 2 * v ≤ h) :
    (h.factorial : ℝ) * (h : ℝ)^b ≤ exp (2 * b * log (exp 1 * a / b)) *
      (((h - 2 * u).factorial * 2^u * u.factorial : ℕ) : ℝ) *
      (((h - 2 * v).factorial * 2^v * v.factorial : ℕ) : ℝ) :=
  factorial_bound_pos (by omega) hbh hha huv hu hv

end Six.BlockFactorial
end

section
/- Six/BlockPath.lean -/
/-!
# Balanced factorizations by two involutions

At a designated vertex of a cycle, delete the first edge, split the
shorter cycle and restore the deleted edge in the matching which leaves
its other endpoint free. Conjugating exchanges the two matching sizes.
For disjoint cycles orient the imbalances in opposite directions.
See paper.tex, lines 1642–1656.
-/

namespace Six.BlockSplit
open Equiv Equiv.Perm Finset

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {σ τ α β γ δ : Perm X}

theorem card_involution (ha : α ^ 2 = 1) :
    α.support.card = α.cycleType.card * 2 := by
  have h := α.sum_cycleType.symm
  rw [cycleType_of_pow_prime_eq_one ha, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_id] at h
  exact h

theorem involution_isConj (ha : α^2 = 1) (hb : β^2 = 1)
    (he : α.support.card = β.support.card) : IsConj α β := by
  apply isConj_of_cycleType_eq
  have h : α.cycleType.card = β.cycleType.card := by
    rw [card_involution ha, card_involution hb] at he
    omega
  exact (cycleType_of_pow_prime_eq_one ha).trans
    ((congrArg (fun n => Multiset.replicate n 2) h).trans
      (cycleType_of_pow_prime_eq_one hb).symm)

/-- The edge count is the number of vertices minus the number of
nontrivial components. Each edge contributes twice to the support sum. -/
structure Pair (σ α β : Perm X) : Prop where
  prod : α * β = σ
  left : α ^ 2 = 1
  right : β ^ 2 = 1
  sub_left : α.support ⊆ σ.support
  sub_right : β.support ⊆ σ.support
  total : α.support.card + β.support.card + 2 * σ.cycleType.card = 2 * σ.support.card

namespace Pair

theorem support_eq (p : Pair σ α β) : α.support ∪ β.support = σ.support := by
  apply le_antisymm (Finset.union_subset p.sub_left p.sub_right)
  exact p.prod ▸ support_mul_le α β

theorem rev_eq (p : Pair σ α β) : β * σ = β * α * β⁻¹ := by
  have h : β⁻¹ = β := inv_eq_of_mul_eq_one_right (by rw [← pow_two, p.right])
  rw [h, mul_assoc, p.prod]

theorem rev_card (p : Pair σ α β) : (β * σ).support.card = α.support.card := by
  rw [p.rev_eq, card_support_conj]

theorem rev (p : Pair σ α β) : Pair σ β (β * σ) := by
  refine ⟨?_, p.right, ?_, p.sub_right, ?_, ?_⟩
  · rw [← mul_assoc, ← pow_two, p.right, one_mul]
  · rw [p.rev_eq, conj_pow, p.left, mul_one, mul_inv_cancel]
  · exact (support_mul_le β σ).trans (union_subset p.sub_right (Subset.refl _))
  · rw [p.rev_card, add_comm β.support.card]
    exact p.total

theorem join (p : Pair σ α β) (q : Pair τ γ δ) (hd : Perm.Disjoint σ τ) :
    Pair (σ * τ) (α * γ) (β * δ) := by
  have dis {f g : Perm X} (hf : f.support ⊆ σ.support) (hg : g.support ⊆ τ.support) :
      Perm.Disjoint f g :=
    disjoint_iff_disjoint_support.mpr (hd.disjoint_support.mono hf hg)
  have hac := dis p.sub_left q.sub_left
  have hbd := dis p.sub_right q.sub_right
  have hbc := dis p.sub_right q.sub_left
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc α γ β, ← hbc.commute.eq, ← mul_assoc, p.prod,
      mul_assoc, q.prod]
  · rw [hac.commute.mul_pow, p.left, q.left, mul_one]
  · rw [hbd.commute.mul_pow, p.right, q.right, mul_one]
  · rw [hac.support_mul, hd.support_mul]
    exact union_subset_union p.sub_left q.sub_left
  · rw [hbd.support_mul, hd.support_mul]
    exact union_subset_union p.sub_right q.sub_right
  · rw [hd.cycleType_mul, Multiset.card_add, hac.card_support_mul, hbd.card_support_mul,
      hd.card_support_mul]
    have := p.total
    have := q.total
    omega

end Pair

def Balanced (σ : Perm X) : Prop :=
  ∃ α β, Pair σ α β ∧ α.support.card ≤ β.support.card ∧ β.support.card ≤ α.support.card + 2

private theorem orient (p : Pair σ α β) (h₁ : α.support.card ≤ β.support.card + 2)
    (h₂ : β.support.card ≤ α.support.card + 2) : Balanced σ := by
  rcases le_total α.support.card β.support.card with h | h
  · exact ⟨_, _, p, h, h₂⟩
  · exact ⟨_, _, p.rev, by rw [p.rev_card]; exact h, by rw [p.rev_card]; exact h₁⟩

/-- The smaller matching of a single cycle may leave any prescribed
vertex of the cycle fixed. -/
theorem path (σ : Perm X) (hc : IsCycle σ) (x : X) (hx : x ∈ σ.support) :
    ∃ α β, Pair σ α β ∧ α.support.card ≤ β.support.card ∧
      β.support.card ≤ α.support.card + 2 ∧ α x = x := by
  have hne := mem_support.mp hx
  by_cases h2 : σ (σ x) = x
  · have he : σ = swap x (σ x) := hc.eq_swap_of_apply_apply_eq_self hne h2
    have hsize : σ.support.card = 2 :=
      (congrArg (fun g : Perm X => g.support.card) he).trans (card_support_swap hne.symm)
    refine ⟨1, σ, ⟨one_mul _, one_pow _, ?_, by simp, Subset.refl _, ?_⟩,
      by simp, by simp [hsize], rfl⟩
    · calc
        σ^2 = (swap x (σ x))^2 := congrArg (fun g : Perm X => g^2) he
        _ = 1 := by simp [pow_two]
    · simp [hc.cycleType, hsize]
  let τ := swap x (σ x) * σ
  have hτ : τ.support = σ.support.erase x := by
    rw [show τ = swap x (σ x) * σ from rfl, support_swap_mul_eq _ _ h2,
      sdiff_singleton_eq_erase]
  have hyt : σ x ∈ τ.support := by
    rw [hτ]
    exact mem_erase.mpr ⟨hne, apply_mem_support.mpr hx⟩
  have hct : IsCycle τ := hc.swap_mul hne h2
  obtain ⟨α, β, p, hα, hβ, hy⟩ := path τ hct (σ x) hyt
  have hτs : τ.support ⊆ σ.support := hτ ▸ erase_subset _ _
  have hxt : x ∉ τ.support := by rw [hτ]; simp
  have hdis : Perm.Disjoint (swap x (σ x)) α := by
    rw [disjoint_iff_disjoint_support, support_swap hne.symm]
    apply Finset.disjoint_left.mpr
    intro z hz hαz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxt (p.sub_left hαz)
    · exact (mem_support.mp hαz) hy
  have hadd := hdis.card_support_mul
  rw [card_support_swap hne.symm] at hadd
  have q : Pair σ (swap x (σ x) * α) β := by
    refine ⟨?_, ?_, p.right, ?_, p.sub_right.trans hτs, ?_⟩
    · rw [mul_assoc, p.prod]
      unfold τ
      simp [← mul_assoc]
    · rw [hdis.commute.mul_pow, p.left, mul_one]
      simp [pow_two]
    · rw [hdis.support_mul, support_swap hne.symm]
      refine union_subset ?_ (p.sub_left.trans hτs)
      exact insert_subset hx (singleton_subset_iff.mpr (apply_mem_support.mpr hx))
    · have hc' := p.total
      rw [hct.cycleType, Multiset.card_singleton, hτ, card_erase_of_mem hx] at hc'
      rw [hc.cycleType, Multiset.card_singleton, hadd]
      have := hc.two_le_card_support
      omega
  refine ⟨β, β * σ, q.rev, ?_, ?_, notMem_support.mp (fun hb => hxt (p.sub_right hb))⟩
  · rw [q.rev_card, hadd]
    omega
  · rw [q.rev_card, hadd]
    omega
termination_by σ.support.card
decreasing_by exact card_support_swap_mul hne

theorem balanced (σ : Perm X) : Balanced σ := by
  induction σ using cycle_induction_on with
  | base_one =>
    exact ⟨1, 1, ⟨mul_one _, one_pow _, one_pow _, Subset.refl _, Subset.refl _, by simp⟩,
      le_rfl, Nat.le_add_right _ _⟩
  | base_cycles σ hc =>
    obtain ⟨x, hx⟩ := hc.nonempty_support
    obtain ⟨α, β, p, hα, hβ, _⟩ := path σ hc x hx
    exact ⟨α, β, p, hα, hβ⟩
  | induction_disjoint σ τ hd _ hσ hτ =>
    obtain ⟨α, β, p, hα, hβ⟩ := hσ
    obtain ⟨γ, δ, q, hγ, hδ⟩ := hτ
    have h₁ := (disjoint_iff_disjoint_support.mpr
      (hd.disjoint_support.mono p.sub_left q.rev.sub_left)).card_support_mul
    have h₂ := (disjoint_iff_disjoint_support.mpr
      (hd.disjoint_support.mono p.sub_right q.rev.sub_right)).card_support_mul
    rw [q.rev_card] at h₂
    exact orient (p.join q.rev hd) (by omega) (by omega)

end Six.BlockSplit
end

section
/- Six/BlockSplit.lean -/
/-!
# Admissible support lengths for the two matchings

The support union is exact, so replacing the original set by the support
discards precisely the singleton cycles. See paper.tex, lines 1640–1656.
-/

namespace Six.BlockSplit

open Equiv Equiv.Perm BlockFibres

theorem split {h : ℕ} (χ : Perm (Fin h)) (hb : 2 ≤ χ.numCycles) :
    ∃ α β : Perm (Fin h), χ = α⁻¹ * β ∧ α^2 = 1 ∧ β^2 = 1 ∧
      α.support ∪ β.support = χ.support ∧
      α.support.card + β.support.card = 2 * (h - χ.numCycles) ∧
      α.support.card ≤ β.support.card + 2 ∧ β.support.card ≤ α.support.card + 2 ∧
      admissible h χ.numCycles α.support.card ∧ admissible h χ.numCycles β.support.card := by
  obtain ⟨α, β, p, hα, hβ⟩ := balanced χ
  have hcycles := χ.numCycles_eq_card_cycleType_add
  rw [Fintype.card_fin] at hcycles
  have hcard := χ.support.card_le_univ
  rw [Fintype.card_fin] at hcard
  have htotal := p.total
  have hinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right (by rw [← pow_two, p.left])
  refine ⟨α, β, by rw [hinv, p.prod], p.left, p.right, p.support_eq, by omega, by omega, hβ,
    ⟨?_, by omega, by omega⟩, ⟨?_, by omega, by omega⟩⟩
  · exact even_iff_two_dvd.mpr (two_dvd_card_support p.left)
  · exact even_iff_two_dvd.mpr (two_dvd_card_support p.right)

end Six.BlockSplit
end

section
/- Six/BlockCS.lean -/
/-!
# Cauchy–Schwarz for matching laws

In paper.tex 1656–1659 the two matching laws may have different sets of
active places. Their cross term is a Hilbert–Schmidt inner product.
-/

namespace Six.BlockCS

noncomputable section
open scoped ComplexOrder
open Real UnitaryRep Finset Matrix Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit BlockCounts BlockFibres

set_option maxHeartbeats 240000

variable {n h a l r : ℕ} {ν : A n → ℝ}

theorem compose (L : Fin l ↪ Fin h) (S : Fin h ↪ Fin a) (χ : Perm (Fin l)) :
    viaEmbeddingHom S (viaEmbeddingHom L χ) = viaEmbeddingHom (L.trans S) χ := by
  apply Equiv.ext
  intro i
  by_cases! hs : ∃ j, S j = i
  · obtain ⟨j,rfl⟩ := hs
    rw [viaEmbeddingHom_apply_image]
    by_cases! hl : ∃ k, L k = j
    · obtain ⟨k,rfl⟩ := hl
      rw [viaEmbeddingHom_apply_image]
      exact (viaEmbeddingHom_apply_image (L.trans S) χ k).symm
    rw [viaEmbeddingHom_of_ne χ hl, viaEmbeddingHom_of_ne χ (fun k hk => hl k (S.injective hk))]
  rw [viaEmbeddingHom_of_ne _ hs, viaEmbeddingHom_of_ne χ (fun k => hs (L k))]

theorem conjugate (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (χ τ : Perm (Fin h)) :
    price hν m hh (τ * χ * τ⁻¹) = price hν m hh χ := by
  rw [price,price,map_mul,map_mul,map_inv]
  exact twistedTrace_permCongr (viaEmbeddingHom (Fin.castLEEmb hh) τ)
    (viaEmbeddingHom (Fin.castLEEmb hh) χ)

theorem places (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (L : Fin l ↪ Fin h)
    (hl : l ≤ a) (χ : Perm (Fin l)) :
    price hν m hh (viaEmbeddingHom L χ) = price hν m hl χ := by
  let S := L.trans (Fin.castLEEmb hh)
  let R := Fin.castLEEmb hl
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair R S R.injective S.injective
  have eq : viaEmbeddingHom S χ = τ * viaEmbeddingHom R χ * τ⁻¹ := by
    rw [← viaEmbeddingHom_conj hτ, mul_inv_cancel_right]
  rw [price,compose,eq]
  exact twistedTrace_permCongr τ (viaEmbeddingHom R χ)

theorem reverse (l : ℕ) (f : Perm (Fin l) → ℝ) :
    ((matchLaw l).ex fun α => f α⁻¹) = (matchLaw l).ex f := by
  let P := fun α : Perm (Fin l) => α ^ 2 = 1 ∧ ∀ i, α i ≠ i
  let μ := unif (Perm (Fin l))
  by_cases hp : 0 < μ.pr P
  · apply Law.ex_congr_support
    intro α ha
    have hh : P α := ((Law.mem_support_cond hp).mp ha).2
    exact congrArg f (inv_eq_of_mul_eq_one_right (by rw [← pow_two, hh.1]))
  have eq : matchLaw l = μ := Law.cond_of_pr_eq_zero (le_antisymm (not_lt.mp hp) (μ.pr_nonneg P))
  rw [eq]
  exact ex_unif_equiv (Equiv.inv _) f

def U (n a : ℕ) (L : Fin l ↪ Fin a) : Matrix (Tuple n a) (Tuple n a) ℂ :=
  ∑ α, ((matchLaw l).mass α : ℂ) • reorder n a (viaEmbeddingHom L α)

theorem cross (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (L : Fin l ↪ Fin h) (R : Fin r ↪ Fin h) :
    ((matchLaw l).ex fun α => (matchLaw r).ex fun β =>
      price hν m hh ((viaEmbeddingHom L α)⁻¹ * viaEmbeddingHom R β)) =
    (transform (tuples n a) ((extend (symLaw hν))^m) *
      ((U n a (L.trans (Fin.castLEEmb hh)))ᴴ * U n a (R.trans (Fin.castLEEmb hh)))).trace.re := by
  simp only [price, twistedTrace_eq_trace, map_mul, map_inv, compose, U,
    (matchLaw l).ex_eq_sum_mass, (matchLaw r).ex_eq_sum_mass, conjTranspose_sum,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, UnitaryRep.apply_inv,
    sum_mul, smul_mul_assoc, mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem diagonal (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a) (L : Fin l ↪ Fin h) :
    W hν m a l = (transform (tuples n a) ((extend (symLaw hν))^m) *
      ((U n a (L.trans (Fin.castLEEmb hh)))ᴴ * U n a (L.trans (Fin.castLEEmb hh)))).trace.re := by
  have hl : l ≤ a := le_trans (by simpa using Fintype.card_le_of_embedding L) hh
  rw [← cross, W, dite_eq_left hl, pairs, GroupDiameter.ex_mul, ← reverse]
  refine Law.ex_congr _ fun α => Law.ex_congr _ fun β => ?_
  rw [← map_inv, ← map_mul, places hν m hh L hl]

theorem matrix_bound {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (X Y : Matrix ι ι ℂ) :
    (A * (Xᴴ * Y)).trace.re ≤ √((A * (Xᴴ * X)).trace.re * (A * (Yᴴ * Y)).trace.re) := by
  have eq (U V : Matrix ι ι ℂ) : (A * (Uᴴ * V)).trace =
      ((U * A.sqrt)ᴴ * (V * A.sqrt)).trace := by
    rw [conjTranspose_mul, conjTranspose_sqrt, ← Matrix.mul_assoc _ V A.sqrt, Matrix.mul_assoc A.sqrt,
      trace_mul_comm _ A.sqrt, ← Matrix.mul_assoc A.sqrt A.sqrt, ha.sqrt_mul_self]
  rw [eq,eq,eq]
  let P := X * A.sqrt
  let Q := Y * A.sqrt
  refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_frobeniusNorm Pᴴ Q).trans_eq ?_)
  rw [frobeniusNorm_conjTranspose]
  change P.frobeniusNorm * Q.frobeniusNorm =
    √(RCLike.re (Pᴴ * P).trace * RCLike.re (Qᴴ * Q).trace)
  rw [← frobeniusNorm_sq_eq_re_trace, ← frobeniusNorm_sq_eq_re_trace, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _))]

theorem bound (hν : IsLaw ν) (m : ℕ) {a h l r : ℕ} (hh : h ≤ a)
    (L : Fin l ↪ Fin h) (R : Fin r ↪ Fin h) :
    ((matchLaw l).ex fun α => (matchLaw r).ex fun β =>
      price hν m hh ((viaEmbeddingHom L α)⁻¹ * viaEmbeddingHom R β)) ≤
    √(W hν m a l * W hν m a r) := by
  rw [cross, diagonal hν m hh L, diagonal hν m hh R]
  exact matrix_bound (((positive hν).pow m) (tuples n a)) _ _

end
end Six.BlockCS
end

section
/- Six/BlockSplitBound.lean -/
/-!
# The two-matching price

Paper.tex lines 1640–1659. The centralizer argument includes the singleton
cycles. Each matching may have a different set of active places.
-/

namespace Six.BlockSplitBound

noncomputable section
open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit BlockCounts BlockFibres BlockOrbit

set_option maxHeartbeats 240000

variable {n h a : ℕ} {ν : A n → ℝ}

theorem numeric (hh : h ≤ a) {χ α β : Perm (Fin h)} (hc : 2 ≤ χ.numCycles)
    (ha : α^2 = 1) (hb : β^2 = 1)
    (ht : α.support.card + β.support.card = 2 * (h - χ.numCycles)) :
    (Fintype.card (Perm (Fin h)) : ℝ) * Nat.card (cent χ) ≤
      exp (2 * χ.numCycles * log (exp 1 * a / χ.numCycles)) *
      ((Nat.card (cent α) : ℝ) * Nat.card (cent β)) := by
  classical
  let u := α.cycleType.card
  let v := β.cycleType.card
  have hu : α.support.card = 2*u := (BlockSplit.card_involution ha).trans (Nat.mul_comm _ _)
  have hv : β.support.card = 2*v := (BlockSplit.card_involution hb).trans (Nat.mul_comm _ _)
  have hua : α.support.card ≤ h := by simpa only [Fintype.card_fin] using α.support.card_le_univ
  have hvb : β.support.card ≤ h := by simpa only [Fintype.card_fin] using β.support.card_le_univ
  have hc' : χ.numCycles ≤ h := by simpa only [Nat.card_fin] using χ.numCycles_le_card
  have hf := BlockFactorial.factorial_bound (u := u) (v := v) hc hc' hh
    (by omega) (by omega) (by omega)
  rw [Fintype.card_perm, Fintype.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← mul_assoc]
  have h1 : (Fintype.card (cent χ) : ℝ) ≤ (h:ℝ)^χ.numCycles := by
    exact_mod_cast BlockCentral.upper χ
  exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg h.factorial)).trans (hf.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (BlockCentral.lower α ha hu))
      (exp_pos _).le) (Nat.cast_le.mpr (BlockCentral.lower β hb hv))
        (Nat.cast_nonneg _) (by positivity)))

theorem trace_bound (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a)
    {χ α β : Perm (Fin h)} (hc : 2 ≤ χ.numCycles)
    (he : χ = α⁻¹ * β) (ha : α^2 = 1) (hb : β^2 = 1)
    (ht : α.support.card + β.support.card = 2 * (h - χ.numCycles))
    (avg_le : avg (price hν m hh) α β ≤
      √(W hν m a α.support.card * W hν m a β.support.card)) :
    price hν m hh χ ≤ exp (2 * χ.numCycles * log (exp 1 * a / χ.numCycles)) *
      √(W hν m a α.support.card * W hν m a β.support.card) := by
  have hnum := numeric hh hc ha hb ht
  have hc1 : 0 < (Nat.card (cent α) : ℝ) := by exact_mod_cast Nat.card_pos
  have hc2 : 0 < (Nat.card (cent β) : ℝ) := by exact_mod_cast Nat.card_pos
  have horb := BlockOrbit.count α β (price hν m hh) (fun _ => twistedTrace_nonneg _)
    (fun u x => BlockCS.conjugate hν m hh x u)
  rw [← he] at horb
  apply le_of_mul_le_mul_left _ (mul_pos hc1 hc2)
  exact horb.trans ((mul_le_mul hnum avg_le
    (Law.ex_nonneg _ _ fun _ => twistedTrace_nonneg _) (by positivity)).trans_eq
    (by ring))

end
end Six.BlockSplitBound
end

section
/- Six/BlockMatch.lean -/
/-! The matching law of paper.tex 1641–1656, including the empty matching. -/

namespace Six.BlockFactorial

open Equiv Six.BlockFibres

/-- Reversing an even ordered set supplies a perfect matching. -/
theorem matching_exists {l : ℕ} (hl : Even l) :
    ∃ τ : Perm (Fin l), τ^2 = 1 ∧ ∀ i, τ i ≠ i := by
  refine ⟨Fin.revPerm, ?_, ?_⟩
  · rw [pow_two]
    apply Equiv.ext
    intro i
    exact Fin.rev_rev i
  · intro i hi
    obtain ⟨k, hk⟩ := hl
    have he : i.rev.val = i.val := congrArg Fin.val hi
    rw [Fin.val_rev] at he
    omega

theorem match_mem_iff {l : ℕ} (hl : Even l) {τ : Perm (Fin l)} :
    τ ∈ (matchLaw l).support ↔ τ^2 = 1 ∧ ∀ i, τ i ≠ i := by
  rw [matchLaw, Law.mem_support_cond (pr_unif_pos (matching_exists hl))]
  exact and_iff_right (mem_support_unif τ)

theorem match_mem {l : ℕ} (hl : Even l) {τ : Perm (Fin l)}
    (hτ : τ ∈ (matchLaw l).support) : τ^2 = 1 ∧ ∀ i, τ i ≠ i :=
  (match_mem_iff hl).mp hτ

end Six.BlockFactorial
end

section
/- Six/BlockAverage.lean -/
/-! Average over randomly relabelled matching supports, paper.tex 1642–1657. -/
namespace Six.BlockOrbit
open Finset Equiv Equiv.Perm GroupDiameter Babai.Alt Six.WalkCondition Six.BlockFibres
noncomputable section

variable {h l r a n : ℕ} {ν : A n → ℝ}

theorem match_conj {α : Perm (Fin h)} (ha : α ^ 2 = 1) (hl : α.support.card = l)
    (L : Fin l ↪ Fin h) (he : Even l) {σ : Perm (Fin l)}
    (hs : σ ∈ (matchLaw l).support) : IsConj α (viaEmbeddingHom L σ) := by
  obtain ⟨hsq,hfree⟩ := BlockFactorial.match_mem he hs
  refine BlockSplit.involution_isConj ha (by rw [← map_pow, hsq, map_one]) ?_
  have eq : (viaEmbeddingHom L σ).support = univ.map L := by
    ext i
    rw [mem_support, Finset.mem_map]
    constructor
    · intro hi
      by_contra hn
      exact hi (viaEmbeddingHom_of_ne σ (fun j hj => hn ⟨j,mem_univ _,hj⟩))
    · rintro ⟨j,_,rfl⟩
      rw [viaEmbeddingHom_apply_image]
      exact L.injective.ne (hfree j)
  rw [eq, Finset.card_map, Finset.card_univ, Fintype.card_fin, hl]

theorem avg_bound (hν : IsLaw ν) (m : ℕ) (hh : h ≤ a)
    {α β : Perm (Fin h)} (ha : α ^ 2 = 1) (hb : β ^ 2 = 1)
    (hl : α.support.card = l) (hr : β.support.card = r)
    (el : Even l) (er : Even r) (L : Fin l ↪ Fin h) (R : Fin r ↪ Fin h) :
    avg (price hν m hh) α β ≤ Real.sqrt (W hν m a l * W hν m a r) := by
  let F := price hν m hh
  have hc : ∀ u x, F (u * x * u⁻¹) = F x := fun u x => BlockCS.conjugate hν m hh x u
  let A := matchLaw l
  let B := matchLaw r
  let U := unif (Perm (Fin h))
  let f := fun (σ : Perm (Fin l)) (τ : Perm (Fin r)) (u : Perm (Fin h)) =>
    F ((viaEmbeddingHom L σ)⁻¹ * (u * viaEmbeddingHom R τ * u⁻¹))
  have hmean : (A.ex fun σ => B.ex fun τ => U.ex (f σ τ)) = avg F α β := by
    refine Eq.trans ?_ (A.ex_const _)
    apply A.ex_congr_support
    intro σ hσ
    refine Eq.trans ?_ (B.ex_const _)
    apply B.ex_congr_support
    intro τ hτ
    exact avg_conj hc (match_conj ha hl L el hσ) (match_conj hb hr R er hτ)
  change avg F α β ≤ _
  rw [← hmean]
  have shuffle : (A.ex fun σ => B.ex fun τ => U.ex (f σ τ)) =
      (U.ex fun u => A.ex fun σ => B.ex fun τ => f σ τ u) := by
    refine Eq.trans ?_ (A.ex_comm U (fun σ u => B.ex fun τ => f σ τ u))
    exact A.ex_congr (fun σ => B.ex_comm U (fun τ u => f σ τ u))
  rw [shuffle]
  apply U.ex_le_const
  intro u
  let R' := R.trans u.toEmbedding
  have eq (τ : Perm (Fin r)) : u * viaEmbeddingHom R τ * u⁻¹ = viaEmbeddingHom R' τ := by
    rw [← viaEmbeddingHom_conj (e := R) (e' := R') (τ := u) (fun _ => rfl), mul_inv_cancel_right]
  simp only [f, eq]
  exact BlockCS.bound hν m hh L R'

end
end Six.BlockOrbit
end

section
/- Six/BlockInput.lean -/
/-!
# Supplying the cycle recurrence

Paper.tex 1640–1675. The local walk information used here consists only of
the bound on the number of fixed letters, the old trace and the bounds on
tuple size. The outstanding permutation arguments are independent of the
state and the schedule.
-/

namespace Six.BlockInput

open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit WalkTraceLate WalkMean CostWalk BlockNext BlockReady BlockSpectrum
  BlockCounts BlockFibres

noncomputable section
variable {n k t : ℕ} {ν : A n → ℝ} {z : OnAlt.Vector n k} {x s ρ : ℝ}

structure Facts (n : ℕ) : Prop where
  matching : ∀ h, Even h → Generating (pairs h)
  square : ∀ h, Generating (squares h)
  split : ∀ {ν : A n → ℝ} (hν : IsLaw ν) (m : ℕ) {a h : ℕ} (_ha : a ≤ n)
    (hh : h ≤ a) (χ : Perm (Fin h)), 2 ≤ χ.numCycles →
      PairBound a h χ.numCycles (W hν m a) (price hν m hh χ)

theorem combine {a m : ℕ} (hn : Diameter250.Room n) (hν : IsLaw ν)
    (hf : BlockDelete.Few ν m ρ) (ht : t ≤ a) (ha : a ≤ n)
    (hl : log (n : ℝ) ^ 4 ≤ a) (htr : F n ν t m ≤ 3/2) (facts : Facts n) :
    let p := power (gram ν) m 1
    ∃ w : ℕ → ℝ, (∀ k, 0 ≤ w k) ∧
      (∀ k, k < a / (m+1) → Even k →
        Nonempty (Counts n (log n) ρ x p a (a-t) k w (w k))) ∧
      Nonempty (Counts n (log n) ρ x p a (a-t) (a / (m+1)) w (mean hν m a)) := by
  have many : 2 ≤ (a:ℝ)/(log n)^2 := by
    have plus := hn.plus
    have big : 2 ≤ log (n:ℝ)^2 := by nlinarith only [hn.long]
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by nlinarith only [big] : 2 * log (n:ℝ)^2 ≤ log (n:ℝ)^4) hl
  have bound {h : ℕ} (hh : h ≤ a) (χ : Perm (Fin h)) (hb : (a:ℝ)/(log n)^2 ≤ χ.numCycles) :
      PairBound a h χ.numCycles (W hν m a) (price hν m hh χ) :=
    facts.split hν m ha hh χ (by exact_mod_cast many.trans hb)
  have hk := Nat.div_le_self a (m+1)
  refine ⟨W hν m a, W_nonneg hν m a, ?_, ?_⟩
  · intro k small even
    have hka := small.le.trans hk
    rw [show W hν m a k = (pairs k).ex (price hν m hka) from dite_eq_left hka]
    exact BlockFibres.count hn.one.le hν hf ht ha htr hka _ (facts.matching k even) (bound hka)
  · have eq : mean hν m a = (squares (a / (m+1))).ex (price hν m hk) :=
      (Law.ex_map ..).symm
    rw [eq]
    exact BlockFibres.count hn.one.le hν hf ht ha htr hk _ (facts.square _) (bound hk)

theorem derived (hn : Diameter250.Room n) (h : Ready z x s t ν)
    (hl : 0.524 ≤ ρ) (few : ∀ m ≤ M (index x), BlockDelete.Few ν m ρ)
    (facts : Facts n) : Input h.law x ρ t := by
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
  have ht4 : log (n:ℝ) ^ 4 ≤ t := by
    apply log_fourth (by linarith only [hn.long]) h.lower (Nat.cast_pos.mpr h.pos)
    rw [h.level, Block.level, div_mul_cancel₀ _ hn.plus.ne']
  intro m hd hm htr
  let a := WalkLate.level (Block.beta i ρ x) m (T m)
  have hnu (r : Fin 4) : nu r ≤ 3 := by fin_cases r <;> norm_num [nu]
  have ha : (a:ℝ) ≤ n := by
    refine le_trans (BlockAux.aux_bounds i (t := T) hb hB hcut (sizes_step i ρ x t) hd hm).2.le ?_
    exact (mul_le_mul_of_nonneg_right (hnu i) (Nat.cast_nonneg _)).trans (by exact_mod_cast ht)
  have hta : T m ≤ a := Nat.le_add_right _ _
  have hmono := BlockRound.block_mono_ceil (t := T) hd hb
    (fun j hj hj' => sizes_step i ρ x t j hj (hj'.trans hm))
  have h4 := ht4.trans (Nat.cast_le.mpr (he.ge.trans (hmono.trans hta)))
  exact combine hn h.law (few m hm.le) hta (Nat.cast_le.mp ha) h4 htr facts

end
end Six.BlockInput
end

section
/- Six/BlockMatching.lean -/
/-!
# The cycle generating function for two perfect matchings

Paper.tex 1640–1664.  Hold the first matching fixed, and remove one
of its edges.  In the second matching either this edge reappears, or
deleting the two endpoints joins their mates.  The mate of the first
endpoint and the smaller matching are independent uniform choices.
-/

namespace Six.BlockMatching

noncomputable section
open Finset Equiv Equiv.Perm Real BlockFibres
variable {X : Type}

abbrev Matching (X : Type) := {g : Perm X // g ^ 2 = 1 ∧ ∀ x, g x ≠ x}

abbrev Rest (a b : X) := {x : X // x ≠ a ∧ x ≠ b}

theorem twice (g : Matching X) (x : X) : g.val (g.val x) = x := by
  rw [← mul_apply, ← sq, g.property.1, one_apply]

def mkMatch (f : X → X) (h : ∀ x, f (f x) = x) (k : ∀ x, f x ≠ x) : Matching X :=
  ⟨⟨f, f, h, h⟩, by rw [sq]; ext x; exact h x, k⟩

variable {a b : X}

theorem rev (g : Matching X) (h : g.val a = b) : g.val b = a :=
  h ▸ twice g a

theorem keeps (g : Matching X) (h : g.val a = b) (x : Rest a b) :
    g.val x ≠ a ∧ g.val x ≠ b :=
  ⟨fun e => x.property.2 (g.val.injective (e.trans (rev g h).symm)),
    fun e => x.property.1 (g.val.injective (e.trans h.symm))⟩

def trim (g : Matching X) (h : g.val a = b) : Matching (Rest a b) :=
  mkMatch (fun x => ⟨g.val x, keeps g h x⟩)
    (fun x => Subtype.ext (twice g x))
    (fun x e => g.property.2 x (congrArg Subtype.val e))

variable [DecidableEq X]

def withEdge (_hab : a ≠ b) (g : Matching (Rest a b)) (x : X) : X :=
  if hx : x ≠ a ∧ x ≠ b then (g.val ⟨x,hx⟩).val else swap a b x

theorem withEdge_rest (hab : a ≠ b) (g : Matching (Rest a b)) (x : Rest a b) :
    withEdge hab g x = (g.val x).val := dite_eq_left x.property

theorem withEdge_left (hab : a ≠ b) (g : Matching (Rest a b)) :
    withEdge hab g a = b := by simp [withEdge]

theorem withEdge_right (hab : a ≠ b) (g : Matching (Rest a b)) :
    withEdge hab g b = a := by simp [withEdge]

def extend (hab : a ≠ b) (g : Matching (Rest a b)) : Matching X := by
  refine mkMatch (withEdge hab g) ?_ ?_
  · intro x
    by_cases ha : x = a
    · rw [ha, withEdge_left, withEdge_right]
    by_cases hb : x = b
    · rw [hb, withEdge_right, withEdge_left]
    let z : Rest a b := ⟨x,ha,hb⟩
    change withEdge hab g (withEdge hab g z.val) = z.val
    rw [withEdge_rest, withEdge_rest, twice]
  · intro x
    by_cases ha : x = a
    · rw [ha, withEdge_left]
      exact hab.symm
    by_cases hb : x = b
    · rw [hb, withEdge_right]
      exact hab
    let z : Rest a b := ⟨x,ha,hb⟩
    exact fun e => g.property.2 z (Subtype.ext ((withEdge_rest hab g z).symm.trans e))

theorem ext_left (hab : a ≠ b) (g : Matching (Rest a b)) :
    (extend hab g).val a = b := withEdge_left hab g

theorem ext_rest (hab : a ≠ b) (g : Matching (Rest a b)) (x : Rest a b) :
    (extend hab g).val x = (g.val x).val := withEdge_rest hab g x

theorem ext_trim (hab : a ≠ b) (g : Matching X) (h : g.val a = b) :
    extend hab (trim g h) = g := by
  apply Subtype.ext
  ext x
  by_cases ha : x = a
  · rw [ha, ext_left, h]
  by_cases hb : x = b
  · rw [hb, rev _ (ext_left hab _), rev _ h]
  exact ext_rest hab (trim g h) ⟨x,ha,hb⟩

theorem trim_ext (hab : a ≠ b) (g : Matching (Rest a b)) :
    trim (extend hab g) (ext_left hab g) = g := by
  apply Subtype.ext
  ext x
  exact ext_rest hab g x

def flip (b p : X) (g : Matching X) : Matching X :=
  mkMatch (fun x => swap b p (g.val (swap b p x)))
    (fun x => by simp only [swap_apply_self, twice])
    (fun x h => g.property.2 (swap b p x) ((swap b p).injective (by simpa using h)))

theorem flip_twice (b p : X) (g : Matching X) : flip b p (flip b p g) = g := by
  apply Subtype.ext
  ext x
  change swap b p (swap b p (g.val (swap b p (swap b p x)))) = g.val x
  simp

theorem flip_left (hab : a ≠ b) (p : {x : X // x ≠ a}) (g : Matching X) :
    (flip b p g).val a = swap b p (g.val a) := by
  change swap b p (g.val (swap b p a)) = _
  rw [swap_apply_of_ne_of_ne hab p.property.symm]

def put (hab : a ≠ b) (p : {x : X // x ≠ a}) (g : Matching (Rest a b)) :=
  flip b p (extend hab g)

theorem mate (hab : a ≠ b) (p : {x : X // x ≠ a}) (g : Matching (Rest a b)) :
    (put hab p g).val a = p.val := by
  rw [put, flip_left hab p, ext_left, swap_apply_left]

def edgeEquiv (hab : a ≠ b) :
    {x : X // x ≠ a} × Matching (Rest a b) ≃ Matching X :=
  Equiv.ofBijective (fun q => put hab q.1 q.2) (by
    constructor
    · rintro ⟨p,g⟩ ⟨q,f⟩ h
      change put hab p g = put hab q f at h
      have hp : p = q := Subtype.ext (by rw [← mate hab p g, h, mate])
      subst q
      have e := congrArg (flip b p) h
      rw [put, put, flip_twice, flip_twice] at e
      have hgf : g = f := by
        apply Subtype.ext
        ext x
        rw [← ext_rest hab g, e, ext_rest]
      rw [hgf]
    · intro g
      let p : {x : X // x ≠ a} := ⟨g.val a, g.property.2 a⟩
      let f := flip b p g
      have hf : f.val a = b := by
        rw [show f = flip b p g from rfl, flip_left hab p]
        exact swap_apply_right b p.val
      refine ⟨⟨p, trim f hf⟩, ?_⟩
      change flip b p (extend hab (trim f hf)) = g
      rw [ext_trim, show f = flip b p g from rfl, flip_twice])



abbrev Orb (g : Perm X) := Quotient (SameCycle.setoid g)
abbrev orbit (g : Perm X) := Quotient.mk (SameCycle.setoid g)

omit [DecidableEq X] in
theorem orbit_step (f : Perm X) (x : X) : orbit f (f x) = orbit f x :=
  Quot.sound (f.sameCycle_apply_self x).symm

theorem orbit_bound [Finite X] (g : Matching X) (h : g.val a = b)
    (hab : a ≠ b) (p : {x : X // x ≠ a}) (q : Matching (Rest a b)) :
    (g.val * (put hab p q).val).numCycles ≤
      ((trim g h).val * q.val).numCycles + (if p.val = b then 2 else 0) := by
  let f := g.val * (put hab p q).val
  let f' := (trim g h).val * q.val
  let tag : Rest a b → Orb f := fun x => orbit f x.val
  have left : f a = g.val p := by
    rw [show f = g.val * (put hab p q).val from rfl, mul_apply, mate]
  have mate' : f p = b := by
    rw [show f = g.val * (put hab p q).val from rfl, mul_apply,
      rev _ (mate hab p q), h]
  have action (x : X) :
      f x = g.val (swap b p ((extend hab q).val (swap b p x))) := rfl
  have step (x : Rest a b) : orbit f (g.val (q.val x).val) = tag x := by
    have hn : (q.val x).val ≠ x.val := fun e => q.property.2 x (Subtype.ext e)
    have hw := orbit_step f x.val
    by_cases hp : x.val = p.val
    · have hw' := orbit_step f b
      rw [show f x.val = b by rw [hp, mate']] at hw
      rw [action, swap_apply_left, ← hp, ext_rest,
        swap_apply_of_ne_of_ne (q.val x).property.2 hn] at hw'
      exact hw'.trans hw
    rw [action, swap_apply_of_ne_of_ne x.property.2 hp, ext_rest] at hw
    by_cases hy : (q.val x).val = p.val
    · rw [hy, swap_apply_right, rev _ h] at hw
      rw [hy, ← left]
      exact (orbit_step f a).trans hw
    rw [swap_apply_of_ne_of_ne (q.val x).property.2 hy] at hw
    exact hw
  have inv (x : Rest a b) : tag (f' x) = tag x := step x
  let lift : Orb f' → Orb f :=
    Quotient.lift tag fun _ _ e => SameCycle.apply_eq_of_invariant e inv
  change f.numCycles ≤ f'.numCycles + _
  rw [numCycles_eq_card_quotient, numCycles_eq_card_quotient]
  by_cases hp : p.val = b
  · rw [ite_eq_left hp, show (2:ℕ) = 1 + 1 from rfl, ← Nat.add_assoc, ← Finite.card_option, ← Finite.card_option]
    apply Nat.card_le_card_of_surjective
      (fun r : Option (Option (Orb f')) => r.elim (orbit f a) (fun s => s.elim (orbit f b) lift))
    rintro ⟨x⟩
    by_cases ha : x = a
    · subst x
      exact ⟨none, rfl⟩
    by_cases hb : x = b
    · subst x
      exact ⟨some none, rfl⟩
    exact ⟨some (some (orbit f' ⟨x,ha,hb⟩)), rfl⟩
  rw [ite_eq_right hp, Nat.add_zero]
  apply Nat.card_le_card_of_surjective lift
  rintro ⟨x⟩
  let z : Rest a b := ⟨p.val,p.property,hp⟩
  by_cases ha : x = a
  · subst x
    refine ⟨orbit f' (trim g h |>.val z), ?_⟩
    change orbit f (g.val p) = orbit f a
    rw [← left, orbit_step]
  by_cases hb : x = b
  · subst x
    refine ⟨orbit f' z, ?_⟩
    change orbit f p = orbit f b
    rw [← mate', orbit_step]
  exact ⟨orbit f' ⟨x,ha,hb⟩, rfl⟩



omit [DecidableEq X] in
theorem card_except [Fintype X] (a : X) [Fintype {x : X // x ≠ a}] :
    Fintype.card {x : X // x ≠ a} = Fintype.card X - 1 := by
  classical
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x => x = a)

theorem card_rest [Fintype X] (hab : a ≠ b) :
    Fintype.card (Rest a b) = Fintype.card X - 2 := by
  let y : {x : X // x ≠ a} := ⟨b,hab.symm⟩
  let e : Rest a b ≃ {x : {x : X // x ≠ a} // x ≠ y} :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩,fun h => x.property.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.val.val,x.val.property,fun h => x.property (Subtype.ext h)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [Fintype.card_congr e, card_except, card_except, Nat.sub_sub]

theorem prob [Fintype X] {u : ℝ} (hab : a ≠ b) [Nonempty {x : X // x ≠ a}] :
    ((unif {x : X // x ≠ a}).ex fun p => if p.val = b then u else 1) =
      1 + (u-1) / ((Fintype.card X - 1 : ℕ) : ℝ) := by
  let y : {x : X // x ≠ a} := ⟨b,hab.symm⟩
  have aux (p : {x : X // x ≠ a}) : (if p.val = b then u else 1) =
      1 + (u - 1) * (if p = y then 1 else 0) := by
    by_cases hp : p.val = b
    · rw [ite_eq_left hp, ite_eq_left (show p = y from Subtype.ext hp)]
      ring
    rw [ite_eq_right hp, ite_eq_right (show p ≠ y from fun e => hp (congrArg Subtype.val e))]
    ring
  simp_rw [aux]
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, pr_unif_eq, card_except]
  ring

theorem weighted_step [Finite X] (g : Matching X) (h : g.val a = b)
    (hab : a ≠ b) (p : {x : X // x ≠ a}) (q : Matching (Rest a b))
    {u : ℝ} (hu : 1 ≤ u) :
    u ^ (((g.val * (put hab p q).val).numCycles : ℝ) / 2) ≤
      u ^ ((((trim g h).val * q.val).numCycles : ℝ) / 2) * (if p.val = b then u else 1) := by
  have h0 : 0 < u := zero_lt_one.trans_le hu
  have hbound := orbit_bound g h hab p q
  by_cases hp : p.val = b
  · rw [ite_eq_left hp] at hbound ⊢
    have aux : ((g.val * (put hab p q).val).numCycles : ℝ) ≤
        (((trim g h).val * q.val).numCycles : ℝ) + 2 := by exact_mod_cast hbound
    refine le_trans (rpow_le_rpow_of_exponent_le hu
      (show ((g.val * (put hab p q).val).numCycles : ℝ) / 2 ≤
        (((trim g h).val * q.val).numCycles : ℝ) / 2 + 1 by linarith only [aux])) ?_
    rw [rpow_add h0, rpow_one]
  rw [ite_eq_right hp, Nat.add_zero] at hbound
  rw [ite_eq_right hp, mul_one]
  exact rpow_le_rpow_of_exponent_le hu
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbound) (by norm_num))

theorem exists_match {m : ℕ} (he : Even m) : Nonempty (Matching (Fin m)) := by
  obtain ⟨k,h⟩ := he
  let e : Fin m ≃ Bool × Fin k := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, two_mul]
    exact h)
  let f (p : Bool × Fin k) := (!p.1,p.2)
  refine ⟨mkMatch (fun x => e.symm (f (e x))) ?_ ?_⟩
  · intro x
    simp [f]
  · intro x hx
    have e' := congrArg e hx
    rw [apply_symm_apply] at e'
    have hh := congrArg Prod.fst e'
    change (!(e x).1) = (e x).1 at hh
    cases (e x).1 <;> simp_all



private theorem prod_step {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 2 ≤ n) :
    (∏ i ∈ range (n-2), (1 + (u-1) / ((i : ℝ)+1))) *
      (1 + (u-1) / ((n-1 : ℕ) : ℝ)) ≤
        ∏ i ∈ range n, (1 + (u-1) / ((i : ℝ)+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k+2-2=k by omega, show k+2-1=k+1 by omega, prod_range_succ,
    prod_range_succ, Nat.cast_succ]
  have h := sub_nonneg.mpr hu
  apply le_mul_of_one_le_right
  · apply mul_nonneg
    · exact prod_nonneg (fun _ _ => by positivity)
    · positivity
  exact le_add_of_nonneg_right (by positivity)

/-- The estimate holds with the first matching fixed on any finite alphabet. -/
theorem uniform {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty (Matching Y)],
      Fintype.card Y = n → ∀ g : Matching Y,
      ((unif (Matching Y)).ex fun f => u ^ (((g.val * f.val).numCycles : ℝ) / 2)) ≤
        ∏ i ∈ range n, (1 + (u-1) / ((i : ℝ)+1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y _ _ _ hn g
    by_cases hz : n = 0
    · rw [hz, range_zero, prod_empty]
      apply Law.ex_le_const
      intro f
      have e := numCycles_le_card (g.val * f.val)
      rw [Nat.card_eq_fintype_card, hn, hz] at e
      rw [Nat.eq_zero_of_le_zero e, Nat.cast_zero, zero_div, Real.rpow_zero]
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ (Nat.pos_of_ne_zero hz) : 0 < Fintype.card Y)
    let b := g.val a
    have hab : a ≠ b := (g.property.2 a).symm
    have h : g.val a = b := rfl
    have hn2 : 2 ≤ n := hn ▸ (Fintype.one_lt_card_iff_nontrivial.mpr ⟨a,b,hab⟩)
    let _ : Nonempty {x : Y // x ≠ a} := ⟨⟨b,hab.symm⟩⟩
    let _ : Nonempty (Matching (Rest a b)) := ⟨trim g h⟩
    let C := ((unif (Matching (Rest a b))).ex fun f =>
      u ^ ((((trim g h).val * f.val).numCycles : ℝ) / 2))
    have hC : C ≤ ∏ i ∈ range (n-2), (1 + (u-1) / ((i : ℝ)+1)) :=
      ih (n-2) (by omega) (by rw [card_rest hab, hn]) (trim g h)
    rw [← ex_unif_equiv (edgeEquiv hab), ex_unif_pair]
    calc
      _ ≤ ((unif {x : Y // x ≠ a}).ex fun p => C * (if p.val = b then u else 1)) := by
        apply Law.ex_mono
        intro p
        unfold C
        rw [← Law.ex_mul_const]
        exact Law.ex_mono _ (fun f => weighted_step g h hab p f hu)
      _ = C * (1 + (u-1) / ((n-1 : ℕ) : ℝ)) := by
        rw [Law.ex_const_mul, prob hab, hn]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hC
        (by have := sub_nonneg.mpr hu; positivity)).trans (prod_step hu hn2)

theorem matching (h : ℕ) (he : Even h) : Generating (pairs h) := by
  intro u hu
  let _ := exists_match he
  rw [pairs, matchLaw, unif_cond_eq_law, GroupDiameter.ex_mul, ex_law]
  apply Law.ex_le_const
  intro g
  rw [ex_law]
  exact uniform hu h (Fintype.card_fin h) g

end
end Six.BlockMatching
end
