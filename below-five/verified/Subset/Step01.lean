import Improved.Marker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Reduction.Fixing
import Reduction.Laws
import Reduction.Nested
import Reduction.Queries
import Reduction.Sections
import Shared.LinearAlgebra.Binomial
import Shared.Probability.Expectation
import Shared.Probability.Product
import Shared.Probability.Uniform

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/Resample.lean -/
/-!
# Uniform resampling over a restriction fibre

For the random grid fix the lists first and take B to be the word ball.
In the prefix argument fix v and D first and restrict each word to vD.
The parameter "act" below is the permutation represented by a word.
Both constructions use the very same joint law, without conditioning on
a successful collision.  The exact diagonal formula uses only the number
of restrictions attained, so it also applies below the volume threshold.
-/

noncomputable section

open Finset
namespace Diameter250.Faster.Independent.Resample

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

variable {B : Finset W}

/-- Every occupied restriction contributes exactly one word's mass. -/
theorem diagonal_exact [DecidableEq V] (hB : B.Nonempty) (f : W → V) :
    (joint (unifOn B hB) f).pr (fun p => p.1 = p.2) = (B.image f).card / (B.card : ℝ) := by
  classical
  let μ := unifOn B hB
  have supp : (μ.map f).support = B.image f := by
    ext v
    simp only [Law.mem_support_map, μ, support_unifOn, mem_image]
  rw [diagonal]
  calc
    _ = (μ.map f).ex (fun v => (1 / (B.card : ℝ)) / (μ.map f).mass v) := by
      rw [Law.ex_map]
      refine μ.ex_congr_support fun x hx => ?_
      rw [support_unifOn] at hx
      rw [mass_unifOn, ite_eq_left hx]
    _ = ∑ _v ∈ (μ.map f).support, 1 / (B.card : ℝ) := by
      rw [Law.ex_eq_sum_support]
      exact sum_congr rfl fun v hv => mul_div_cancel₀ _ (Law.mem_support.mp hv)
    _ = _ := by rw [supp, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem diagonal_le [Fintype V] (hB : B.Nonempty) (f : W → V) :
    (joint (unifOn B hB) f).pr (fun p => p.1 = p.2) ≤ Fintype.card V / (B.card : ℝ) := by
  classical
  rw [diagonal_exact]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

variable {n : ℕ}

/-- Restrict a permutation to the set of all sampled letters. -/
def restrict (act : W → Equiv.Perm (Fin n)) (D : Finset (Fin n)) (w : W) : D ↪ Fin n :=
  ⟨fun i => act w i, fun _ _ e => Subtype.ext ((act w).injective e)⟩

theorem on_letters (hB : B.Nonempty) (act : W → Equiv.Perm (Fin n)) (D : Finset (Fin n)) :
    let π := joint (unifOn B hB) (restrict act D)
    π.IsCoupling (unifOn B hB) (unifOn B hB) ∧
    (∀ p ∈ π.support, p.1 ∈ B ∧ p.2 ∈ B ∧ ∀ i ∈ D, act p.1 i = act p.2 i) ∧
    π.pr (fun p => p.1 = p.2) ≤ (n.descFactorial D.card : ℝ) / B.card ∧
    π.pr (fun p => p.1 = p.2) ≤ (n : ℝ) ^ D.card / B.card := by
  have bound := diagonal_le hB (restrict act D)
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] at bound
  refine ⟨coupling _ _, ?_, bound, bound.trans ?_⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,he⟩ := mem_joint.mp hp
    rw [support_unifOn] at hx hy
    exact ⟨hx,hy,fun i hi => DFunLike.congr_fun he ⟨i,hi⟩⟩
  · rw [← Nat.cast_pow]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _))
      (Nat.cast_nonneg _)

/-- A per-grid form of the energy comparison.  Put the cost of one word
equal to twice its sampled tensor error and include the covariance error
in "loss".  Averaging over the grid keeps the one-word cost uniform. -/
theorem grid_energy [DecidableEq V] (hB : B.Nonempty) (f : W → V)
    (cost : W → ℝ) (c loss : ℝ) (cost0 : ∀ x ∈ B, 0 ≤ cost x) (loss0 : 0 ≤ loss)
    (pay : ∀ x ∈ B, ∀ y ∈ B, f x = f y → x ≠ y → c ≤ cost x + cost y + loss) :
    c * (1 - (B.image f).card / (B.card : ℝ)) ≤ 2 * (unifOn B hB).ex cost + loss := by
  classical
  let μ := unifOn B hB
  let π := joint μ f
  have h : π.ex (fun p => c * (if p.1 ≠ p.2 then 1 else 0)) ≤
      π.ex (fun p => cost p.1 + cost p.2 + loss) := by
    apply π.ex_mono_support
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,e⟩ := mem_joint.mp hxy
    rw [support_unifOn] at hx hy
    change c * (if x ≠ y then 1 else 0) ≤ cost x + cost y + loss
    split_ifs with h
    · rw [mul_one]
      exact pay x hx y hy e h
    · rw [mul_zero]
      exact add_nonneg (add_nonneg (cost0 x hx) (cost0 y hy)) loss0
  have hx : π.ex (fun p => cost p.1) = μ.ex cost :=
    congrArg (fun ν : Law W => ν.ex cost) (coupling μ f).1
  have hy : π.ex (fun p => cost p.2) = μ.ex cost :=
    congrArg (fun ν : Law W => ν.ex cost) (coupling μ f).2
  have he : π.pr (fun p => p.1 ≠ p.2) = 1 - (B.image f).card / (B.card : ℝ) :=
    (π.pr_not (fun p => p.1 = p.2)).trans (congrArg (1 - ·) (diagonal_exact hB f))
  rw [Law.ex_const_mul, ← Law.pr_eq, he, Law.ex_add, Law.ex_add, Law.ex_const, hx, hy,
    ← two_mul] at h
  exact h

/-- A word has an alternative representative with its restriction. -/
def alternative (B : Finset W) (f : W → V) (x : W) : Prop :=
  ∃ y ∈ B, y ≠ x ∧ f y = f x

/-- In a small ball one can use the actual fraction of words with an
alternative.  Every such word has conditional chance at least one half of
changing, regardless of the ambient number of restrictions. -/
theorem alternative_bound (hB : B.Nonempty) (f : W → V) :
    (unifOn B hB).pr (alternative B f) ≤
      2 * (joint (unifOn B hB) f).pr (fun p => p.1 ≠ p.2) := by
  classical
  rw [joint, Law.pr_bind, ← Law.ex_const_mul, Law.pr_eq]
  apply Law.ex_mono_support
  intro x hx
  rw [support_unifOn] at hx
  rw [Law.pr_map]
  split_ifs with h
  · obtain ⟨y,hy,hne,he⟩ := h
    let F := B.filter (fun a => f a = f x)
    have xf : x ∈ F := mem_filter.mpr ⟨hx,rfl⟩
    have yf : y ∈ F := mem_filter.mpr ⟨hy,he⟩
    have h2 : (2:ℝ) ≤ F.card := by
      exact_mod_cast (show 2 ≤ F.card by
        have u := card_le_card (show ({x,y} : Finset W) ⊆ F by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨xf,yf⟩)
        simpa [hne.symm] using u)
    have hh : F.Nonempty := ⟨x,xf⟩
    rw [unifOn_cond B hB (fun y => f y = f x) hh]
    change 1 ≤ 2 * (unifOn F hh).pr (fun y => ¬ x = y)
    rw [Law.pr_not, Law.pr_congr _ (E := fun y => x = y) (F := fun y => y = x)
      (fun _ => eq_comm)]
    change 1 ≤ 2 * (1 - (unifOn F hh).mass x)
    rw [mass_unifOn, ite_eq_left xf]
    have upper : 1 / (F.card : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith only [upper]
  · exact mul_nonneg (by norm_num) (Law.pr_nonneg _ _)

/-- No change of the second draw which preserves agreement and the first
marginal can improve the probability of a different word by more than a
factor of two.  This bound does not require a uniform second marginal. -/
theorem at_most_twice (hB : B.Nonempty) (f : W → V) (π : Law (W × W))
    (fst : π.map Prod.fst = unifOn B hB)
    (agree : ∀ p ∈ π.support, p.2 ∈ B ∧ f p.1 = f p.2) :
    π.pr (fun p => p.1 ≠ p.2) ≤ 2 * (joint (unifOn B hB) f).pr (fun p => p.1 ≠ p.2) := by
  apply le_trans _ (alternative_bound hB f)
  rw [← fst, Law.pr_map]
  exact π.pr_mono_support fun p hp hne =>
    ⟨p.2, (agree p hp).1, hne.symm, (agree p hp).2.symm⟩


end Diameter250.Faster.Independent.Resample
end

/- Sharper/WeightedDiagonal.lean -/
/-!
# Diagonal mass under weighted resampling

Each occupied fibre contributes at most the largest atom of the source law.
-/

noncomputable section

open Finset
namespace Diameter250.Faster.Independent.WeightedDiagonal

variable {W V : Type*}

theorem diagonal_support (μ : Law W) (f : W → V) (m : ℝ) (bound : ∀ w, μ.mass w ≤ m) :
    (Resample.joint μ f).pr (fun z => z.1 = z.2) ≤ (μ.map f).support.card * m := by
  rw [Resample.diagonal]
  calc
    _ ≤ (μ.map f).ex (fun v => m / (μ.map f).mass v) := by
      rw [Law.ex_map]
      exact μ.ex_mono fun w =>
        div_le_div_of_nonneg_right (bound w) ((μ.map f).mass_nonneg (f w))
    _ = ∑ _v ∈ (μ.map f).support, m := by
      rw [Law.ex_eq_sum_support]
      exact sum_congr rfl fun v hv => mul_div_cancel₀ _ (Law.mem_support.mp hv)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem diagonal (μ : Law W) (f : W → V) [Fintype V] (m : ℝ) (bound : ∀ w, μ.mass w ≤ m) :
    (Resample.joint μ f).pr (fun z => z.1 = z.2) ≤ Fintype.card V * m := by
  obtain ⟨w, _⟩ := μ.support_nonempty
  exact (diagonal_support μ f m bound).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      ((μ.mass_nonneg w).trans (bound w)))


end Diameter250.Faster.Independent.WeightedDiagonal
end

/- Sharper/WeightedLetters.lean -/
/-!
# Resampling a weighted permutation law on specified letters

The restriction of an alternating permutation to U is an injection.
A bound on the mass of each permutation therefore controls the collision
probability by the number of injections times that bound.
-/

noncomputable section

open Babai.Alt
namespace Diameter250.Faster.Independent.WeightedLetters

variable {n : ℕ}

def sample (b : Law (A n)) (U : Finset (Fin n)) : Law (A n × A n) :=
  Resample.joint b (Resample.restrict (fun g : A n => g.val) U)

theorem coupling (b : Law (A n)) (U : Finset (Fin n)) :
    (sample b U).IsCoupling b b :=
  Resample.coupling b (Resample.restrict (fun g : A n => g.val) U)

theorem support (b : Law (A n)) (U : Finset (Fin n)) :
    ∀ z ∈ (sample b U).support, z.1 ∈ b.support ∧ z.2 ∈ b.support ∧
      ∀ i ∈ U, z.1.val i = z.2.val i := by
  rintro ⟨x,y⟩ hz
  unfold sample at hz
  obtain ⟨hx,hy,he⟩ := Resample.mem_joint.mp hz
  exact ⟨hx,hy,fun i hi => DFunLike.congr_fun he ⟨i,hi⟩⟩

theorem on_letters (b : Law (A n)) (m : ℝ) (bound : ∀ g, b.mass g ≤ m)
    (U : Finset (Fin n)) :
    let π := sample b U
    π.IsCoupling b b ∧
    (∀ z ∈ π.support, z.1 ∈ b.support ∧ z.2 ∈ b.support ∧ ∀ i ∈ U, z.1.val i = z.2.val i) ∧
    π.pr (fun z => z.1 = z.2) ≤ (n.descFactorial U.card : ℝ) * m ∧
    π.pr (fun z => z.1 = z.2) ≤ (n : ℝ) ^ U.card * m := by
  have h := WeightedDiagonal.diagonal b (Resample.restrict (fun g : A n => g.val) U) m bound
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] at h
  refine ⟨coupling b U, support b U, h, h.trans ?_⟩
  rw [← Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _))
    ((b.mass_nonneg 1).trans (bound 1))


end Diameter250.Faster.Independent.WeightedLetters
end

/- Sharper/Five.lean -/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent

def NeedsMixing {n : ℕ} (S : Finset (A n)) : Prop :=
  ∀ w ∈ ball S ((n:ℝ)^4/(12800*log (n:ℝ)^2)), w ≠ 1 → n < 5*(moved w).card

end Diameter250.Faster.Independent
end

/- Sharper/EntryMix.lean -/
/-!
Section 4 of the note towards-five.tex. Take X to be Tuples n 8000,
R = n^(7/2) and μ the lazy law of Proposition 2.1. A Rayleigh gap for this law
gives the relative pointwise estimate required by Nest.larger. The round count
is explicit and the radius counts all rounds. The contraction-to-law step
also applies without symmetry to any walk with the indicated singular bound.
-/

noncomputable section
open Real Finset Babai Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.EntryMix

section Quadratic
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {B C : Finset G} {μ : Babai.Law B} {ν : Babai.Law C} {ρ : ℝ}

private lemma quadratic (μ : Babai.Law B) (f g : X → ℝ) (t : ℝ) :
    pairing (fun x => f x + t*g x) (μ.act (fun x => f x + t*g x)) =
      pairing f (μ.act f) + t * pairing g (μ.act f) + t * pairing f (μ.act g)
        + t^2 * pairing g (μ.act g) := by
  rw [μ.act_linear]
  simp only [pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A half wait makes the real quadratic form nonnegative. -/
theorem positive_of_wait
    (wait : ∀ (f : X → ℝ) x, μ.act f x = (f x + ν.act f x)/2)
    (f : X → ℝ) : 0 ≤ pairing f (μ.act f) := by
  have h : pairing f (μ.act f) = (energy f + pairing f (ν.act f))/2 := by
    simp only [pairing, energy, wait, ← sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have p := energy_nonneg (fun x => f x + 1*ν.act f x)
  rw [energy_sum] at p
  rw [h]
  linarith only [p, ν.act_energy f]

/-- Use positivity on Pf - ρf to recover the full squared contraction
from the Rayleigh inequality. No diagonalization is needed. -/
theorem damps_of_rayleigh (hr : 0 ≤ ρ)
    (symm : ∀ f g : X → ℝ, pairing f (μ.act g) = pairing (μ.act f) g)
    (pos : ∀ f : X → ℝ, 0 ≤ pairing f (μ.act f))
    (gap : ∀ f : X → ℝ, centered f → pairing f (μ.act f) ≤ ρ * energy f) :
    μ.Damps X (ρ^2) := by
  intro f hf
  have hg := μ.act_centered hf
  have cross : pairing f (μ.act (μ.act f)) = energy (μ.act f) :=
    (symm _ _).trans (pairing_self _)
  rcases hr.eq_or_lt with eq | h
  · subst ρ
    have z := gap _ (hg.add_multiple hf 1)
    rw [quadratic, cross, pairing_self] at z
    linarith only [z, pos f, pos (μ.act f)]
  have z := pos (fun x => μ.act f x + (-ρ)*f x)
  rw [quadratic, cross, pairing_self] at z
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [z, gap _ hg, mul_le_mul_of_nonneg_left (gap f hf) (sq_nonneg ρ)]

end Quadratic

variable {n k m : ℕ} {S : Finset (A n)} {R ρ δ : ℝ}

/-- The spectral assumption already implies a relative law after any number
of repetitions, with no mixing factor concealed in the word radius. -/
theorem powered (hk : k ≤ n) (hR : 0 ≤ R) (hr : 0 ≤ ρ)
    {μ : Babai.Law (ball S R)} (hd : μ.Damps (Tuples n k) (ρ^2)) (m : ℕ) :
    ∃ ν : Babai.Law (ball S ((m:ℝ)*R)), ν.Mixes (Tuples n k) ((n:ℝ)^k * ρ^m) := by
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb hk⟩
  have hp : (0:ℝ) < Fintype.card (Tuples n k) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Fintype.card (Tuples n k):ℝ) ≤ (n:ℝ)^k := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n k
  obtain ⟨ν,hν⟩ := iterate_damping μ hR (sq_nonneg ρ) hd m
  refine ⟨ν, hν.mixes (by positivity) (by positivity) ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Factor exp(-δ) costs at most one round. -/
lemma rounds (hn : 1 ≤ n) (hδ' : δ ≤ 1)
    (budget : (k:ℝ)*log (n:ℝ) ≤ m*δ) :
    (1-δ)^m ≤ ((n:ℝ)^k)⁻¹ := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have a : 1-δ ≤ exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hδ') a m).trans ?_
  rw [← exp_nat_mul, mul_neg, Real.exp_neg]
  apply inv_anti₀ (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp]
  exact budget

theorem level_of_damps (hk : k+2 ≤ n) (hR : 0 ≤ R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {μ : Babai.Law (ball S R)} (hd : μ.Damps (Tuples n k) ((1-δ)^2)) :
    Level S ((⌈11*(k:ℝ)*log (n:ℝ)/δ⌉₊:ℝ)*R) k := by
  let m := ⌈11*(k:ℝ)*log (n:ℝ)/δ⌉₊
  obtain ⟨ν,hν⟩ := powered (by omega) hR (sub_nonneg.mpr hδ') hd m
  refine ⟨hk,ν,hν.weaken ?_⟩
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have e : 11*(k:ℝ)*log (n:ℝ) ≤ m*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have a := rounds (k:=k+10*k) (n:=n) (m:=m) (by omega) hδ'
    (by push_cast; linarith only [e])
  apply (mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)^k by positivity)).trans
  rw [precision, pow_add, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The first step of section 4. With k = 8000 this takes at most
ceil(88000 log n / δ) copies of μ and produces the exact Level input. -/
theorem level_of_lazy_gap (hk : k+2 ≤ n) (hR : 0 ≤ R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {μ ν : Babai.Law (ball S R)}
    (wait : ∀ (f : Tuples n k → ℝ) x, μ.act f x = (f x + ν.act f x)/2)
    (symm : ∀ f g : Tuples n k → ℝ, pairing f (μ.act g) = pairing (μ.act f) g)
    (gap : ∀ f : Tuples n k → ℝ, centered f →
      pairing f (μ.act f) ≤ (1-δ)*energy f) :
    Level S ((⌈11*(k:ℝ)*log (n:ℝ)/δ⌉₊:ℝ)*R) k :=
  level_of_damps hk hR hδ hδ'
    (damps_of_rayleigh (sub_nonneg.mpr hδ') symm (positive_of_wait wait) gap)


section Bounded

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {B : Finset G} {μ : Babai.Law B} {a ε L : ℝ}

/-- A bounded test at a single start point costs a square root of
the number of states. No pointwise relative law is needed. -/
theorem bounded (hd : μ.Damps X a) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (budget : a * Fintype.card X ≤ ε^2)
    {f : X → ℝ} (size : ∀ x, |f x| ≤ L) (x : X) :
    |μ.act f x - Babai.unif f| ≤ ε*L := by
  have : Nonempty X := ⟨x⟩
  have hp : (Fintype.card X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mass : (Fintype.card X:ℝ)*Babai.unif f = ∑ y, f y := by
    rw [Babai.unif, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  let g := fun y => f y - Babai.unif f
  have cg : centered g := by simp [g, centered, sum_sub_distrib, mass]
  have eg : energy g ≤ energy f := by
    have e := energy_sum f (fun _ => 1) (-Babai.unif f)
    have e' : energy g = energy f + 2*(-Babai.unif f)*(∑ y, f y)
        + (-Babai.unif f)^2 * (Fintype.card X:ℝ) := by
      simpa [g, sub_eq_add_neg, pairing, show energy (fun _ : X => 1) =
          (Fintype.card X:ℝ) by simp [energy]] using e
    rw [← mass] at e'
    linarith only [e', mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))
      (sq_nonneg (Babai.unif f))]
  have ef : energy f ≤ (Fintype.card X:ℝ)*L^2 := by
    have h (y : X) : f y ^ 2 ≤ L^2 := by
      rw [← sq_abs (f y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (size y) 2
    simpa [energy] using sum_le_sum (s:=univ) (fun y _ => h y)
  have act : μ.act g x = μ.act f x - Babai.unif f := by
    unfold Babai.Law.act g
    rw [μ.mean_sub, μ.const]
  have hL := (abs_nonneg _).trans (size x)
  rw [← act]
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply (coord_sq (μ.act g) x).trans
  apply (hd g cg).trans
  apply (mul_le_mul_of_nonneg_left (eg.trans ef) ha).trans
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right budget (sq_nonneg _)

end Bounded

section Queries

open Babai.Cube
variable {B : Finset (A n)} {μ : Babai.Law B} {a ε L : ℝ}
  {U : Finset (Fin n)} {p u d : ℕ}

/-- Factor a bounded k-query test through one ordered k-tuple. -/
theorem query (hd : μ.Damps (Tuples n k) a) (hk : k+2 ≤ n)
    (ha : 0 ≤ a) (he : 0 ≤ ε) (budget : a * (n:ℝ)^k ≤ ε^2)
    (hu : U.card ≤ k) {f : Babai.Alt.Sym n → ℝ} (hf : Queries U f) (size : ∀ v, |f v| ≤ L) :
    |μ.mean (fun v => f v.val) - (randomPerm n).mean f| ≤ ε*L := by
  classical
  obtain ⟨V,hv,_,ce⟩ := exists_subsuperset_card_eq (subset_univ U) hu
    (by rw [card_univ, Fintype.card_fin]; omega)
  subst k
  let e := V.equivFin.symm
  let P : Tuples n V.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hA := transitive (n:=n) (k:=V.card) hk
  have hG : MulAction.IsPretransitive (Babai.Alt.Sym n) (Tuples n V.card) := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (A n) x y
    exact ⟨g.val,hg⟩
  choose w hw using (fun y : Tuples n V.card => MulAction.exists_smul_eq (Babai.Alt.Sym n) P y)
  let F (y : Tuples n V.card) := f (w y)
  have q : f = fun v => F (v • P) := by
    ext v
    apply hf
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hv hi⟩
    have b : P j = i := congrArg Subtype.val hj
    rw [← b]
    exact DFunLike.congr_fun (hw (v • P)).symm j
  have card : (Fintype.card (Tuples n V.card):ℝ) ≤ (n:ℝ)^V.card := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n V.card
  rw [randomPerm_mean, q, unif_orbit]
  exact bounded hd ha he ((mul_le_mul_of_nonneg_left card ha).trans budget)
    (f:=F) (fun y => size _) P

/-- A cheaper version of the nested comparison for bounded tests.
With n^k a ≤ ε² this replaces n^k sqrt(a) by ε = n^(k/2) sqrt(a)
in the low-degree term, while preserving the high-degree attenuation. -/
theorem nested (r : Nest.Range n k p u d)
    (hd : μ.Damps (Tuples n k) a) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (budget : a * (n:ℝ)^k ≤ ε^2) (hu : d ≤ k+1-U.card)
    {F : Finset (Fin n) → Babai.Alt.Sym n → ℝ} (hf : ∀ D, Queries U (F D))
    (hL : 0 ≤ L) (size : ∀ D v, |F D v| ≤ L) :
    avg (layer (Fin n) p) (fun T => |avg (above u T) (Nest.discrepancy μ F)|) ≤
      penalty n p u d (ε*L) (2*L) := by
  have low : tiny u d (ε*L) (Nest.discrepancy μ F) := by
    intro I hi
    let q := (u:ℝ)/Fintype.card (Fin n)
    let f (v : Babai.Alt.Sym n) (D : Finset (Fin n)) := F (Nest.rename v D) v
    let φ (v : Babai.Alt.Sym n) := coeff q (onSize u (f v)) I
    have c : (I ∪ U).card ≤ k := (card_union_le _ _).trans (by have := r.degree; omega)
    have b : Bias q := by
      unfold q
      rw [Fintype.card_fin]
      exact probability (r.pos.trans r.ab) r.bn
    have t := query hd r.hk ha he budget c (f:=φ) (Nest.depends q u hf I)
      (fun v => coeff_le b (keep_bound u (fun D => size (Nest.rename v D) v)) I)
    have e : coeff q (onSize u (Nest.discrepancy μ F)) I =
        μ.mean (fun v => φ v.val) - (randomPerm n).mean φ := by
      unfold φ
      rw [← Nest.exchange μ q u (fun v => f v.val), ← Nest.exchange (randomPerm n)]
      unfold coeff Nest.discrepancy onSize f
      simp only [mul_sub, sum_sub_distrib]
    rw [e]
    exact t
  have z := down_average r.pos r.ab (by rw [Fintype.card_fin]; exact r.bn)
    (Nest.magnitude μ size) (by positivity) low
  rwa [Fintype.card_fin] at z


end Queries

end Diameter250.Faster.Independent.EntryMix
end

/- Sharper/BallSizes.lean -/
/-!
Numerical inputs to the random grid and the passage from a fixed degree.
Use `large_ball` at radius n^(7/2) in the large-volume branch. For a
prefix of length p = j - 1 use the two components of `prefix_bounds` as the
range hypothesis in Nest.larger and the ratio bound in its error term.
The width can instead be any diverging w ≤ log n for which the ball
has log volume ≥ √n w log n. This allows thinner grids.
-/

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
open scoped Topology

namespace Diameter250.Faster.Independent.BallSizes

variable {n u : ℕ} {S : Finset (A n)} {R w : ℝ}

def t (n : ℕ) := ⌈(n : ℝ) ^ (49/100 : ℝ)⌉₊
def grid (n : ℕ) (w : ℝ) := ⌊√(n : ℝ) * w / 2⌋₊
def radius (n : ℕ) := (n : ℝ) ^ (7/2 : ℝ)

structure Bounds {n : ℕ} (S : Finset (A n)) (R w : ℝ) (u : ℕ) : Prop where
  threshold : PastThreshold n (t n)
  tlog : (49/100 : ℝ) * log (n : ℝ) ≤ log (t n : ℝ)
  above : 8000 < t n
  fit : 2 * t n ≤ u
  third : 3 * u ≤ n
  lower : w / 4 ≤ (u : ℝ) / √(n : ℝ)
  upper : (u : ℝ) / n ≤ (n : ℝ) ^ (-(1/4 : ℝ))
  prefix_bounds : ∀ p : ℕ, 0 < p → p ≤ t n →
    Nest.Range n 8000 p u 7999 ∧ (p : ℝ) / u ≤ (n : ℝ) ^ (-(1/100 : ℝ))
  matching : (n : ℝ) ^ u / (ball S R).card ≤ (n : ℝ) ^ (-(20 : ℝ))

/-- The exact logarithmic budget for the fibre collision estimate. -/
theorem fibre_budget (hn : Room n) :
    (n : ℝ) ^ u / (ball S R).card ≤ (n : ℝ) ^ (-(20 : ℝ)) ↔
      ((u : ℝ) + 20) * log (n : ℝ) ≤ volume S R := by
  have hp := hn.pos
  have hb := Vtlean.NonVN.card_pos S R
  unfold volume
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div (by positivity) hb.ne', log_pow, log_rpow hp]
  constructor <;> intro h <;> linarith only [h]

private lemma target (hn : Room n) :
    8000 < t n ∧ (49/100 : ℝ) * log (n : ℝ) ≤ log (t n : ℝ) ∧
    (t n : ℝ) ≤ 2 * (n : ℝ) ^ (49/100 : ℝ) ∧ (t n : ℝ) ≤ √(n : ℝ) ∧
    10 ^ 6 * log (n : ℝ) ^ 2 ≤ (t n : ℝ) * log (t n : ℝ) := by
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have wide : (10 : ℝ)^6 ≤ log (n : ℝ)^8 :=
    (show (10 : ℝ)^6 ≤ log (n : ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ L (by decide))
  have big : 10000 ≤ log (n : ℝ)^10 := hn.L.trans (le_self_pow₀ L (by decide))
  have low : (n : ℝ) ^ (49/100 : ℝ) ≤ t n := Nat.le_ceil _
  have one : 1 ≤ (n : ℝ) ^ (49/100 : ℝ) := one_le_rpow hn.one.le (by norm_num)
  have top : (t n : ℝ) ≤ 2 * (n : ℝ) ^ (49/100 : ℝ) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith only [one])
  have pol : log (n : ℝ)^10 ≤ (t n : ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans low)
  have tlog : (49/100 : ℝ) * log (n : ℝ) ≤ log (t n : ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log (rpow_pos_of_pos hn.pos _) low
  refine ⟨?_, tlog, top, ?_, ?_⟩
  · exact_mod_cast (show (8000 : ℝ) < (t n : ℝ) by linarith only [big, pol])
  · rw [sqrt_eq_rpow]
    exact top.trans ((mul_le_mul_of_nonneg_right (by linarith only [big] : 2 ≤ log (n : ℝ)^10)
      (zero_le_one.trans one)).trans (hn.power (by norm_num)))
  · apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg (t n))
      (show 1 ≤ log (t n : ℝ) by linarith only [tlog, hn.L]))
    linarith only [pol, mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n : ℝ)))]

/-- Works at any radius. The only volume input is the budget for the grid. -/
theorem of_budget (hn : Room n) (lo : 8 ≤ w) (hi : w ≤ log (n : ℝ))
    (hvol : ((grid n w : ℝ) + 20) * log (n : ℝ) ≤ volume S R) :
    Bounds S R w (grid n w) := by
  have hp := hn.pos
  have hs : 0 < √(n : ℝ) := by positivity
  have hw : 0 ≤ w := by linarith only [lo]
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have big : 1 ≤ √(n : ℝ) := by
    rw [sqrt_eq_rpow]
    exact one_le_rpow hn.one.le (by norm_num)
  have f : (grid n w : ℝ) ≤ √(n : ℝ) * w / 2 := Nat.floor_le (by positivity)
  have g : √(n : ℝ) * w / 2 < (grid n w : ℝ) + 1 := Nat.lt_floor_add_one _
  have wide := mul_le_mul_of_nonneg_left lo hs.le
  have base : 2 * √(n : ℝ) ≤ (grid n w : ℝ) := by linarith only [g, wide, big]
  have env : 3 * (grid n w : ℝ) ≤ log (n : ℝ) ^ 10 * √(n : ℝ) := by
    have large : 2 ≤ log (n : ℝ)^9 :=
      (show 2 ≤ log (n : ℝ) by linarith only [hn.L]).trans (le_self_pow₀ L (by decide))
    have h : 2 * log (n : ℝ) ≤ log (n : ℝ)^10 := by
      linarith only [mul_le_mul_of_nonneg_right large hn.plus.le]
    linarith only [f, mul_le_mul_of_nonneg_left hi hs.le,
      mul_le_mul_of_nonneg_right h hs.le, mul_nonneg hn.plus.le hs.le]
  rw [sqrt_eq_rpow] at env
  have third : 3 * grid n w ≤ n := by
    have b := hn.power (by norm_num : (1 : ℝ)/2 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    exact_mod_cast (env.trans b)
  obtain ⟨above, tl, top, bound, wideT⟩ := target hn
  have fit : 2 * t n ≤ grid n w := by
    exact_mod_cast (show 2 * (t n : ℝ) ≤ (grid n w : ℝ) by linarith only [base, bound])
  refine ⟨⟨by omega, by omega, wideT⟩, tl, above, fit, third, ?_, ?_, ?_,
    (fibre_budget hn).mpr hvol⟩
  · apply (le_div_iff₀ hs).mpr
    linarith only [g, wide, big]
  · apply (div_le_iff₀ hp).mpr
    rw [← rpow_add_one hp.ne']
    have b := hn.power (by norm_num : (1 : ℝ)/2 + 1/10^12 ≤ -(1/4 : ℝ) + 1)
    linarith only [env, b, Nat.cast_nonneg (α := ℝ) (grid n w)]
  · intro p hpos hle
    have hn' := hn.size
    refine ⟨⟨by omega, by omega, hpos, by omega, by omega, by decide⟩, ?_⟩
    apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < grid n w))).mpr
    apply (Nat.cast_le.mpr hle).trans
    apply top.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left base (rpow_pos_of_pos hp _).le)
    rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add hp]
    norm_num

/-- A convenient sufficient volume estimate with the floor loss included. -/
theorem of_width (hn : Room n) (lo : 8 ≤ w) (hi : w ≤ log (n : ℝ))
    (hvol : √(n : ℝ) * w * log (n : ℝ) ≤ volume S R) :
    Bounds S R w (grid n w) := by
  apply of_budget hn lo hi
  have hw : 0 ≤ w := by linarith only [lo]
  have f : (grid n w : ℝ) ≤ √(n : ℝ) * w / 2 := Nat.floor_le (by positivity)
  have b : 10 ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have h : (10000 : ℝ) ≤ n := by exact_mod_cast hn.size
    linarith only [h]
  apply le_trans _ hvol
  apply mul_le_mul_of_nonneg_right _ hn.plus.le
  linarith only [f, mul_le_mul b lo (by norm_num) (by positivity)]

/-- The sizes in the paper, for the actual ball at radius n^(7/2). -/
theorem large_ball (hn : Room n)
    (hvol : √(n : ℝ) * log (n : ℝ)^2 ≤ volume S (radius n)) :
    Bounds S (radius n) (log (n : ℝ)) (grid n (log (n : ℝ))) := by
  apply of_width hn (by linarith only [hn.L]) le_rfl
  rwa [mul_assoc, ← sq]

variable (B : ∀ n : ℕ, Finset (A n)) (r : ℕ → ℝ)

def relativeVolume (n : ℕ) : ℝ :=
  volume (B n) (r n) / (√(n : ℝ) * log (n : ℝ))

def width (n : ℕ) : ℝ := min (relativeVolume B r n) (log (n : ℝ))

/-- In particular take r = radius. The grid, the negligible probability of
coinciding words and the entire prefix range still work for any log volume
growing faster than √n log n. -/
theorem adaptive (h : Tendsto (relativeVolume B r) atTop atTop) :
    ∃ u : ℕ → ℕ,
      (∀ᶠ n in atTop, Bounds (B n) (r n) (width B r n) (u n)) ∧
      Tendsto (fun n => (u n : ℝ) / √(n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ((ball (B n) (r n)).card : ℝ) / (n : ℝ) ^ (u n)) atTop atTop := by
  let u (n : ℕ) := grid n (width B r n)
  have hw : Tendsto (width B r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [tendsto_atTop.mp h c, eventually_log c] with n h₁ h₂
    exact le_min h₁ h₂
  have ready : ∀ᶠ n in atTop, Bounds (B n) (r n) (width B r n) (u n) := by
    filter_upwards [eventually_room, tendsto_atTop.mp hw 8] with n hn hw'
    apply of_width hn hw' (min_le_right _ _)
    have pos : 0 < √(n : ℝ) * log (n : ℝ) := mul_pos (sqrt_pos_of_pos hn.pos) hn.plus
    rw [mul_comm (√(n : ℝ)), mul_assoc]
    exact (le_div_iff₀ pos).mp (min_le_left (relativeVolume B r n) (log (n : ℝ)))
  refine ⟨u, ready, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (hw.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    filter_upwards [ready] with n b using b.lower
  · have lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ lim
    filter_upwards [ready] with n b using b.upper
  · have lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ lim
    filter_upwards [eventually_room, ready] with n hn b
    have hp := hn.pos
    have hb := Vtlean.NonVN.card_pos (B n) (r n)
    have m := b.matching
    rw [rpow_neg hp.le, le_inv_comm₀ (by positivity) (by positivity), inv_div] at m
    exact m

/-- This scale of log volume is necessary if one pays for the restriction
fibres by counting all n^u possible images. No claim of necessity is made
for an argument using the actual number of distinct restrictions. -/
theorem necessary (u : ℕ → ℕ) (growth : Tendsto (fun n => (u n : ℝ) / √(n : ℝ)) atTop atTop)
    (pay : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (u n) ≤ (ball (B n) (r n)).card) :
    Tendsto (relativeVolume B r) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ growth
  filter_upwards [eventually_room, pay] with n hn h
  have hs := sqrt_pos_of_pos hn.pos
  have a := log_le_log (pow_pos hn.pos (u n)) h
  rw [log_pow] at a
  unfold relativeVolume volume
  rw [le_div_iff₀ (mul_pos hs hn.plus), ← mul_assoc, div_mul_cancel₀ _ hs.ne']
  exact a

/-- The pair law fits inside the first ball, and the restriction
resampling differences are eligible for the support hypothesis. -/
theorem radii (hn : Room n) :
    180 * (n : ℝ)^3 * log (n : ℝ)^2 ≤ radius n ∧
    2 * radius n ≤ (n : ℝ)^4 / (12800 * log (n : ℝ)^2) := by
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have h : 25600 ≤ log (n : ℝ)^8 :=
    (show 25600 ≤ log (n : ℝ) by linarith only [hn.long]).trans (le_self_pow₀ L (by decide))
  have scale : 25600 * log (n : ℝ)^2 ≤ log (n : ℝ)^10 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (log (n : ℝ)))]
  have hp := hn.pos
  have hl := hn.plus
  unfold radius
  constructor
  · have a := hn.power (by norm_num : (3 : ℝ) + 1/10^12 ≤ 7/2)
    rw [rpow_ofNat] at a
    have small : 180 * log (n : ℝ)^2 ≤ log (n : ℝ)^10 := by
      linarith only [scale, sq_nonneg (log (n : ℝ))]
    linarith only [a, mul_le_mul_of_nonneg_right small (show 0 ≤ (n : ℝ)^3 by positivity)]
  · apply (le_div_iff₀ (by positivity)).mpr
    have a := hn.power (by norm_num : (7 : ℝ)/2 + 1/10^12 ≤ 4)
    rw [rpow_ofNat] at a
    linarith only [a, mul_le_mul_of_nonneg_right scale (rpow_pos_of_pos hp (7/2)).le]

/-- The sequential contradiction may use arbitrarily slowly growing
width. Once that argument gives the diameter conclusion P for every such
sequence, one sufficiently large *constant* multiplying √n log n suffices.
This is a quantifier reduction, with the sequential conclusion explicit. -/
theorem fixed_threshold (P : ∀ n : ℕ, Finset (A n) → Prop)
    (seq : ∀ (N : ℕ → ℕ) (D : ∀ i, Finset (A (N i))), Tendsto N atTop atTop →
      (∀ i, Bounds (D i) (radius (N i)) ((i : ℝ) + 8) (grid (N i) ((i : ℝ) + 8))) →
      ∀ᶠ i in atTop, P (N i) (D i)) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset (A n),
      √(n : ℝ) * C * log (n : ℝ) ≤ volume S (radius n) → P n S := by
  by_contra bad
  have pick : ∀ i : ℕ, ∃ n : ℕ, ∃ S : Finset (A n),
      i ≤ n ∧ Bounds S (radius n) ((i : ℝ) + 8) (grid n ((i : ℝ) + 8)) ∧ ¬ P n S := by
    intro i
    have hi : 8 ≤ (i : ℝ) + 8 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    by_contra no_witness
    apply bad
    refine ⟨(i : ℝ) + 8, hi, ?_⟩
    filter_upwards [eventually_room, eventually_ge_atTop i, eventually_log ((i : ℝ) + 8)]
      with n hn ge large
    intro S vol
    by_contra hfail
    exact no_witness ⟨n, S, ge, of_width hn hi large vol, hfail⟩
  choose N witness using pick
  choose D cert using witness
  have inc : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro d
    filter_upwards [eventually_ge_atTop d] with i hi using hi.trans (cert i).1
  obtain ⟨i, hi⟩ := (seq N D inc (fun i => (cert i).2.1)).exists
  exact (cert i).2.2 hi


end Diameter250.Faster.Independent.BallSizes
end

/- Sharper/GapChain.lean -/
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

namespace Diameter250.Faster.Independent.GapChain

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

end Diameter250.Faster.Independent.GapChain
