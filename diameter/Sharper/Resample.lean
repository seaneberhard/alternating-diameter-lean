import Shared.Probability.Uniform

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
