import Reduction.Queries

/-!
In §3 let α index entries of the tensor, ρ be simultaneous relabelling, and
L select two coordinates. For the first deletion L selects the chosen input
and output of f. For the second it selects both inputs of T. In the latter case
the mass on the diagonal is bounded by the spectral truncation estimate.
The tensor has squared norm ≤ 1 in both applications. At threshold 2/n² the
surviving columns give n² times rank-one matrices of trace ≤ 2, and the mean
trace lost is precisely the squared deletion loss. No inverse-law invariance
is required. The more general loss_of_exposure needs one weighted test only.
-/

noncomputable section
open Equiv Finset Babai Babai.Alt

namespace Diameter250.Faster.Independent.FixedMass

variable {α β G : Type*} [Fintype α] [Fintype β] [DecidableEq β]
variable {B : Finset G}

def marginal (L : α → β) (f : α → ℝ) (y : β) : ℝ :=
  ∑ z, if L z = y then f z ^ 2 else 0

def heavy (L : α → β) (f : α → ℝ) (τ : ℝ) : Finset β :=
  univ.filter fun y => τ < marginal L f y

def cut (L : α → β) (f : α → ℝ) (τ : ℝ) (z : α) : ℝ :=
  if L z ∈ heavy L f τ then 0 else f z

def loss (L : α → β) (f : α → ℝ) (τ : ℝ) : ℝ :=
  ∑ z, (cut L f τ z - f z) ^ 2

def energy (μ : Law B) (ρ : G → Perm α) (f : α → ℝ) : ℝ :=
  μ.mean fun g => ∑ z, (f (ρ g z) - f z) ^ 2

def exposure (μ : Law B) (ρ : G → Perm α) (L : α → β) (f : α → ℝ) (τ : ℝ) : ℝ :=
  ∑ z, f z ^ 2 * μ.prob (fun g => L (ρ g z) ∈ heavy L f τ)

lemma cut_bound (L : α → β) (f : α → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (y : β) :
    marginal L (cut L f τ) y ≤ τ := by
  by_cases hy : y ∈ heavy L f τ
  · have hh : marginal L (cut L f τ) y = 0 := by
      apply sum_eq_zero
      intro z _
      by_cases hz : L z = y <;> simp [cut, hz, hy]
    exact hh.le.trans hτ
  have hh : marginal L (cut L f τ) y = marginal L f y := by
    apply sum_congr rfl
    intro z _
    by_cases hz : L z = y <;> simp [cut, hz, hy]
  rw [hh]
  exact le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)

lemma loss_eq (L : α → β) (f : α → ℝ) (τ : ℝ) :
    loss L f τ = ∑ z, f z ^ 2 * bit (L z ∈ heavy L f τ) := by
  apply sum_congr rfl
  intro z _
  by_cases hz : L z ∈ heavy L f τ <;> simp [cut, hz]

lemma count_heavy (L : α → β) (f : α → ℝ) (τ : ℝ) :
    (heavy L f τ).card * τ ≤ loss L f τ := by
  let H := heavy L f τ
  calc
    _ = ∑ _y ∈ H, τ := by simp [H]
    _ ≤ ∑ y ∈ H, marginal L f y :=
      sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ = loss L f τ := by
      unfold marginal
      rw [sum_comm, loss_eq]
      apply sum_congr rfl
      intro z _
      by_cases hz : L z ∈ heavy L f τ <;> simp [H, hz]

/-- A single escape inequality for the set of overfull columns suffices.
An additive error r costs 6r. The loss is linear in the squared defect. -/
theorem loss_of_exposure (μ : Law B) (ρ : G → Perm α) (L : α → β) (f : α → ℝ)
    {τ r : ℝ} (h : exposure μ ρ L f τ ≤ (2/3) * loss L f τ + r) :
    loss L f τ ≤ 6 * r + 30 * energy μ ρ f := by
  let H := heavy L f τ
  let F (g : G) := ∑ z, f z ^ 2 * bit (L (ρ g z) ∈ H)
  let E (g : G) := ∑ z, (f (ρ g z) - f z) ^ 2
  have hF : μ.mean F = exposure μ ρ L f τ := by
    unfold F
    rw [μ.linear_sum univ (fun z g => f z ^ 2 * bit (L (ρ g z) ∈ H))]
    exact sum_congr rfl fun z _ => μ.scale _ _
  have hE : μ.mean E = energy μ ρ f := rfl
  have hh : 5 * loss L f τ ≤ μ.mean (fun g => 6 * F g + 30 * E g) := by
    apply μ.lower
    intro g _
    rw [loss_eq, ← Equiv.sum_comp (ρ g) (fun z => f z ^ 2 * bit (L z ∈ heavy L f τ))]
    unfold F E
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases hz : L (ρ g z) ∈ heavy L f τ
    · simp only [H, bit_yes hz, mul_one]
      nlinarith only [sq_nonneg (5 * f (ρ g z) - 6 * f z)]
    · simp only [H, bit_no hz, mul_zero, zero_add]
      positivity
  rw [μ.mean_add, μ.scale, μ.scale, hF, hE] at hh
  linarith only [hh, h]

/-- Clipping also preserves almost invariance under any second law. -/
theorem energy_cut (μ : Law B) (ρ : G → Perm α) (L : α → β) (f : α → ℝ) (τ : ℝ) :
    energy μ ρ (cut L f τ) ≤ 3 * energy μ ρ f + 6 * loss L f τ := by
  unfold energy
  rw [← μ.scale, ← μ.const (6 * loss L f τ), ← μ.mean_add]
  apply μ.mono
  intro g _
  let d (z : α) := cut L f τ z - f z
  have hh : 6 * loss L f τ = 3 * (∑ z, d (ρ g z) ^ 2) + 3 * (∑ z, d z ^ 2) := by
    rw [Equiv.sum_comp (ρ g) (fun z => d z ^ 2)]
    change 6 * (∑ z, d z ^ 2) = _
    ring
  rw [hh, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hs (a b c : ℝ) : (a + b - c)^2 ≤ 3 * a^2 + (3 * b^2 + 3 * c^2) := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
  apply le_trans _ (hs (f (ρ g z) - f z) (d (ρ g z)) (d z))
  apply le_of_eq
  unfold d
  ring

variable {n : ℕ} {S : Finset (A n)}


def diagonal (L : α → (Fin n × Fin n)) (f : α → ℝ) : ℝ :=
  ∑ z, f z ^ 2 * bit ((L z).1 = (L z).2)

/-- It suffices to bound off-diagonal transition probabilities from above.
There is no restriction on what the law does to a diagonal source. -/
theorem pair_loss (μ : Law B) (ρ : G → Perm α) (L : α → (Fin n × Fin n)) (f : α → ℝ)
    {τ c : ℝ} (hc : 0 ≤ c) (hcost : c * (∑ z, f z ^ 2) ≤ (2/3) * τ)
    (hu : ∀ z, (L z).1 ≠ (L z).2 → ∀ y, μ.prob (fun g => L (ρ g z) = y) ≤ c) :
    loss L f τ ≤ 6 * diagonal L f + 30 * energy μ ρ f := by
  apply loss_of_exposure
  let H := heavy L f τ
  have hi (z : α) : μ.prob (fun g => L (ρ g z) ∈ H) ≤
      H.card * c + bit ((L z).1 = (L z).2) := by
    by_cases hz : (L z).1 = (L z).2
    · rw [bit_yes hz]
      exact (μ.prob_le_one _).trans (le_add_of_nonneg_left (by positivity))
    rw [bit_no hz, add_zero]
    exact μ.union_bound H (fun y g => L (ρ g z) = y)
      (fun g _ hg => ⟨_,hg,rfl⟩) (fun y _ => hu z hz y)
  calc
    exposure μ ρ L f τ ≤ ∑ z, f z ^ 2 * (H.card * c + bit ((L z).1 = (L z).2)) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hi z) (sq_nonneg _)
    _ = (H.card:ℝ) * (c * ∑ z, f z ^ 2) + diagonal L f := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, diagonal]
      ring
    _ ≤ (2/3) * loss L f τ + diagonal L f := by
      have hv := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg H.card)
      have hw : (H.card:ℝ) * τ ≤ loss L f τ := count_heavy L f τ
      linarith only [hv, hw]

private lemma pair_cap (μ : Law S) (hm : μ.Mixes (Tuples n 2) (1/100)) (hn : 100 ≤ n)
    {x y : Fin n} (hxy : x ≠ y) (q : (Fin n × Fin n)) :
    μ.prob (fun g => (g.val x, g.val y) = q) ≤ (4/3) / (n:ℝ)^2 := by
  obtain ⟨a,b⟩ := q
  by_cases he : a = b
  · apply μ.cap
    intro g _
    have hne : (g.val x, g.val y) ≠ (a,b) := by
      intro h
      obtain ⟨hl, hr⟩ := Prod.mk.inj h
      exact hxy (g.val.injective (hl.trans (he.trans hr.symm)))
    rw [bit_no hne]
    positivity
  have hu := (abs_le.mp (Law.mixes_iff.mp hm (pair x y hxy) (pair a b he))).2
  have hpair : (fun g : A n => if g • pair x y hxy = pair a b he then (1:ℝ) else 0) =
      (fun g : A n => bit ((g.val x, g.val y) = (a,b))) := by
    ext g
    simp [bit, pair_eq]
  erw [hpair, tuple_card] at hu
  have hnr : (100:ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans (b := (1 + 1/100) * (n.descFactorial 2 : ℝ)⁻¹)
  · unfold Law.prob
    linarith only [hu]
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hp : 0 < (n:ℝ) := by linarith
  have hq : 0 < (n:ℝ)-1 := by linarith
  field_simp
  nlinarith only [hnr, mul_le_mul_of_nonneg_right hnr hp.le]

/-- The §3 deletion, with the actual pair law from Reduction.Queries. -/
theorem clip_two (μ : Law S) (ρ : A n → Perm α) (L : α → (Fin n × Fin n)) (f : α → ℝ)
    (hn : 100 ≤ n) (hm : μ.Mixes (Tuples n 2) (precision n 2))
    (hL : ∀ g ∈ S, ∀ z, L (ρ g z) = (g.val (L z).1, g.val (L z).2))
    (hf : (∑ z, f z ^ 2) ≤ 1) :
    (∀ y, marginal L (cut L f (2/(n:ℝ)^2)) y ≤ 2/(n:ℝ)^2) ∧
    loss L f (2/(n:ℝ)^2) ≤ 6 * diagonal L f + 30 * energy μ ρ f := by
  refine ⟨cut_bound L f (by positivity), ?_⟩
  apply pair_loss μ ρ L f (c := (4/3) / (n:ℝ)^2) (by positivity)
  · apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (4/3:ℝ) / (n:ℝ)^2)).trans
    exact le_of_eq (by ring)
  intro z hz y
  have he := μ.prob_congr (P := fun g => L (ρ g z) = y)
    (Q := fun g => (g.val (L z).1, g.val (L z).2) = y)
    (fun g hg => by rw [hL g hg z])
  rw [he]
  exact pair_cap μ (hm.weaken (precision_small hn (by decide))) hn hz y

end Diameter250.Faster.Independent.FixedMass
