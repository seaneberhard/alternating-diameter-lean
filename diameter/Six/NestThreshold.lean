import Six.NestPower
import Six.NestSquare

/-!
# Keeping the square under control

The finite reduction in lines 1046–1055 and 3180–3198 of the paper. The cutoff
T determines when we multiply by a conjugate. If the initial test threshold F
is already T or larger, no order or path information is needed.
-/

noncomputable section
open Equiv Finset Real
open Six.NestPower Six.NestSquare

namespace Six.NestThreshold

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G : Subgroup (Perm α)} {D : Perm α → ℝ}
variable {a : Perm α} {R F T B : ℝ}

local notation "deg" => (Fintype.card α : ℝ)

lemma step_mono {P : Perm α → Prop} (hs : Step P D T R) (h : R ≤ B) :
    Step P D T B := by
  intro p hp hl hh
  obtain ⟨g, hg, hc, hrest⟩ := hs p hp hl hh
  exact ⟨g, hg, hc.trans (by linarith), hrest⟩

/-- Only the two inputs on the product of the matchings are needed. -/
def OddSupply (G : Subgroup (Perm α)) (D : Perm α → ℝ) (R : ℝ) (a : Perm α) : Prop :=
  ∃ v ∈ G, D v ≤ R ∧
    2 * Fintype.card α < orderOf (a * (v * a * v⁻¹)) ∧
    ∀ d : ℕ, 2 * Fintype.card α < (d+1) * (univ.filter fun x => a x = x).card →
      fixed a / 2 < ∑ j ∈ Icc 1 d, fixed ((a * (v * a * v⁻¹)) ^ j) / (j : ℝ)

/-- For small initial fixed sets it suffices to pay the odd-path price once. -/
lemma obtain_square (c : Cost G D) (hn : 1 ≤ deg) (hr : 0 ≤ R)
    (hf : 2 ≤ F) (hB : 1 ≤ B) (hbf : 8 * deg / F ≤ B)
    (ha : a ∈ G) (haR : D a ≤ R) (haF : F ≤ fixed a)
    (hs : a ^ 2 = 1 → OddSupply G D R a) :
    ∃ x ∈ G, D x ≤ B * R ∧ x ^ 2 ≠ 1 ∧
      F / (2 + 2 * log deg) ≤ fixed x := by
  have hden : 1 ≤ 2 + 2 * log deg := by linarith [log_nonneg hn]
  have fp : 0 < F := by linarith
  by_cases sq : a ^ 2 = 1
  · obtain ⟨v, hv, hvR, ho, hsum⟩ := hs sq
    have hf' : 2 ≤ (univ.filter fun x => a x = x).card := by
      have h' := hf.trans haF
      unfold fixed at h'
      exact_mod_cast h'
    obtain ⟨j, _, _, hj, hjne, hjR, hjF⟩ :=
      extract c (G.mul_mem ha (G.mul_mem (G.mul_mem hv ha) (G.inv_mem hv)))
        hr (c.product ha hv haR hvR) ho hf' hsum
    refine ⟨_, hj, hjR.trans ?_, hjne, ?_⟩
    · apply mul_le_mul_of_nonneg_right _ hr
      exact (div_le_div_of_nonneg_left (by positivity) fp haF).trans hbf
    · exact (div_le_div_of_nonneg_right haF (zero_le_one.trans hden)).trans hjF
  exact ⟨a, ha, haR.trans (le_mul_of_one_le_left hr hB), sq,
    (div_le_self fp.le hden).trans haF⟩

/-- The resulting permutation, retaining both fixed set estimates and the
complete logarithmic cost. -/
def Output (G : Subgroup (Perm α)) (D : Perm α → ℝ) (R F T B : ℝ) : Prop :=
  ∃ w ∈ G, D w ≤ 32 * (1 + 5 * log deg) ^ 2 * B * R ∧
    min (F / (2 + 2 * log deg)) (0.99 * T ^ 2 / deg) ≤ fixed w ∧
    fixed (w ^ 2) ≤ 100 * T


/-- Apply the large fixed set reduction to a nonidentity input. -/
lemma from_large (hn : 1 ≤ deg) (hr : 0 ≤ R) (hb : 1 ≤ B) (ht : 1 ≤ T)
    (step : Step (fun p => p ∈ G) D T R)
    (ha : a ∈ G) (haR : D a ≤ 2 * (B * R)) (haT : T ≤ fixed a)
    (hm : fixed a ≤ 3/4 * deg) : Output G D R F T B := by
  have pos := zero_le_one.trans hb
  have hbudget : R ≤ 2 * (B * R) := by linarith [le_mul_of_one_le_left hr hb]
  obtain ⟨w, hw, hc, hfix, _, hsq⟩ :=
    reduce_log (zero_lt_one.trans_le hn) ht (by positivity)
      (step_mono step hbudget) ha haR haT hm
  refine ⟨w, hw, hc.trans ?_, (min_le_right _ _).trans hfix, hsq⟩
  exact le_of_eq (by ring)

/-- A single statement for both thresholds. The movement test is applied only
to the original word or the nonidentity square, at the displayed budget.
The odd-path hypothesis has no instances once F ≥ T. -/
theorem two_thresholds (c : Cost G D) (hn : 1 ≤ deg) (hr : 0 ≤ R)
    (hf : 2 ≤ F) (ht : 1 ≤ T) (hb : 1 ≤ B) (hbf : F < T → 8 * deg / F ≤ B)
    (step : Step (fun p => p ∈ G) D T R)
    (move : ∀ p ∈ G, D p ≤ 2 * (B * R) → p ≠ 1 → fixed p ≤ 3/4 * deg)
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : F ≤ fixed a)
    (odd : fixed a < T → a ^ 2 = 1 → OddSupply G D R a) :
    Output G D R F T B := by
  have hbr := le_mul_of_one_le_left hr hb
  by_cases h : T ≤ fixed a
  · have hc : D a ≤ 2 * (B * R) := by linarith
    exact from_large hn hr hb ht step ha hc h (move a ha hc hne)
  have small := lt_of_not_ge h
  obtain ⟨x,hx,hcost,hsq,hfix⟩ := obtain_square c hn hr hf hb
    (hbf (haF.trans_lt small)) ha haR haF (odd small)
  by_cases h' : T ≤ fixed (x ^ 2)
  · have hx2 := G.pow_mem hx 2
    have hc : D (x ^ 2) ≤ 2 * (B * R) := by
      simpa using (c.pow hx 2).trans
        (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg 2))
    exact from_large hn hr hb ht step hx2 hc h' (move _ hx2 hc hsq)
  refine ⟨x, hx, hcost.trans ?_, (min_le_left _ _).trans hfix, by linarith⟩
  rw [mul_assoc (32 * _) B R]
  apply le_mul_of_one_le_left (hr.trans hbr)
  have hlog := Real.log_nonneg hn
  nlinarith [sq_nonneg (log deg)]

end Six.NestThreshold
