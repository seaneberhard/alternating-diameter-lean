import Six.NestMarginal
import Six.OrbitOrder
import Six.OrbitPower

/-!
# The fixed-letter reductions from one conjugating law

Paper lines 1046–1055 and 3180–3198. The same marginals are used for
the odd paths and for products of two conjugates. Costs on the subgroup
can measure word lengths or the displacements in the last section.
-/

noncomputable section
open Equiv Real Filter
open Six.NestPower Six.NestSquare Six.NestThreshold Six.NestExponents

namespace Six.NestFinish

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V]
variable {a : Perm α} {G : Subgroup (Perm α)} {D : Perm α → ℝ}
variable {p : V → ℝ} {g : V → Perm α} {R ρ δ d : ℝ}

local notation "deg" => (Fintype.card α : ℝ)

structure Law (G : Subgroup (Perm α)) (D : Perm α → ℝ) (R : ℝ)
    (p : V → ℝ) (g : V → Perm α) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  marginal : Six.OrbitLaw.Marginals p g ⌈10 * log deg⌉₊ (deg ^ (-0.005 : ℝ))
  support : ∀ i, 0 < p i → g i ∈ G ∧ D (g i) ≤ R


lemma Law.odd (law : Law G D R p g) (hn : 10^12 ≤ log deg)
    (lo : deg ^ (0.5054 : ℝ) ≤ fixed a) (hi : fixed a ≤ deg ^ (0.808 : ℝ))
    (ha : a ^ 2 = 1) : OddSupply G D R a := by
  obtain ⟨v,hv,hc,ho⟩ := Six.OrbitOrder.supply law.nonneg law.total law.marginal law.support
    hn a ha lo hi
  exact ⟨v,hv,hc,ho,fun j hj => Six.OrbitPower.short_sum a v j ha hj⟩

lemma Law.step (law : Law G D R p g) (c : Cost G D) (hn : 10^12 ≤ log deg)
    (room : Room deg δ) (hd : δ ≤ 0.001) {τ : ℝ} (ht : 0.79 ≤ τ) :
    Step (fun x => x ∈ G) D (deg ^ τ) R := by
  have hs : 2 ≤ ⌈10 * log deg⌉₊ := by
    have b : (2:ℝ) ≤ ⌈10 * log deg⌉₊ :=
      (show (2:ℝ) ≤ 10 * log deg by linarith).trans (Nat.le_ceil _)
    exact_mod_cast b
  exact Six.NestMarginal.step_power law.marginal law.nonneg law.total room hd hs
    le_rfl c law.support ht


/-- The word of line 3193. The witnesses always lie in the specified subgroup.
For ρ at least 0.808, the radius exponent here is just δ. -/
theorem late_fixed (law : Law G D R p g) (c : Cost G D)
    (hn : 10^12 ≤ log deg) (room : Room deg δ) (hd : δ ≤ 0.00002)
    (hr : 0 ≤ R) (hrho : 0.524 ≤ ρ)
    (move : ∀ x ∈ G, D x ≤ 16 * deg ^ surcharge ρ * R → x ≠ 1 → fixed x ≤ 3/4 * deg)
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : deg ^ ρ ≤ fixed a) :
    ∃ w ∈ G, D w ≤ deg ^ (surcharge ρ + δ) * R ∧
      deg ^ (min ρ 0.6156 - 0.00002) ≤ fixed w ∧
      fixed (w ^ 2) < deg ^ (0.809 : ℝ) := by
  refine late c room hd hr hrho (law.step c hn room (by linarith) (by norm_num))
    move ha haR hne haF ?_
  intro hi
  exact law.odd hn ((rpow_le_rpow_of_exponent_le room.one (by linarith)).trans haF) hi.le

/-- The square is under the cutoff required for nesting even when a is an involution. -/
theorem early_fixed (law : Law G D R p g) (c : Cost G D)
    (hn : 10^12 ≤ log deg) (room : Room deg 0.001)
    (hr : 0 ≤ R)
    (move : ∀ x ∈ G, D x ≤ 16 * deg ^ (0.48 : ℝ) * R → x ≠ 1 → fixed x ≤ 3/4 * deg)
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : deg ^ (0.52 : ℝ) ≤ fixed a) :
    ∃ w ∈ G, D w ≤ deg ^ (0.481 : ℝ) * R ∧ deg ^ (0.519 : ℝ) ≤ fixed w ∧
      fixed (w ^ 2) < deg ^ (0.804 : ℝ) := by
  refine early c room hr (law.step c hn room le_rfl le_rfl) move ha haR hne haF ?_
  intro hi
  exact law.odd hn ((rpow_le_rpow_of_exponent_le room.one (by norm_num)).trans haF)
    (hi.le.trans (rpow_le_rpow_of_exponent_le room.one (by norm_num)))


/-- Final arithmetic and case split in lines 1044–1055. The two exits are
the small-support bound and the stronger nesting bound with a short square. -/
theorem early_diameter (law : Law G D R p g) (c : Cost G D)
    (hn : 10^12 ≤ log deg) (room : Room deg 0.001) (hr : 0 ≤ R)
    (small : ∀ x ∈ G, D x ≤ 16 * deg ^ (0.48 : ℝ) * R → x ≠ 1 →
      3/4 * deg < fixed x → d ≤ deg ^ 4 * (16 * deg ^ (0.48 : ℝ) * R))
    (nested : ∀ x ∈ G, D x ≤ deg ^ (0.481 : ℝ) * R → deg ^ (0.519 : ℝ) ≤ fixed x →
      fixed (x ^ 2) < deg ^ (0.804 : ℝ) →
      d ≤ deg ^ (0.481 : ℝ) * R * deg ^ (4.15 : ℝ))
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : deg ^ (0.52 : ℝ) ≤ fixed a) :
    d ≤ R * deg ^ (4.65 : ℝ) := by
  have np := zero_lt_one.trans_le room.one
  by_cases h : ∀ x ∈ G, D x ≤ 16 * deg ^ (0.48 : ℝ) * R → x ≠ 1 → fixed x ≤ 3/4 * deg
  · obtain ⟨w,hw,hcost,hfix,hsq⟩ := early_fixed law c hn room hr h ha haR hne haF
    apply (nested w hw hcost hfix hsq).trans
    rw [mul_comm _ R, mul_assoc, ← rpow_add np]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le room.one (by norm_num)) hr
  push Not at h
  obtain ⟨x,hx,hd,hne',hs⟩ := h
  apply (small x hx hd hne' hs).trans
  have ha16 : 16 ≤ deg ^ (0.001 : ℝ) := by linarith only [room.huge]
  calc
    _ = R * (deg ^ 4 * (16 * deg ^ (0.48 : ℝ))) := by ring
    _ ≤ R * (deg ^ 4 * (deg ^ (0.001 : ℝ) * deg ^ (0.48 : ℝ))) := by gcongr
    _ ≤ _ := by
      rw [← rpow_natCast deg 4, ← rpow_add np, ← rpow_add np]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le room.one (by norm_num)) hr

end Six.NestFinish
