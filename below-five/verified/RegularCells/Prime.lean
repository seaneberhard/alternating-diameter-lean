import RegularCells.Region

/-!
# Isolating the obstruction to an order bound

A large order in either normal subgroup would require a prime that
occurs in a small regular action and cannot be seen on any short word.
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit

theorem span_sub (ha : a ∈ Subgroup.closure U) : span U a ≤ Subgroup.closure U := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,y,(rfl : y=a),rfl⟩
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hw ha) (Subgroup.inv_mem _ hw)

theorem pair_context (pair : Pair U a b) (ha : a ∈ Subgroup.closure U) :
    Context (Subgroup.closure U) (span U a) (span U b) :=
  ⟨pair.commute,Intersections.normal U a,Intersections.normal U b,span_sub ha⟩

theorem detect (hn : 1 ≤ (n:ℝ)) (bad : ShortCycles.Remaining W ξ)
    (prime : p.Prime) (hg : g ∈ J) (short : (motion ξ).dist g ≤ (n:ℝ)^(0.100:ℝ))
    (dv : p ∣ orderOf g) : ∃ v ∈ J, v^p = 1 ∧ ((Fix v).card:ℝ) ≤ (n:ℝ)^(0.541:ℝ) := by
  let i := orderOf g / p
  have pos : 0 < i := Nat.div_pos (Nat.le_of_dvd (orderOf_pos g) dv) prime.pos
  have lt : i < orderOf g := Nat.div_lt_self (orderOf_pos g) prime.one_lt
  have e : (g^i)^p = 1 := by
    rw [←pow_mul,Nat.div_mul_cancel dv,pow_orderOf_eq_one]
  have ne : g^i ≠ 1 := fun eq =>
    lt.not_ge (Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one eq))
  refine ⟨g^i,J.pow_mem hg _,e,(bad.tests.wide _ ?_ ne).le⟩
  have low : (i:ℝ) ≤ (n:ℝ)^(1:ℝ) := by
    rw [rpow_one]
    exact Nat.cast_le.mpr (lt.le.trans (bad.periods g short).order)
  apply le_trans (Ten.Centres.powGauge _ _ _)
  exact (mul_le_mul_of_nonneg_right low (norm_nonneg _)).trans (loadFactor hn (by norm_num) short)

structure Gap (J H K : Subgroup (A n)) (d : Gauge (A n)) (x : Fin n) (p : ℕ) : Prop where
  setup : Context J H K
  high : (n:ℝ)^(0.4505:ℝ) ≤ (cell H K x).card
  small : ((O J x).card:ℝ) ≤ (n:ℝ)^(0.5495:ℝ)
  prime : p.Prime
  divides : p ∣ (cell H K x).card
  missing : ∀ w ∈ J, d.dist w ≤ (n:ℝ)^(0.100:ℝ) → ¬p ∣ orderOf w

theorem forced :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b g : A n},
      ShortCycles.Remaining W ξ → Pair U a b → a ∈ Subgroup.closure U →
      g ∈ span U a → (motion ξ).dist g ≤ (n:ℝ)^(0.55:ℝ) → n < orderOf g →
      ∃ x p, Gap (Subgroup.closure U) (span U a) (span U b) (motion ξ) x p := by
  filter_upwards [PrimeCounts.impossible,profile,eventually_ge_atTop 1] with n exclude form h
  intro k W U ξ a b g bad pair ha hg short big
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have sparse := (bad.laterTests.repetition g big short).1
  have t : Setting (Subgroup.closure U) (span U a) (span U b) g :=
    ⟨pair_context pair ha,hn,hg,sparse,pair.first.small⟩
  have few : ((tiny (span U b)).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ) := by
    simpa only [tiny,heavy_point,not_le] using pair.second.typical
  have data := form t few
  by_contra no
  apply exclude sparse (data.expand hn ?_)
  intro x hx p hp
  obtain ⟨h₁,h₂⟩ := mem_region.mp hx
  have up := t.toContext.divides x (Subgroup.zpowers_le.mpr hg)
  have prime := (Nat.mem_primeFactors.mp hp).1
  by_contra absent
  apply no
  refine ⟨x,p,t.toContext,(t.high h₁ h₂).trans (Nat.cast_le.mpr
    (Nat.le_of_dvd (card_pos.mpr ⟨x,(partition_cell _ _).1 _⟩) up)),data.limit x hx,
    prime,(Nat.mem_primeFactors.mp hp).2.1.trans up,?_⟩
  exact fun _ mem cost dv => absent (detect hn bad prime mem cost dv)

#print axioms detect
#print axioms forced
end RegularCells
end
