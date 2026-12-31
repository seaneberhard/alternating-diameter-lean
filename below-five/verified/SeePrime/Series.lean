import InsideGrowth.Layer
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Prime detection in a series with short representatives

The normality of each previous group in the next matters here.
A prime that appears in the order for the first time is seen in
a quotient. A short representative, or the designated cyclic
generator, therefore has order divisible by that prime.
-/
open Finset Real Subgroup Vtlean.NonVN Filter
open scoped Classical
noncomputable section
namespace SeePrime
variable {G : Type*} [Group G] [Finite G] {H K : Subgroup G} {A B : Finset G}
  {r R M : ℝ} {x g : G} {s t k p : ℕ}

inductive Series (B : Finset G) : Subgroup G → Prop
  | start : Series B ⊥
  | step {H K : Subgroup G} (prev : Series B H) (sub : H ≤ K)
      (norm : K ≤ normalizer H) (layer : SeriesCost.Layer B H K) : Series B K

omit [Finite G] in
theorem image_order {F : Type*} [Group F] (f : G →* F) (x : G) :
    orderOf (f x) ∣ orderOf x :=
  orderOf_dvd_of_pow_eq_one (by rw [←map_pow,pow_orderOf_eq_one,map_one])

theorem lift_layer (norm : K ≤ normalizer H) (z : SeriesCost.Layer B H K)
    (prime : p.Prime) (dv : p ∣ Nat.card K) (miss : ¬p ∣ Nat.card H) :
    ∃ g ∈ B, p ∣ orderOf g := by
  let : Fact p.Prime := ⟨prime⟩
  let : (H.subgroupOf K).Normal := normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' (H.subgroupOf K)
  obtain ⟨x,e⟩ := exists_prime_orderOf_dvd_card' p dv
  have out : x.val ∉ H := by
    intro hx
    let y : H := ⟨x.val,hx⟩
    have eq : orderOf y = p := by
      rw [←Subgroup.orderOf_coe y,show y.val = x.val from rfl,Subgroup.orderOf_coe,e]
    exact miss (eq ▸ orderOf_dvd_natCard y)
  have order : orderOf (f x) = p := by
    refine (prime.eq_one_or_self_of_dvd _ ((image_order f x).trans (dvd_of_eq e))).resolve_left ?_
    intro h
    exact out ((QuotientGroup.eq_one_iff (N:=H.subgroupOf K) x).mp (orderOf_eq_one_iff.mp h))
  have test (y : G) (hy : y ∈ K) (a : y⁻¹*x.val ∈ H) : p ∣ orderOf y := by
    let w : K := ⟨y,hy⟩
    have eq : f w = f x := QuotientGroup.eq.mpr (show w⁻¹*x ∈ H.subgroupOf K from a)
    have t := image_order f w
    rwa [eq, order,←Subgroup.orderOf_coe] at t
  rcases z with take | ⟨g,hg,m,all⟩
  · obtain ⟨y,hy,l,b⟩ := take _ x.property
    exact ⟨y,hy,test _ l b⟩
  obtain ⟨i,b⟩ := all _ x.property
  exact ⟨g,hg,(test _ (K.zpow_mem m i) b).trans
    (orderOf_dvd_of_mem_zpowers (mem_zpowers_iff.mpr ⟨i,rfl⟩))⟩

theorem Series.hit (a : Series B H) (prime : p.Prime) (dv : p ∣ Nat.card H) :
    ∃ g ∈ B, p ∣ orderOf g := by
  induction a with
  | start =>
    rw [Subgroup.card_bot] at dv
    exact False.elim (prime.not_dvd_one dv)
  | @step H K _ _ norm z ih =>
    by_cases m : p ∣ Nat.card H
    · exact ih m
    exact lift_layer norm z prime dv m

universe u
def Input : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {G : Type u} [Group G] [Finite G] (A : Finset G),
    Subgroup.closure (A:Set G) = ⊤ → ∀ R : ℝ, 1 ≤ R →
    log ((ball A R).card:ℝ) ≤ c * (log R)^(3.999:ℝ) →
    Series (ball A (R^(1/10:ℝ))) ⊤

#print axioms Series.hit
end SeePrime
end
