import Improved.FromGrowth
import Bridge

/-!
# Polynomial diameter of every undirected alternating Cayley graph

We discharge the single growth input using the imported certificate.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt
namespace Diameter250
namespace Later
lemma rich_eventually : Supply := by
  unfold Supply
  have c : 0 < powerCoefficient := BGT.Gap.Power.certified_endpoint.{0}.positive
  let δ : ℝ := powerExponent - 29/10
  have p : 0 < δ := by norm_num [δ,powerExponent]
  filter_upwards [eventually_room,eventually_log ((powerCoefficient⁻¹)^(δ⁻¹))] with n hn high
  intro S gen large
  have a := rpow_le_rpow (by positivity) high p.le
  rw [rpow_inv_rpow (by positivity) p.ne'] at a
  have b : 1 ≤ powerCoefficient * log (n:ℝ)^δ := by rwa [mul_comm,← inv_le_iff_one_le_mul₀ c]
  have e := endpoint_growth n (by have := hn.size;omega) S gen _ hn.one.le large
  apply le_trans _ e
  have lp := hn.plus
  apply (le_mul_of_one_le_left (rpow_pos_of_pos lp (29/10)).le b).trans
  rw [mul_assoc,← rpow_add lp,show δ+29/10=powerExponent by unfold δ;ring]

end Later

theorem diameter_18 : Bound 18 :=
  diameter_of_growth Later.rich_eventually

theorem diameter_19 : Bound 19 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_20 : Bound 20 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_21 : Bound 21 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_22 : Bound 22 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_23 : Bound 23 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_24 : Bound 24 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_25 : Bound 25 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_30 : Bound 30 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_33 : Bound 33 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_39 : Bound 39 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_221 : Bound 221 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem diameter_250 : Bound 250 :=
  assemble (K:=2) (q:=12663/1000) (p:=233/100)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Later.seed_fast Later.rich_eventually) powers_2 Fast.exits_fast

theorem alternating_diameter :
    ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).diam ≤ C₀ * n^250 ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ C₀ * n^250 ∧ w.prod = g :=
  diameter_250

theorem alternating_diameter_sharp :
    ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).diam ≤ C₀ * n^18 ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ C₀ * n^18 ∧ w.prod = g :=
  diameter_18

end Diameter250
