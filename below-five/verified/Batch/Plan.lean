import Batch.Trim
import Batch.Leaf
import Batch.Split

/-!
# The finite budget for the failure argument

All estimates in this file concern one common displacement gauge.
The plan records the finite numerical requirements and makes no
assumptions on the structure of the auxiliary subgroup.
-/
open Real Finset Equiv Filter Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree
open scoped Classical
noncomputable section
namespace Pinned

structure Plan (n : ℕ) where
  a : ℕ
  q : ℕ
  j : ℕ
  D : ℕ
  r : ℕ
  b : ℕ
  e : ℕ
  height : ℕ
  v : ℝ
  t : ℝ
  small : ℝ
  middle : ℝ
  large : ℝ
  R : ℝ
  U : ℝ
  hn : 5 ≤ n
  first : 1 ≤ ShortNormal.lower n
  inner : ShortNormal.lower n ≤ v
  high : 1 < num n 3.998
  size : (q:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ)
  total : (j:ℝ)*q+2*(Vacancy.width n:ℝ)*e ≤ log (n:ℝ)^(2.996:ℝ)
  cost : (radix n:ℝ)^j*v ≤ t
  cap : t ≤ (n:ℝ)^(1.055:ℝ)
  tiny : 2*t ≤ small
  fit : Vacancy.width n ≤ q
  width0 : 1 ≤ Vacancy.width n
  budget : a*q+2*D*Vacancy.width n < j*(q-Vacancy.width n)
  low : small ≤ middle
  hi : middle ≤ large
  limit : large ≤ (n:ℝ)^(1.092:ℝ)
  paid : bill U height ≤ middle
  base : t+2*R ≤ U
  reach_cost : (reach n:ℝ)*t ≤ R
  move : 2*((((D+1)*((D+1)*steps n 0.037)):ℕ):ℝ)*t ≤ Vacancy.radius n
  room : Nat.clog 2 (2*b)+D+1 ≤ height
  shrink : 1 ≤ r
  positive : 0 < b
  deep : n < r^D

namespace Plan
variable {n k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k} (p : Plan n)

theorem ledger (gen : Subgroup.closure S = ⊤) (bad : ShortCycles.Remaining S ξ) :
    Ledger S.toFinset (motion ξ) p.small p.t p.v p.q p.j := by
  refine ⟨by simpa only [Set.coe_toFinset] using gen,
    fun g h => bad.unit g (Set.mem_toFinset.mp h),p.first,p.inner,bad.rich,p.size,
    ?_,p.cost,p.cap,p.tiny⟩
  exact le_trans (le_add_of_nonneg_right (by positivity)) p.total

theorem t_nonneg : 0 ≤ p.t :=
  le_trans (mul_nonneg (by positivity) (zero_le_one.trans (p.first.trans p.inner))) p.cost

theorem R_nonneg : 0 ≤ p.R :=
  le_trans (mul_nonneg (by positivity) p.t_nonneg) p.reach_cost

theorem U_nonneg : 0 ≤ p.U :=
  le_trans (add_nonneg p.t_nonneg (mul_nonneg (by norm_num) p.R_nonneg)) p.base

abbrev Keys (X : Finset (Fin n)) := Keyed X p.a p.q (Vacancy.width n) p.D

def entry {X : Finset (Fin n)} (z : p.Keys X) := index p.budget z

#print axioms ledger
end Plan
end Pinned
end
