import Copies.Power
import Vacancy.Consequence

/-!
# From the displacement bounds to a marking of a subgroup

The order test is valid in the entire subgroup at bounded
displacement. The growth theorem is applied to words in the
marking, each of which has the required displacement bound.
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}
open Ten.Passage.Reduce Ten.Law Vtlean.NonVN
variable {q : ℕ} {B p : ℝ} {d : Gauge (A n)} {S : Finset H}

def Fast (S : Finset H) (d : Gauge (A n)) (p : ℝ) :=
  ∀ x ∈ S, d.dist x.val ≤ (n:ℝ)^p

theorem Fast.cost (a : Fast S d p) {R : ℝ} (r : 0 ≤ R) {x : H} (h : x ∈ ball S R) :
    d.dist x.val ≤ R*(n:ℝ)^p := by
  obtain ⟨w,f,z,rfl⟩ := (mem_ball_iff r).mp h
  let U := fun b : H => b ∈ S ∨ b⁻¹ ∈ S
  have word : ShortNormal.Path {b | U b} w.length w.prod := ⟨w,f,le_rfl,rfl⟩
  have bound : ∀ x ∈ {b | U b}, (Vacancy.limit d H).dist x ≤ (n:ℝ)^p := by
    intro y hy
    rcases hy with l|e
    · exact a y l
    rw [←(Vacancy.limit d H).rev]
    exact a _ e
  exact (word.cost bound (by positivity)).trans (mul_le_mul_of_nonneg_right z (by positivity))

theorem Fast.rate (a : Fast S d p) (hn : 1 ≤ n) {u : ℝ} {g : H}
    (h : g ∈ ball S ((n:ℝ)^u)) : d.dist g.val ≤ (n:ℝ)^(p+u) := by
  rw [rpow_add (by exact_mod_cast hn : (0:ℝ) < n),mul_comm]
  exact a.cost (by positivity) h

structure Tests (d : Gauge (A n)) (p B : ℝ) : Prop where
  enough : ∀ g, d.dist g ≤ (n:ℝ)^(p+0.534) → g ≠ 1 → F g < B
  power : ∀ g, d.dist g ≤ (n:ℝ)^(p+0.733) → g*g ≠ 1 → F g < B

theorem Sample.short_order (s : Sample H K m q B X) (hn : 1 ≤ n)
    (t : Tests d p B) {g : H} (cost : d.dist g.val ≤ (n:ℝ)^(p+0.20)) :
    (orderOf g:ℝ) ≤ SeriesCost.period n := by
  apply s.order
  intro j length
  apply t.power
  have h := Ten.Centres.powGauge (Vacancy.limit d H) g j
  have a := (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) j)).trans
    (mul_le_mul_of_nonneg_right length.le (rpow_nonneg (Nat.cast_nonneg _) _))
  refine (h.trans a).trans_eq ?_
  rw [←rpow_add (by exact_mod_cast hn : (0:ℝ) < n)]
  congr 1
  ring

theorem Sample.ceiling (s : Sample H K m q B X) (hn : 1 ≤ n)
    (t : Tests d p B) (fast : Fast S d p) : SeriesCost.Ceiling S n :=
  fun _ h => s.short_order hn t (fast.rate hn h)

#print axioms Sample.short_order
#print axioms Sample.ceiling
end Copies
end
