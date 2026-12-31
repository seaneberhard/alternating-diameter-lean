import Merge.Apply
import Merge.History

/-!
# A structural dichotomy from refinement

This combines both tree inductions with the first-failure argument.
All the quantities here are finite. The two geometries are linked only
through subgroup containment and the test for short conjugators.
-/
open Finset Real Ten.LocalBreak ShortNormal Ten.Passage.Reduce Ten.Passage.Chain.Residual
open scoped Classical
noncomputable section
namespace WeightedTree
variable {α P Q : Type*} {n : ℕ} {M h b D r K : ℕ} {d : Ten.Law.Gauge (A n)}
    {U R small middle large : ℝ} {B : α → Set (Fin n)}

def weight (B : α → Set (Fin n)) (b : ℕ) :=
  ∀ Z : Finset α, b ≤ Z.card → (n:ℝ)^(0.533:ℝ) ≤ ((letters B Z).toFinset.card:ℝ)

theorem ofBlocks {m : ℕ} (sep : ∀ x y, x ≠ y → Disjoint (B x) (B y))
    (many : ∀ i, m ≤ (B i).toFinset.card) (size : (n:ℝ)^(0.533:ℝ) ≤ (b:ℝ)*m) :
    weight B b := by
  intro Z hz
  have dis : (Z:Set α).PairwiseDisjoint (fun i => (B i).toFinset) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact Set.disjoint_left.mp (sep i j ne) (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  have eq : (letters B Z).toFinset = Z.biUnion (fun i => (B i).toFinset) := by
    ext t
    rw [Set.mem_toFinset,mem_biUnion]
    simp only [Set.mem_toFinset]
    rfl
  have lo : b*m ≤ (letters B Z).toFinset.card := by
    rw [eq,card_biUnion dis]
    apply le_trans (Nat.mul_le_mul_right m hz)
    simpa using (sum_le_sum (s:=Z) fun i _ => many i)
  exact size.trans (by exact_mod_cast lo)

theorem weight.finish (w : weight B b) (p : 0 ≤ R) (cap : U ≤ (n:ℝ)^(1.11:ℝ))
    (few : ∀ g, d.dist g ≤ (n:ℝ)^(1.11:ℝ) → g ≠ 1 → F g < (n:ℝ)^(0.533:ℝ))
    (H : Subgroup (A n)) (Z : Finset α) (big : b ≤ Z.card) :
    ¬available H d R U (letters B Z) := by
  rintro ⟨g,_,ne,fx,price⟩
  have sub : (letters B Z).toFinset ⊆ fixed g :=
    fun _ hz => memFixed.mpr (fx _ (Set.mem_toFinset.mp hz))
  exact (few g (by linarith only [p,cap,price]) ne).not_ge
    ((w Z big).trans (Nat.cast_le.mpr (card_le_card sub)))

variable [Fintype α]

theorem Setting.find (E : Setting α P M h b D r K d R U) (C : Chain Q d small)
    (hn : 5 ≤ n) (p : P) (start : E.level p = 0)
    (many : b ≤ Fintype.card α) (depth : Fintype.card α < r^D)
    (w : weight E.B b)
    (node : P → Q) (eq : ∀ p, E.H p = Subgroup.closure (C.alphabet (node p)))
    {A₀ : ℝ} (positive : 0 ≤ A₀) (cheap : (reach n:ℝ)*A₀ ≤ R)
    (alph : ∀ p, ∀ g ∈ C.alphabet (node p), d.dist g ≤ A₀)
    (lo : small ≤ middle) (hi : middle ≤ large) (short : bill U K ≤ middle)
    (cap : large ≤ (n:ℝ)^(1.092:ℝ))
    (few : ∀ g, d.dist g ≤ (n:ℝ)^(1.11:ℝ) → g ≠ 1 → F g < (n:ℝ)^(0.533:ℝ))
    (logarithmic : Logs d) (orbit : AtFailure d) (supply : Abundant d) :
    ∃ q a b, Failure (C.alphabet q) d small middle large a b := by
  have valid := short.trans (hi.trans cap)
  have high : bill U K ≤ (n:ℝ)^(1.11:ℝ) := valid.trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
  by_contra missing
  have passed : ∀ t, good (C.alphabet (node t)) d small middle large := by
    intro t
    exact of_not_not (fun bad => missing (C.first hn lo hi cap orbit supply (node t) bad))
  have ok (t : P) : test (E.H t) d R (bill U K) := by
    rw [eq t]
    intro a ha b hb na nb da db
    have br := passed t a ha b hb na nb (Or.inl ⟨da.trans short,db.trans short⟩)
    obtain ⟨g,path,no⟩ := logarithmic _ (C.symmetric _) (C.cost _) a b
      (da.trans valid) (db.trans valid) br
    exact ⟨g,path.mem,(path.cost (alph t) positive).trans cheap,no⟩
  obtain ⟨Z,big,word⟩ := E.finish ok p start many depth
  exact w.finish E.price high few _ Z big word

#print axioms Setting.find
end WeightedTree
end

