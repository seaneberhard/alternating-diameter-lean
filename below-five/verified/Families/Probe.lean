import Families.Exclude

/-!
# Detecting commutation by a logarithmic number of probes

The selected elements belong to U. The implication works for
every test word within the available budget, simultaneously.
-/
open Real Finset Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n m q : ℕ} {H K J : Subgroup (A n)} {X : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v : A n} {d : Gauge (A n)} {B R L : ℝ}
local notation "O" => Ten.LocalBreak.orbit

theorem probes (safe : Safe d R) (ne : U.Nonempty) (cost : ∀ u ∈ U, d.dist u ≤ R) :
    ∃ f : ℕ → A n, (∀ i, f i ∈ U) ∧
      ∀ y, d.dist y ≤ R → (∀ i < reach n, f i*y = y*f i) → ∀ u ∈ U, u*y=y*u := by
  obtain ⟨base,mem⟩ := ne
  by_contra! fail
  have run (j : ℕ) (hj : j ≤ reach n+1) : ∃ f Y : ℕ → A n,
      (∀ i, f i ∈ U) ∧
      (∀ i < j, d.dist (Y i) ≤ R ∧ f i*Y i ≠ Y i*f i) ∧
      ∀ i l, i < l → l < j → f i*Y l = Y l*f i := by
    induction j with
    | zero => exact ⟨fun _ => base,fun _ => 1,fun _ => mem,
        fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ j ih =>
      obtain ⟨f,Y,hf,hY,c⟩ := ih (by omega)
      obtain ⟨y,short,all,b,hb,test⟩ := fail f hf
      refine ⟨Function.update f j b,Function.update Y j y,?_,?_,?_⟩
      · intro i
        by_cases q : i = j
        · subst i; simpa using hb
        simpa [q] using hf i
      · intro i hi
        by_cases q : i = j
        · subst i; simpa using And.intro short test
        simpa [q] using hY i (by omega)
      intro i l il lj
      have a : i ≠ j := by omega
      by_cases q : l = j
      · subst l; simpa [a] using all i (by omega)
      simpa [q,a] using c i l il (by omega)
  obtain ⟨f,Y,hf,hY,cross⟩ := run _ le_rfl
  have no := safe.bound f Y cross (fun i hi => ⟨cost _ (hf i),hY i hi⟩)
  omega

#print axioms probes
end Families
end
