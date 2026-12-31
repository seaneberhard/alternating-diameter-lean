import NoAbelian.Nums

/-!
# No nontrivial abelian normal subgroup inside the short ball
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


theorem value_count (U : Set (A n)) (a : A n) :
    (values U (Ten.LocalBreak.signal a)).card ≤ Nat.card (Turn.conjugates (Subgroup.closure U) a) := by
  have h : ↑(values U (Ten.LocalBreak.signal a)) ⊆ Turn.conjugates (Subgroup.closure U) a := by
    intro b hb
    obtain ⟨_,x,hx,rfl⟩ := mem_filter.mp hb
    exact ⟨⟨x,Subgroup.subset_closure hx⟩,rfl⟩
  simpa using Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)

theorem fixed_eq (a : A n) : Turn.fixedLetters a n = Fix a := by
  ext i
  rw [Turn.fixedLetters,mem_filter,and_iff_right (mem_univ _),Ten.Passage.Reduce.memFixed]
  rfl

def Cheap (d : Gauge (A n)) (H : Subgroup (A n)) :=
  ∀ g ∈ H, d.dist g ≤ (n:ℝ)^(1.092:ℝ)

def Clear (d : Gauge (A n)) (U : Set (A n)) :=
  ∀ H : Subgroup (A n), IsMulCommutative H → H ≤ Subgroup.closure U →
    Subgroup.closure U ≤ Subgroup.normalizer (H:Set (A n)) → Cheap d H → H = ⊥

theorem eliminate :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b : A n} {X : Finset (Fin n)},
      ShortCycles.Remaining W ξ → Output (motion ξ) X U a b → Clear (motion ξ) U := by
  filter_upwards [BatchCost.sizes,small_order] with n s small
  intro k W U ξ a b X bad out H comm sub nor cheap
  by_contra ne
  let m := ⌊(n:ℝ)^(0.533:ℝ)⌋₊
  have few : Turn.Few H n m := by
    intro g hg ng
    rw [fixed_eq]
    apply Nat.le_floor
    exact (bad.tests.close _ ((cheap g hg).trans
      (rpow_le_rpow_of_exponent_le s.one (by norm_num))) ng).le
  obtain ⟨low,room⟩ := avoid s (m:=m) (Nat.floor_le (by positivity))
  obtain ⟨z,hz,nz,bound⟩ :=
    Turn.normalizer_bound (n:=n) (k:=8) (d:=depth n) (m:=m) nor few ne low room (by decide) (enough s)
  have large := out.fail.many z (sub hz) nz (cheap z hz)
  exact large.not_ge ((Nat.cast_le.mpr ((value_count U z).trans bound)).trans small)

#print axioms value_count
#print axioms eliminate
end NoAbelian
end
