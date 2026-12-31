import InnerClass.Centre

/-!
# There are more than n conjugates already inside the first normal closure
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical commutatorElement
noncomputable section
namespace InnerClass
open NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


variable {t : ℝ}

theorem count (lo : 0.520 ≤ t) (hi : t ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
      {a b g : A n} {X : Finset (Fin n)}, ShortCycles.Remaining W ξ →
      Restrictions (motion ξ) X U a b →
      g ∈ span U a → g ≠ 1 → (motion ξ).dist g ≤ (n:ℝ)^(t-0.01) →
      ((n:ℝ)^t ≤ (n:ℝ)^(0.520:ℝ) ∨ Cheap (motion ξ) (span U a)) →
      n < (cl (span U a) g).card := by
  filter_upwards [normal_price (by linarith only [lo] : 0.043 ≤ t),Families.threshold,
    BatchCost.sizes,shiftPower (show t-0.01 < t by linarith) 6,
    Ten.Passage.Chain.Residual.logs] with n price small h slack safe
  intro k W U ξ a b g X bad out m ne c lim
  have moves0 : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ) :=
    fun _ t => (out.outside t).1.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))
  have seed : ∀ y ∈ ({g}:Set (A n)), (motion ξ).dist y ≤ (n:ℝ)^(t-0.001) := by
    rintro y (rfl : y=g)
    exact c.trans (rpow_le_rpow_of_exponent_le h.one (by linarith))
  let S := layer U {g} (steps n 0.037)
  have eq : span U g = Subgroup.closure S := bad.early _ _ out.reverse
    (fun _ f => (seed _ f).trans (rpow_le_rpow_of_exponent_le h.one (by linarith only [hi])))
    (fun _ f => (moves0 _ f).trans (rpow_le_rpow_of_exponent_le h.one (by norm_num)))
  have big := safe bad.tests
  have s : Safe (motion ξ) ((n:ℝ)^t) := by
    refine ⟨h.one,?_⟩
    intro u d e
    apply big.1.full u _ e
    linarith only [d,rpow_le_rpow_of_exponent_le h.one
      (show t ≤ 1.092 by linarith only [hi]),rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) t]
  refine rule out g m s S.toFinset (by rwa [Set.coe_toFinset]) ?_ ?_ ?_ ?_ ?_ lim
  · exact ⟨g,Set.mem_toFinset.mpr (ShortNormal.increasing (Nat.zero_le _)
      (show g ∈ layer U {g} 0 from rfl))⟩
  · exact fun _ f => (ShortNormal.cost seed moves0 (by positivity) _ _
      (Set.mem_toFinset.mp f)).trans price
  · intro x hx
    obtain ⟨u,e,rfl⟩ := layer_word (show x ∈ S from Set.mem_toFinset.mp hx)
    exact ⟨u,e.mem,rfl⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := (mem_filter.mp hx).2
    apply (InnerClass.moves (motion ξ) u g).trans
    have e := (moves0 u hu).trans (rpow_le_rpow_of_exponent_le h.one
      (show (0.0005:ℝ) ≤ t-0.01 by linarith only [lo]))
    linarith only [c,e,slack]
  have large := out.fail.many g (RegularCells.span_sub out.fail.memA m) ne
    (c.trans (rpow_le_rpow_of_exponent_le h.one (by linarith only [hi])))
  have low : (n:ℝ)^reach n ≤ num n 2.5 :=
    (le_mul_of_one_le_left (by positivity) h.one).trans small.lower
  have up : num n 2.5 ≤ num n 2.9965 :=
    exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.far.large (by norm_num))
  exact_mod_cast (low.trans up).trans_lt large

theorem rich :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
      {a b : A n} {X : Finset (Fin n)}, ShortCycles.Remaining W ξ →
      Restrictions (motion ξ) X U a b → Rich (motion ξ) (span U a) := by
  filter_upwards [count (t:=0.520) le_rfl (by norm_num),
    count (t:=1) (by norm_num) le_rfl,BatchCost.sizes] with n first second h
  intro k W U ξ a b X bad out g m ne small
  rcases small with c|c
  · exact first bad out m ne (by rw [show (0.520:ℝ)-0.01=0.51 by norm_num]; exact c) (.inl le_rfl)
  exact second bad out m ne
    ((c _ m).trans (rpow_le_rpow_of_exponent_le h.one (by norm_num)))
    (.inr (fun _ f => (c _ f).trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))))

#print axioms rich
end InnerClass
end
