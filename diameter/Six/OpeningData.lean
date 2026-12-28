import Six.LazyOpening
import Six.Orbit622
import Six.TraceMove
import Six.RouteExitTuple

/-! Realize both outputs of the ordinary opening in the common walk. -/
noncomputable section
open Real Filter Equiv Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal TraceMove RouteExitTuple

variable {n k : ℕ} {S : Finset (A n)}

structure StartLaw (S : Finset (A n)) (V : Law (A n)) : Prop where
  short : ∀ g, V.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(11185/10000:ℝ))
  precise : Precise V (start n)
  triple : Flat V

lemma start_law (hn : Room n) (opening : Orbit622.OpeningLaw S) :
    ∃ V : Law (A n), StartLaw S V := by
  obtain ⟨hk,μ,hμ⟩ := opening
  refine ⟨onGroup μ,?_,hμ,?_⟩
  · intro g h
    by_contra bad
    apply h
    change μ.weight g = 0
    exact μ.weight_off bad
  · have hj : 3 ≤ start n := by have := hn.start_low; omega
    have : Nonempty (Tuples n (start n)) := ⟨Fin.castLEEmb (by omega)⟩
    have tr : MulAction.IsPretransitive (A n) (Fin 3 ↪ Fin n) :=
      transitive (n:=n) (k:=3) (by omega)
    let f := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hj)
    have small := @Babai.Law.Mixes.quotient (A n) (Tuples n 3) (Tuples n (start n))
      _ _ _ _ _ _ _ _ _ _ tr hμ f f.map_smul
    exact flat_of_mixes (by omega) (small.weaken (precision_le (by omega) hj))

structure SeedData (S : Finset (A n)) (V : Law (A n)) (u : A n) (z : Vector n k) : Prop where
  law : StartLaw S V
  short : u ∈ ball S ((n:ℝ)^(1.066:ℝ))
  order : n^3 < orderOf u
  energy : Energy z V ≤ 4
  powers : ∀ j : ℕ, D z (u ^ j) ≤ 6 * (1 + (j:ℝ) / cutoff n)
  far : ∃ g, (n:ℝ)^(3.59:ℝ) < D z g
  moves : ∀ g : A n, g ≠ 1 → D z g ≤ (n:ℝ)^(2.58:ℝ) → n < 4*g.val.support.card

def StartResult (S : Finset (A n)) : Prop :=
  Orbit622.OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u

lemma from_seed (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (op : StartResult S)
    (finish : ∀ {j}, 0 < j → j ≤ Fintype.card (A n) →
      ∀ V u (z : Vector n j), SeedData S V u z → ∃ Q, Dynamics z Q) : Construction n S := by
  obtain ⟨law,u,hu,ho⟩ := op
  obtain ⟨V,hV⟩ := start_law hn law
  rw [show (1066/1000:ℝ) = 1.066 by norm_num] at hu
  apply lazy_construction hn gen V hu
  · intro g h
    exact ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (hV.short g h)
  intro j hj top z hz hp big
  exact finish hj top V u z ⟨hV,hu,ho,hz,hp,big,movement_of_room hn z V big hz hV.triple⟩

end Six.OnAlt
#print axioms Six.OnAlt.from_seed
