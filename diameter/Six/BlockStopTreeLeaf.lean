import Six.BlockStopTree
import Six.RouteLeaf

/-!
# Ordinary length at a singleton leaf

Paper.tex 2393–2398 and 3230–3241. Each sample is the product of the
inverse target walk and the source walk. Both have the same pointwise
ordinary length bound, including at zero-mass indices.
-/

noncomputable section
namespace Six.BlockStopTree
open Real Finset Babai.Alt RouteLate RouteWeights RouteSplit
open RouteRec hiding Offer Loop Start start combine repeat_combine Laws LocalData Recursive induction_laws
open RouteLeaf.Walk

variable {n k i D : ℕ} {I : Type} [Fintype I] {v : RouteLeaf.Walk I n}
  {L : Layers n} {z : OnAlt.Vector n k} {B P : ℝ} {ord : WalkState.Ordinary (A n)}

theorem single (hn : 0 < (n:ℝ)) (hk : 1 ≤ kappa n) (d : v.Good L z i B)
    (hw : ∀ j, ord.L (v.w j) ≤ P) :
    Laws L z i D 1 zero (RouteLeaf.Walk.amounts B) ord (2*P) := by
  have length (j : Fin n × I × I) : ord.L (v.undo j) ≤ 2*P := by
    rw [RouteLeaf.Walk.undo, two_mul]
    exact (WalkState.inv_sub ord _ _).trans (add_le_add (hw _) (hw _))
  have pos_card (x y : Tuple n 1) (hx : Inside L i x) (hy : Inside L i y) :
      0 < ((v.common (x 0) (y 0)).card:ℝ) :=
    lt_of_lt_of_le (by positivity) (common_large hn (d.flat _ (hx 0)) (d.flat _ (hy 0)))
  have offer (x y : Tuple n 1) (hx : Inside L i x) (hy : Inside L i y) :
      Offer L z i D x y 0 (2*B) (Fin n × I × I) ord (2*P) :=
    ⟨_,_,route hn hk d x y hx hy (pos_card x y hx hy),length⟩
  have loop (x : Tuple n 1) (hx : Inside L i x) :
      Loop L z i D x 0 (2*B) (Fin n × I × I) ord (2*P) :=
    ⟨_,_,route hn hk d x x hx hx (pos_card x x hx hx),pos k _,length⟩
  exact ⟨⟨Fin n × I × I,inferInstance,offer⟩,
    ⟨Fin n × I × I,inferInstance,fun x y hx hy _ => offer x y hx hy⟩,
    ⟨Fin n × I × I,inferInstance,fun x hx _ => loop x hx⟩,
    ⟨Fin n × I × I,inferInstance,loop⟩⟩

end Six.BlockStopTree
#print axioms Six.BlockStopTree.single
