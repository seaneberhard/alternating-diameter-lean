import Six.BlockStopTree

/-!
# Volume from exact routes at the fixed-letter stop

The argument of paper.tex 3230–3241 uses the exact regime throughout.
Every positive-mass outcome makes zero mistakes, so for every target
we may choose one with squared displacement at most its mean. The
pointwise length bound places the same choice in the combined ball.
-/

namespace Six.BlockStopVolume

open Real Finset Diameter250 Babai.Alt RouteLate RouteRec RouteSplit WalkState

variable {n k : ℕ}

private theorem choose_exact {m D : ℕ} {I : Type} [Fintype I]
    {L : Layers n} {z : OnAlt.Vector n k} {ord : Ordinary (A n)}
    {x : Tuple n m} {y : Fin m → Fin n} {R B : ℝ}
    {p : RouteRec.Law I} {u : I → A n} (h : Route L z 0 D x y 0 B p u)
    (hR : 0 ≤ R) (hB : B ≤ R) (hL : ∀ i, ord.L (u i) ≤ ord.R * R^2) :
    ∃ g ∈ WalkStabiliser.ball (metric z ord) R, mistakes (g.val ∘ x) y ≤ 0 := by
  let μ := _root_.Law.ofMass p.mass p.nn p.total
  let E := fun i => (mistakes ((u i).val ∘ x) y : ℝ)
  have hE : ∀ i, 0 ≤ E i := fun _ => Nat.cast_nonneg _
  have he : μ.ex E = 0 := le_antisymm h.errs (μ.ex_nonneg E hE)
  obtain ⟨i,hi,hcost⟩ := μ.exists_mem_le_ex (fun i => TraceFinal.D z (u i)^2)
  have hzero := (μ.ex_eq_zero_iff hE).mp he i hi
  have hd := Real.sqrt_le_sqrt hcost
  rw [Real.sqrt_sq (show 0 ≤ TraceFinal.D z (u i) from norm_nonneg _)] at hd
  refine ⟨u i, (WalkStabiliser.mem_ball (metric z ord)).mpr ?_, ?_⟩
  · change max (TraceFinal.D z (u i)) (√(ord.L (u i) / ord.R)) ≤ R
    refine max_le (hd.trans (h.disp.trans hB)) (Real.sqrt_le_iff.mpr ⟨hR, ?_⟩)
    rw [div_le_iff₀ ord.pos, mul_comm]
    exact hL i
  · change (mistakes ((u i).val ∘ x) y : ℝ) = 0 at hzero
    exact Nat.le_zero.mpr (Nat.cast_eq_zero.mp hzero)

theorem volume (hn : Room n) {m : ℕ} (hm : 1 ≤ (m:ℝ))
    (hsize : 4*m ≤ n) (sm : Small n m) (hk : 1 ≤ kappa n)
    (hd : kappa n ^ depth 2.057 m ≤ 2)
    (tree : NestTree.Tree (depth 2.057 m) (turns 0.217 m) m)
    {L : Layers n} {z : OnAlt.Vector n k} {ord : Ordinary (A n)} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (data : BlockStopTree.LocalData L z C (CostRoute.aStar 0.217 1.629)
      (CostRoute.bStar 0.217 1.629) m (turns 0.217 m) ord (ord.R * C^2))
    (hL : C^2 * m * 2^(depth 2.057 m) ≤ R^2)
    (hD : 2 * (C * (√(kappa n))^depth 2.057 m * 1.629 * (m:ℝ)^(2.354225171:ℝ)) ≤ R) :
    ((n:ℝ)/2)^m ≤ ((WalkStabiliser.ball (metric z ord) R).card:ℝ) := by
  classical
  obtain ⟨p,r,_,recD,hzero,laws⟩ := BlockStopTree.root data
    (mul_nonneg ord.pos.le (sq_nonneg _)) (by linarith only [hn.long]) hk hd tree
  have hdisp : r.T ≤ R := by
    have hbound := RouteWeights.certified_root_bound CostRoute.opening.1 hk hC hm recD
    unfold depth at hD
    linarith only [hbound, hD, hR]
  rw [hzero sm] at laws
  obtain ⟨I, inst, law⟩ := laws.T
  let U := L.U 0
  let inc : U ↪ Fin n := Function.Embedding.subtype (· ∈ U)
  have hcard : 3*n ≤ 4 * Fintype.card U := by
    rw [Fintype.card_coe]
    exact data.dense
  have hU : Fintype.card (Fin m) ≤ Fintype.card U := by rw [Fintype.card_fin]; omega
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le hU
  let W := WalkStabiliser.ball (metric z ord) R
  let act := fun g : A n => g.val ∘ (x.trans inc)
  have hc : ∀ y : Fin m ↪ U, ∃ g ∈ W,
      (univ.filter fun i => act g i ≠ inc (y i)).card ≤ 0 := by
    intro y
    obtain ⟨p',u,h,hord⟩ := law (x.trans inc) (y.trans inc) (fun j => (x j).property)
      (fun j => (y j).property)
    apply choose_exact (ord := ord) h hR hdisp
    intro i
    refine (hord i).trans ?_
    rw [mul_assoc ord.R, mul_assoc ord.R]
    exact mul_le_mul_of_nonneg_left hL ord.pos.le
  have hv : (Fintype.card U).descFactorial m ≤ W.card := by
    simpa using RouteCapacity.cover_volume inc W act hc
  have hu : (n:ℝ)/2 ≤ ((Fintype.card U + 1 - m : ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (Fintype.card U + 1 - m) * 2 by omega)
  refine (pow_le_pow_left₀ (by positivity) hu m).trans ?_
  exact_mod_cast (Nat.pow_sub_le_descFactorial _ m).trans hv

end Six.BlockStopVolume
