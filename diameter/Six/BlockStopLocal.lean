import Six.BlockStopLayer

/-! # Uniform singleton and pool estimates (paper.tex 2393–2415) -/

namespace Six.BlockStop
noncomputable section
open Real Finset Babai.Alt Diameter250 OnAlt RouteLate WalkState
open RouteRec RouteLeaf RouteWeights BlockStopLaw

variable {n m i k h : ℕ} {C X : ℝ} {z : OnAlt.Vector n k}
  {L : Layers n} {ord : Ordinary (A n)}

theorem widen (g : Given L z ord X m h) (hx : 0 ≤ X) (hc : X ≤ C) :
    Given L z ord C m h := by
  refine ⟨g.nest,g.low,g.avg,g.cut,g.fresh,?_⟩
  intro i hi
  obtain ⟨I,inst,v,hv,hw⟩ := g.walk i hi
  have r := ord.pos
  have hC := hx.trans hc
  refine ⟨I,inst,v,⟨hv.fixed,fun j => (hv.short j).trans ?_,by positivity,
    hv.flat,hv.bad,hv.two⟩,fun j => (hw j).trans ?_⟩
  all_goals gcongr

theorem pool (hn : Room n) (hm : m ≤ ⌈(n:ℝ)^(0.04795:ℝ)⌉₊) :
    cap n * ((2*m:ℕ):ℝ) ≤ 2 * (eta n)^2 := by
  have h := hn.power (x := 0.04795) (y := 1+(-0.1158)*2) (by norm_num)
  rw [rpow_add hn.pos,rpow_one,rpow_mul hn.pos.le,rpow_two] at h
  have hl : 8 ≤ log (n:ℝ)^10 := by linarith only [RouteLayer.spare hn]
  have hh := mul_le_mul_of_nonneg_right hl (rpow_pos_of_pos hn.pos (0.04795:ℝ)).le
  have ht := (Nat.cast_le.mpr hm).trans (BlockStopSize.size hn rfl).2.2.1
  simp only [cap,Nat.cast_mul,Nat.cast_ofNat,eta]
  rw [div_mul_eq_mul_div,div_le_iff₀ hn.pos]
  linarith only [h,hh,ht]

theorem bill (hc : 0 ≤ C) (i : ℕ) :
    Bound (CostRoute.aStar 0.217 1.629) (CostRoute.bStar 0.217 1.629)
      (C * 2^i) (Walk.amounts (C * 2^i / 100)) := by
  have hw := CostRoute.opening.1.weights
  have ht : 1 ≤ √2 := by norm_num
  have hu : √2 ≤ 2 := by norm_num
  have hz : 0.05 ≤ CostRoute.zeta 0.217 := by norm_num [CostRoute.zeta]
  have ha : 0.02 ≤ CostRoute.aStar 0.217 1.629 := by
    linarith only [hw.a_eq, mul_le_mul_of_nonneg_right ht
      (add_nonneg hw.a_pos.le CostRoute.opening.1.z_pos.le), hz,hw.a_pos]
  have hb : 0.02 ≤ CostRoute.bStar 0.217 1.629 := by
    linarith only [hw.b_eq, hz,hw.a_pos,hw.b_pos]
  have hp : 0 ≤ C * 2^i := by positivity
  constructor <;> simp only [Walk.amounts] <;>
    linarith only [hp,mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_left hb hp,
      mul_le_mul_of_nonneg_right hu hp]

theorem local_data (hn : Room n) (hm : m ≤ ⌈(n:ℝ)^(0.04795:ℝ)⌉₊)
    (hmn : 4*m ≤ n) (hk : 1 ≤ kappa n) (hc : 0 ≤ C)
    (g : Given L z ord C m h) :
    ∃ L' : Layers n, BlockStopTree.LocalData L' z C (CostRoute.aStar 0.217 1.629)
      (CostRoute.bStar 0.217 1.629) m h ord (ord.R * C^2) := by
  let d := C / 100 / (n:ℝ)^(0.002 + CostBounds.fee 0 + 0.000015)
  have eq (i : ℕ) : RouteLayer.price n d 0 i = C * 2^i / 100 := by
    unfold RouteLayer.price d
    rw [div_mul_cancel₀ _ (rpow_pos_of_pos hn.pos _).ne']
    ring
  have given : RouteLayer.Given L z d 0 m h :=
    ⟨g.nest,g.low,g.avg,g.cut,g.fresh,fun i hi => by
      rw [eq]
      obtain ⟨I,inst,v,hv,_⟩ := g.walk i hi
      exact ⟨I,inst,v,hv⟩⟩
  obtain ⟨pin,pool',hp⟩ := RouteLayer.arrange hn given hmn
  let S := { L with pin := pin, pool := pool' }
  refine ⟨S,(RouteLayer.density hn given (Nat.zero_le _)).2,?_,?_,?_⟩
  · intro i b c hi ha hb hh
    obtain ⟨sub,card,fresh,_⟩ := hp i hi
    refine ⟨hb,hh,g.nest i hi,fun j => fresh j (by omega),g.low _ hi,
      ?_,fun a ha => (g.cut i hi.le a).mp ha,(RouteLayer.density hn given hi).1,sub,?_,?_⟩
    · apply (mul_le_mul_of_nonneg_left (g.avg _ hi) (by unfold cap; positivity)).trans
      unfold cap
      have := hn.pos
      field_simp
      exact le_rfl
    · change 2*c ≤ (pool' i).card
      omega
    · change cap n * ((pool' i).card:ℝ) ≤ _
      rw [card]; exact pool hn hm
  · intro i b hi hb
    exact (hp i hi).2.2.2 b hb
  · intro i D hi
    obtain ⟨I,inst,w,hw,hl⟩ := g.walk i hi
    have hw' : w.Good S z i (C * 2^i / 100) :=
      ⟨hw.fixed,hw.short,hw.low,hw.flat,hw.bad,hw.two⟩
    refine ⟨_,bill hc i,?_⟩
    have aux := BlockStopTree.single (D := D) (ord := ord) hn.pos hk hw' hl
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at aux

end
end Six.BlockStop
