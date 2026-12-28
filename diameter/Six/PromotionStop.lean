import Six.Promotion
import Six.PromotionStart
import Six.PromotionVolume

/-! The first promotion state, and the two actual starts of the last walk. -/
noncomputable section
open Real GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
variable {n j : ℕ} {S : Finset (A n)} {z : OnAlt.Vector n j}
  {V : Law (A n)} {g : A n} {ord : WalkState.Ordinary (A n)}

theorem levels (hn : Room n) (q : State) (h : Good z ord q) : q.k ≤ q.U := by
  obtain ⟨t,lo,hi,hk,μ,_,short,cost,mix⟩ := h.law
  rw [hk,h.vol]
  exact PromotionVolume.bound hn h.size lo hi μ short cost mix

theorem first (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) : ∃ p, Start (log n) p ∧ Good z (ordinary hn gen) p := by
  let r := exp (√(log (n:ℝ)))
  let ord := ordinary hn gen
  have hr : 1 ≤ r := one_le_exp_iff.mpr (sqrt_nonneg _)
  have ts : 1 ≤ (start n:ℝ) := by exact_mod_cast (show 1 ≤ start n by have := hn.start_low; omega)
  have ht : start n ≤ n := by
    obtain ⟨_,_,a,b,c,_⟩ := SeedScale.bounds (x := 0.0158) hn le_rfl (by norm_num)
      0 (by simp) le_rfl
    omega
  obtain ⟨μ,sym,short,cost,mix⟩ := PromotionStart.law hn gen seed
  have hU : 1 ≤ E z ord r := ts.trans (PromotionVolume.bound hn hr le_rfl ht μ short cost mix)
  let p : State := ⟨r,E z ord r,start n,exp_pos _,zero_lt_one.trans_le hU,zero_lt_one.trans_le ts⟩
  exact ⟨p,⟨rfl,hU,ts⟩,hr,rfl,start n,le_rfl,ht,rfl,μ,sym,short,cost,mix⟩

theorem prepared (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) (loc : Local z (ordinary hn gen)) :
    WalkState.Prepared z (ordinary hn gen) := by
  obtain ⟨p,ini,good⟩ := first hn gen seed
  exact prepared_of_stop hn gen seed (stop hn ini good (levels hn) loc)

end Six.Training
#print axioms Six.Training.prepared
