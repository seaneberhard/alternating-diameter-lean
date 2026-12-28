import Six.CycleJointError
import Six.CycleShift
import Six.WalkDecode

/-! Reading after conditioning, paper.tex, lines 2199–2207. The first draw
Y is arbitrary. Subsequent draws may be conditioned to any event of
probability at least one half. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleTrue Six.CycleProof
  Six.WalkDecode Six.WalkAverage Six.RouteCoset
namespace Six.CycleWalk

variable {n k m N : ℕ} {B S T : Finset (A n)} {μ : Babai.Law B}
  {U w a : A n} {x : Fin n} {z : OnAlt.Vector n k} {s : ℝ}

def tests (z : OnAlt.Vector n k) (s : ℝ) (w : A n) (N m : ℕ) : Tests n :=
  ⟨CycleRead.firstTest (view (candidates z s w)) w.val N (window n m)
    (quota n m) (thresholdScore w N m),
    CycleRead.secondTest (view (candidates z s w)) w.val (window n m)⟩

theorem error (sc : Scale n m) (law : Opening μ)
    (cov : Coverage w N m) (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (hu : (fixed U).card = m) (p : Draw (A n)) (hp : p.I ⊆ B)
    (hμ : ∀ i ∈ p.I, p.μ i ≤ 2 * μ.weight i) (ha : a ∈ S)
    (hS : ∀ g ∈ S, TraceFinal.D z g ≤ 100*s)
    {t : Data n} (ht : t ∈ triples w a S T)
    (hx : window n m < period w x) (_hx' : period w x ≤ N) (Y : A n) :
    p.avg (fun Q => p.avg (fun Y' =>
      if x ∈ CycleRead.letters (tests z s w N m).first (tests z s w N m).second
        (masks a (Y⁻¹*Y') Q) (convert a U t) then 0 else 1)) ≤ 2/1000000 := by
  let C := candidates z s w
  let f := (t.1 * a⁻¹)⁻¹
  let c := t.2.1 * a⁻¹
  let u := conjugate U t.2.2
  have comm (g) (hg : g ∈ C) := (mem_filter.mp hg).2.2
  obtain ⟨h₁,h₂⟩ := belongs (U:=U) ha hS ht
  have h₁' : f ∈ C := by
    change f.val ∈ view C at h₁
    obtain ⟨g,hg,e⟩ := mem_image.mp h₁
    exact (show g = f from Subtype.ext e) ▸ hg
  have h₂' : c ∈ C := by
    change c.val ∈ view C at h₂
    obtain ⟨g,hg,e⟩ := mem_image.mp h₂
    exact (show g = c from Subtype.ext e) ▸ hg
  have hv : (fixed u).card = m := by
    unfold u conjugate
    simpa [signal] using (fixed_conjugate (t.2.2)⁻¹ U).trans hu
  let P := fun pair => ¬ CycleJointError.success C w f c u N m x pair
  have prob := CycleJointError.error sc (CycleShift.spread law a Y⁻¹) cov classes
    hv comm h₁' h₂' hx.le
  have bound : p.avg (fun i => p.avg (fun j => bit (P (a*i,Y⁻¹*j)))) ≤ 2/1000000 := (CycleShift.pair_cost p hp hμ a Y⁻¹ P).trans
    ((mul_le_mul_of_nonneg_left prob (by norm_num : (0:ℝ) ≤ 16)).trans (by norm_num))
  refine le_trans (le_of_eq ?_) bound
  congr 1
  funext Q
  congr 1
  funext Y'
  split
  · rename_i h
    exact (bit_no (not_not.mpr h)).symm
  rename_i h
  exact (bit_yes h).symm

end Six.CycleWalk
end
