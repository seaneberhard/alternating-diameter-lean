import Six.WalkTrainSource
import Six.WalkTrainDecode
import Six.WalkTrainCost

/-! Two separation scales enter the training read. Short differences
of powers satisfy the fixed test in the combined metric, while the
ordinary third test bounds fixed letters of the power itself.
Paper.tex 1460–1487 and 2193–2231. -/
noncomputable section
namespace Six.WalkTrainRead
open Real Finset Babai.Alt Diameter250 GroupDiameter OnAlt WalkState WalkAverage
open WalkMasks WalkTrainSource WalkDecode RouteCoset WalkStabiliser

variable {n k a b m D : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {v s t r τ : ℝ} {ord : Ordinary (A n)}

def Short (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (u : A n) (v : ℝ) (D : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ 10000*D → len (metric z ord) (u^i) ≤ v / 10^80

theorem lift (hn : Room n) (prep : Filtered u D a b m)
    (test : ¬ Training.Fixed z ord v) (hv : 0 < v) (hu : Short z ord u v D)
    (ht : t ≤ 10^40*v) {l : ℕ} (hl : 0 < l) (hl' : l ≤ 10000*D) :
    Lifts (u^b) (u^l) (WalkBuild.ball z ord t) (WalkLift.multiplicity n) :=
  WalkTrainLift.lifts test hn hv
    (fun _ h => ((mem_ball (metric z ord)).mp h).trans ht)
    (fun i hi hi' => (hu i hi (hi'.trans hl')).trans (div_le_self hv.le (by norm_num)))
    hl (hl'.trans (Nat.mul_le_mul_left _ prep.top)) prep.marks

theorem retain_aux (hn : Room n) (prep : Filtered u D a b m)
    (test : ¬ Training.Fixed z ord v) (hv : 0 < v) (hu : Short z ord u v D)
    (hs : v ≤ s) (hst : s ≤ t) (ht : t ≤ 10^40*v)
    (hrange : τ = 0.01 ∨ (s ≤ 0.03*t ∧ τ = 0.0004))
    (hr : 0 < r) (hcost : radiusSq s t τ ≤ r^2)
    {g : A n} (hg : g ∈ WalkBuild.ball z ord s)
    (hmax : maxSlice (u^b) (WalkBuild.ball z ord s) =
       (slice (u^b) (WalkBuild.ball z ord s) g).card)
    {p : Draw (A n)} (hp : Tiny z ord p v)
    (pred : WalkOrdCost.Predict p (u^b) g u a (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)) :
    WalkReading.Retained (u^b) (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)
      (WalkBuild.ball z ord r) (WalkBuild.loss n) := by
  obtain ⟨tests,E,many,h⟩ := pred
  have ha := prep.pos
  have ha' := prep.small.trans prep.top
  have h0 : ∀ l : ℕ, 0 < l → l ≤ 10000*a → len (metric z ord) (u^l) ≤ v / 10^80 :=
    fun l h1 h2 => hu l h1 (h2.trans (Nat.mul_le_mul_left _ prep.small))
  have h1 : v / 10^70 ≤ s := (div_le_self hv.le (by norm_num)).trans hs
  have hτ : 0.0004 ≤ τ := by rcases hrange with e|⟨_,e⟩ <;> norm_num [e]

  let e : WalkFreeze.Experiment z ord (u^b) g u (WalkBuild.ball z ord s)
      (WalkBuild.ball z ord t) s t :=
    ⟨Index (A n), (draws p).I, (draws p).μ, (draws p).nn, (draws p).mass,
      (fun i => i.2.1⁻¹ * i.2.2.1), (fun i => i.1), (fun i => diff u a i.2.2.2),
      (by
        intro i hi
        change i ∈ p.I ×ˢ (p.I ×ˢ (p.I ×ˢ pairs.I)) at hi
        obtain ⟨l,hl,hl',_,he⟩ := difference u ha ha'
          (mem_product.mp (mem_product.mp (mem_product.mp hi).2).2).2
        exact ⟨l,hl,hl',he⟩),
      (fun i => tests (diff u a i.2.2.2)), E, many,
      (fun d hd x hx => fail p (fun i => let U := diff u a i.2.2.2
        if x ∈ CycleRead.letters (tests U).first (tests U).second
          (masks g (i.2.1⁻¹ * i.2.2.1) i.1) (convert g U d) then 0 else 1)
        (h d hd x hx)),
      (fun _ hi _ hd => WalkTrainCost.bound h0 hp hv ha ha' h1 hst (by norm_num) hi hd),
      WalkTrainCost.energy h0 hp hv ha' h1 hst hg (u^b)⟩
  refine WalkTrainDecode.retained e hn test hv hg hmax
    (fun _ hx => ((mem_ball (metric z ord)).mp hx).trans (hst.trans ht))
    (hv.le.trans hs) hst ((hv.trans_le hs).trans_le hst) hrange
    (fun _ hi _ hd => WalkTrainCost.bound h0 hp hv ha ha' h1 hst hτ hi hd)
    (WalkBuild.mult_pos hn) ?_ (fun _ hx => (mem_ball _).mpr
      (hx.trans (Real.sqrt_le_iff.mpr ⟨hr.le,hcost⟩)))
  intro i hi
  change i ∈ p.I ×ˢ (p.I ×ˢ (p.I ×ˢ pairs.I)) at hi
  change Lifts (u^b) (diff u a i.2.2.2) _ _
  obtain ⟨l,hl,hl',_,he⟩ := WalkTrainCost.difference u ha ha'
    (mem_product.mp (mem_product.mp (mem_product.mp hi).2).2).2
  have hL := lift hn prep test hv hu ht hl (hl'.trans (Nat.mul_le_mul_left _ prep.small))
  rcases he with he|he
  · rw [he]; exact hL
  rw [he]; exact hL.invert

theorem read (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S) (prep : Filtered u D a b m)
    (test : ¬ Training.Fixed z (ordinary hn gen) v)
    (hv : 10^90 ≤ v) (hu : Short z (ordinary hn gen) u v D)
    (hs : v ≤ s) (hst : s ≤ t) (ht : t ≤ 10^40*v)
    (hrange : τ = 0.01 ∨ (s ≤ 0.03*t ∧ τ = 0.0004))
    (hr : 0 < r) (hcost : radiusSq s t τ ≤ r^2) :
    2 * C (u^b) (WalkBuild.ball z (ordinary hn gen) s) ≤
      C (u^b) (WalkBuild.ball z (ordinary hn gen) t) +
        (Training.E z (ordinary hn gen) r - Training.E z (ordinary hn gen) t) +
        WalkBuild.loss n := by
  have hv' : 0 < v := by linarith only [hv]
  obtain ⟨p,hp,hI,hμ⟩ := mask_source hn gen seed hv
  obtain ⟨g,hg,hmax⟩ := maxSlice_attained (u^b)
    (show (WalkBuild.ball z (ordinary hn gen) s).Nonempty from
      ⟨1,ball_one _ (hv'.le.trans hs)⟩)
  have pred := predict hn seed cap prep (v := s) (T := WalkBuild.ball z (ordinary hn gen) t)
    hI hμ hg (fun _ h => WalkBuild.cost_bound h (by linarith only [hv',hs]))
  have h := retain_aux hn prep test hv' hu hs hst ht hrange hr hcost hg hmax hp pred
  exact h.bound ⟨1,ball_one _ ((hv'.le.trans hs).trans hst)⟩ ⟨1,ball_one _ hr.le⟩

end Six.WalkTrainRead
