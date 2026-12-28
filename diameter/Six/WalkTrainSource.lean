import Six.CycleShort
import Six.WalkTrainImage
import Six.WalkTrainPower

/-! The same opening masks and decoding tests work at the smaller
training radii. Paper.tex 1460–1476, 2199–2207 and 3102–3108. -/
noncomputable section
namespace Six.WalkTrainSource
open Real Finset Equiv Babai.Alt Vtlean.NonVN Diameter250 GroupDiameter OnAlt
open RouteExitTuple WalkAverage WalkState WalkMasks CycleInterval CycleList CycleProof

variable {n k a b m D : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {v r : ℝ}

structure Filtered (u : A n) (D a b m : ℕ) : Prop where
  top : D ≤ n
  pos : 0 < a
  small : a ≤ D
  witness : (fixed (u^a)).card = m
  lower : n ≤ m^2
  marks : ∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u.val^b) p).card
  classes : ∀ i, 0 < i → i ≤ D/b → (colour (u^b) i).card ≤ m
  cov : Coverage (u^b) (D/b) m
  good : 9*n ≤ 10*(univ.filter fun x =>
    window n m < period (u^b) x ∧ period (u^b) x ≤ D/b).card

theorem mask_source (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (hv : 10^90 ≤ v) :
    ∃ p : Draw (A n), Tiny z (ordinary hn gen) p v ∧ p.I ⊆ V.support ∧
      ∀ i ∈ p.I, p.μ i ≤ 2 * (asMean V).weight i := by
  let E := WalkCondition.ball (TraceFinal.D z) (v / 10^80)
  have hV : WalkCondition.IsLaw V.mass := ⟨V.mass_nonneg,V.sum_mass⟩
  have hv' : 10 ≤ v / 10^80 := by linarith only [hv]
  have h := WalkCondition.retained_bound (E := E) hV (TraceFinal.D z) (v / 10^80)
    (by linarith only [hv']) (fun g hg => mem_filter.mpr ⟨mem_univ g,hg⟩)
  have hE := seed.energy
  rw [Energy,TraceFinal.energy_eq] at hE
  have hm : 1/2 ≤ WalkCondition.retained E V.mass := by
    by_contra! hm
    have hh : 100 ≤ (v / 10^80)^2 := by nlinarith only [hv']
    linarith only [h,hE,mul_le_mul_of_nonneg_right hm.le (sq_nonneg (v/10^80)),hh]
  have hm' : 0 < WalkCondition.retained E V.mass := by linarith only [hm]
  let μ := WalkCondition.condition E V.mass
  have hl : WalkCondition.IsLaw μ := WalkCondition.condition_law hV hm'
  let I := univ.filter (fun g => μ g ≠ 0)
  have hI : ∑ g ∈ I, μ g = 1 := by
    refine (sum_subset (subset_univ _) ?_).trans hl.2
    exact fun g _ hg => by_contra fun e => hg (mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨⟨I,μ,fun g _ => hl.1 g,hI⟩,?_,?_,?_⟩
  · intro g hg
    have hne : μ g ≠ 0 := (mem_filter.mp hg).2
    obtain ⟨h1,h2⟩ := WalkCondition.condition_support hne
    exact max_le (mem_filter.mp h1).2 ((WalkSource.short hn gen seed h2).trans (by linarith only [hv']))
  · intro g hg
    have hne : μ g ≠ 0 := (mem_filter.mp hg).2
    exact Law.mem_support.mpr (WalkCondition.condition_support hne).2
  · intro i _
    have hh : WalkCondition.retained E V.mass * μ i ≤ V.mass i :=
      WalkCondition.condition_dom hV hm' i
    change μ i ≤ 2 * V.mass i
    linarith only [hh,mul_le_mul_of_nonneg_right hm (hl.1 i)]

theorem peak (hn : Room n) (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (prep : Filtered u D a b m)
    {ij : J × J} (hij : ij ∈ pairs.I) :
    m ≤ (fixed (WalkMasks.diff u a ij)).card ∧
      CycleSecond.Scale n (fixed (WalkMasks.diff u a ij)).card := by
  obtain ⟨l,hl,hl',hd,he⟩ := difference u prep.pos (prep.small.trans prep.top) hij
  have hf : fixed (WalkMasks.diff u a ij) = fixed (u^l) := by
    rcases he with e|e
    · rw [e]
    rw [e,WalkSource.fixed_inv]
  rw [hf]
  have h : m ≤ (fixed (u^l)).card := by
    rw [← prep.witness]
    apply card_le_card
    intro i hi
    rw [mem_fixed,period_dvd] at hi ⊢
    exact hi.trans hd
  exact ⟨h,hn,prep.lower.trans (Nat.pow_le_pow_left h _),WalkSource.ordinary_cap hn seed cap hl hl'⟩
theorem filtered (hn : Room n) (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (lo : (n:ℝ)^(0.55:ℝ) ≤ D) (top : D ≤ n) :
    ∃ a b m, Filtered u D a b m := by
  have hfix : ∀ i : ℕ, 0 < i → i ≤ D →
      ((fixed (u^i)).card:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ) := by
    intro i hi hi'
    have hl : (i:ℝ) * (n:ℝ)^(1.066:ℝ) ≤ (n:ℝ)^(2.07:ℝ) := by
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi'.trans top)) (by positivity)).trans
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn.pos]
      exact Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
    have he : u^i ≠ 1 := fun e => seed.order.not_ge
      ((Nat.le_of_dvd hi (orderOf_dvd_of_pow_eq_one e)).trans
        ((hi'.trans top).trans (Nat.le_self_pow (by norm_num) n)))
    rw [show (5265/10000:ℝ) = 0.5265 by norm_num]
    exact (cap _ (ball_mono hl (mem_ball_pow (by positivity) seed.short)) he).le
  rw [show (0.55:ℝ) = 55/100 by norm_num] at lo
  obtain ⟨a,b,m,ha,hD,hw,hl,_,_,_,marks,cl,cov,many⟩ :=
    CycleShort.interval hn lo top (WalkTrainImage.period_cap hn seed cap) hfix
  refine ⟨a,b,m,top,ha,hD,hw,hl,?_,cl,cov,many⟩
  simpa only [Subgroup.coe_pow] using marks

theorem predict (hn : Room n) (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (prep : Filtered u D a b m)
    {p : Draw (A n)} (hI : p.I ⊆ V.support) (hμ : ∀ i ∈ p.I, p.μ i ≤ 2 * (asMean V).weight i)
    {P T : Finset (A n)} {g : A n} (hg : g ∈ P)
    (hp : ∀ y ∈ P, TraceFinal.D z y ≤ 100*v) :
    WalkOrdCost.Predict p (u^b) g u a P T := by
  refine ⟨fun U => CycleWalk.tests z v (u^b) (D/b) (fixed U).card,
    univ.filter (fun x => window n m < period (u^b) x ∧ period (u^b) x ≤ D/b),
    prep.good,?_⟩
  intro d hd x hx ij hij Y
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨hm,sc⟩ := peak hn seed cap prep hij
  have hwin := WalkSource.window_mono hn prep.lower hm
  exact CycleWalk.error sc (WalkSource.opened hn seed) (WalkSource.coverage_mono hn prep.cov hwin)
    (fun i hi hi' => (prep.classes i hi hi').trans hm) (U := WalkMasks.diff u a ij)
    rfl p hI hμ hg hp hd (hwin.trans_lt h1) h2 Y

end Six.WalkTrainSource
