import Six.WalkOrdCost
import Six.CycleWalk

/-! Conditioning the actual opening law on low displacement retains
more than half its mass. The ordinary third test also controls every
nonzero difference of multipliers. Paper.tex 2199–2229 and 3244. -/
noncomputable section
namespace Six.WalkSource
open Real Finset Equiv Babai.Alt Vtlean.NonVN Diameter250 GroupDiameter OnAlt
open RouteExitTuple WalkAverage WalkState WalkMasks CycleInterval CycleList CycleProof

variable {n k a b m : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {v r : ℝ}

theorem opened (hn : Room n) (seed : SeedData S V u z) : CycleSecond.Opening (asMean V) := by
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by have := hn.pos; positivity)
      (le_self_pow₀ hn.one.le (by have := hn.start_low; omega : 10*start n ≠ 0))
  apply Babai.Alt.spread_of_mix (seed.law.precise.weaken he)
  have := hn.start_low
  have := hn.toLarge.spare
  omega

theorem large (hn : Room n) (hv : (n:ℝ)^(0.71865:ℝ) ≤ v) : 10 ≤ v / 10^80 := by
  have l : (10:ℝ)^81 ≤ log n ^ 10 := by
    calc
      _ ≤ ((10:ℝ)^9)^10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hn.long]) _
  have h := hn.power (x := 0) (y := 0.71865) (by norm_num)
  rw [rpow_zero,mul_one] at h
  linarith only [h,l,hv]

theorem short (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) {g : A n} (hg : V.mass g ≠ 0) :
    √(length S g / (n:ℝ)^(1.626:ℝ)) ≤ 1 := by
  refine sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
  rw [one_pow,div_le_iff₀ (rpow_pos_of_pos hn.pos _),one_mul]
  exact ((length_iff gen (by positivity)).mpr (seed.law.short g hg)).trans
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))


theorem mask_source (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (hv : (n:ℝ)^(0.71865:ℝ) ≤ v) :
    ∃ p : Draw (A n), Tiny z (ordinary hn gen) p v ∧ p.I ⊆ V.support ∧
      ∀ i ∈ p.I, p.μ i ≤ 2 * (asMean V).weight i := by
  let E := WalkCondition.ball (TraceFinal.D z) (v / 10^80)
  have hV : WalkCondition.IsLaw V.mass := ⟨V.mass_nonneg,V.sum_mass⟩
  have hv' := large hn hv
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
    exact max_le (mem_filter.mp h1).2 ((short hn gen seed h2).trans (by linarith only [hv']))
  · intro g hg
    have hne : μ g ≠ 0 := (mem_filter.mp hg).2
    exact Law.mem_support.mpr (WalkCondition.condition_support hne).2
  · intro i _
    have hh : WalkCondition.retained E V.mass * μ i ≤ V.mass i :=
      WalkCondition.condition_dom hV hm' i
    change μ i ≤ 2 * V.mass i
    linarith only [hh,mul_le_mul_of_nonneg_right hm (hl.1 i)]

theorem ordinary_cap (hn : Room n) (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    {l : ℕ} (hl : 0 < l) (hl' : l ≤ 10000*n) :
    ((fixed (u^l)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ) := by
  have h1 : (l:ℝ) ≤ 10000 * (n:ℝ) := by exact_mod_cast hl'
  have h2 : (10000:ℝ) ≤ log n ^ 10 :=
    (by linarith only [hn.long] : 10000 ≤ log n).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by norm_num))
  have h3 : (l:ℝ) * (n:ℝ)^(1.066:ℝ) ≤ (n:ℝ)^(2.07:ℝ) := by
    apply (mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))) (by positivity)).trans
    rw [mul_assoc,mul_comm (n:ℝ) ((n:ℝ) ^ _),← Real.rpow_add_one hn.pos.ne']
    exact hn.power (by norm_num)
  have h4 : u^l ≠ 1 := by
    intro e
    have ho := Nat.le_of_dvd hl (orderOf_dvd_of_pow_eq_one e)
    have h5 : 10000 * n ≤ n^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (hn.size.trans (Nat.le_self_pow (by norm_num) n))
    exact seed.order.not_ge (ho.trans (hl'.trans h5))
  exact (cap _ (ball_mono h3 (mem_ball_pow (by positivity) seed.short)) h4).le.trans
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

theorem fixed_inv (g : A n) : fixed g⁻¹ = fixed g := by
  ext i
  rw [mem_fixed,mem_fixed]
  change g.val.symm i = i ↔ _
  rw [Equiv.symm_apply_eq,eq_comm]

theorem peak (hn : Room n) (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (prep : CycleStart.Prepared S u ((n:ℝ)^(2.07:ℝ)) r a b m)
    {ij : J × J} (hij : ij ∈ pairs.I) :
    m ≤ (fixed (WalkMasks.diff u a ij)).card ∧
      CycleSecond.Scale n (fixed (WalkMasks.diff u a ij)).card := by
  obtain ⟨l,hl,hl',hd,he⟩ := difference u prep.index_pos prep.index_le hij
  have hf : fixed (WalkMasks.diff u a ij) = fixed (u^l) := by
    rcases he with e|e
    · rw [e]
    rw [e,fixed_inv]
  rw [hf]
  have h : m ≤ (fixed (u^l)).card := by
    rw [← prep.witness]
    apply card_le_card
    intro i hi
    rw [mem_fixed,period_dvd] at hi ⊢
    exact hi.trans hd
  exact ⟨h,hn,prep.lower.trans (Nat.pow_le_pow_left h _),ordinary_cap hn seed cap hl hl'⟩


theorem window_mono (hn : Room n) {d : ℕ} (hm : n ≤ m^2) (hle : m ≤ d) :
    window n d ≤ window n m := by
  have hm' : 0 < m := by
    by_contra! h
    have := hn.size
    have : m = 0 := by omega
    rw [this] at hm
    norm_num at hm
    omega
  have hl := hn.plus
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hle)

theorem coverage_mono (hn : Room n) {d N : ℕ} {w : A n}
    (h : Coverage w N m) (hwin : window n d ≤ window n m) : Coverage w N d := by
  have hl := hn.plus
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,ht,hN⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,hwin.trans_lt ht,hN⟩

theorem samples (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S) (hv : (n:ℝ)^(0.71865:ℝ) ≤ v)
    (prep : CycleStart.Prepared S u ((n:ℝ)^(2.07:ℝ)) r a b m)
    (cov : Coverage (u^b) (n/b) m) :
    WalkBuild.Samples z (ordinary hn gen) u (u^b) v := by
  obtain ⟨p,hp,hI,hμ⟩ := mask_source hn gen seed hv
  refine WalkOrdCost.build (WalkSeed.small hn seed gen hv) hp
    ((rpow_pos_of_pos hn.pos _).trans_le hv) prep.index_pos prep.index_le ?_
  intro s t _ hst ht g hg
  refine ⟨fun U => CycleWalk.tests z v (u^b) (n/b) (fixed U).card,
    univ.filter (fun x => window n m < period (u^b) x ∧ period (u^b) x ≤ n/b),
    prep.good,?_⟩
  intro d hd x hx ij hij Y
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨hm,sc⟩ := peak hn seed cap prep hij
  have hwin := window_mono hn prep.lower hm
  exact CycleWalk.error sc (opened hn seed) (coverage_mono hn cov hwin)
    (fun i hi hi' => (prep.classes i hi hi').trans hm) (U := WalkMasks.diff u a ij)
    rfl p hI hμ hg (fun _ hy => WalkBuild.cost_bound hy (hst.trans ht)) hd
    (hwin.trans_lt h1) h2 Y

end Six.WalkSource
