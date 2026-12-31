import Formation.Step42

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CycleJointError.lean -/
/-! Joint recovery under the stronger error budget in paper.tex,
lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleTrue Six.CycleWrong
  Six.CycleProof Six.CycleMasks
namespace Six.CycleJointError

variable {n m N : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c : A n} {x : Fin n}

def success (C : Finset (A n)) (w a c u : A n) (N m : ℕ) (x : Fin n) (p : A n × A n) :=
  x ∈ CycleRead.letters
    (CycleRead.firstTest (view C) w.val N (window n m) (quota n m) (thresholdScore w N m))
    (CycleRead.secondTest (view C) w.val (window n m)) (mask p) (a.val,c.val,u.val)

theorem error (sc : Scale n m) (law : Opening μ) (cov : Coverage w N m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) (hu : (fixed u).card = m)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hc : c ∈ C) (hx : window n m ≤ period w x) :
    (μ.independent μ).prob (fun p => ¬ success C w a c u N m x p) ≤ 93/1000000000 := by
  let L (p : A n × A n) := ¬ ∀ y, accept C w a c u m x y p.2 p.1 ↔ y = a.val x
  have l : (μ.independent μ).prob L ≤ 11/1000000000 := by
    rw [Law.independent_swap,Law.independent_prob]
    exact μ.cap _ _ (fun V _ => CycleSharpSecond.second sc law comm ha hx c hu V)
  let P (y : Fin n) (p : A n × A n) :=
    pass C w a c u N (window n m) (quota n m) (thresholdScore w N m) x y p
  have r : (μ.independent μ).prob (fun p => ¬ ∀ y, P y p ↔ y = c.val x) ≤ 82/1000000000 := by
    have good := CycleSharpTrue.true_bound sc law hx comm ha hc classes hu cov
    have bad := CycleSharpWrong.false_bound sc law hx comm ha hc
      (fun d _ _ => CycleDecay.joint_strong sc law classes c d hx) u
    refine ((μ.independent μ).split_le ?_).trans ((add_le_add good bad).trans (by norm_num))
    intro p _ h
    by_contra! e
    apply h
    intro y
    constructor
    · exact fun h => by_contra fun he => e.2 y he h
    rintro rfl
    exact e.1
  refine ((μ.independent μ).split_le ?_).trans ((add_le_add r l).trans (by norm_num))
  intro p _ h
  by_contra e
  obtain ⟨he,he'⟩ := not_or.mp e
  apply h
  refine CycleRead.mem_letters.mpr ⟨not_not.mp he,?_⟩
  simp_rw [second_word]
  exact not_not.mp he'

end Six.CycleJointError
end
end

section
/- Six/CycleShift.lean -/
/-!
# Translating and conditioning opening masks

Paper.tex, lines 2199–2207. The equally weighted mixture of two translates
still satisfies opening accuracy. If conditioning retains half the mass,
the desired two independent translated draws cost at most a factor of 16.
-/
noncomputable section
open Real Finset Babai Babai.Alt Diameter250 Six.WalkAverage Six.CycleSecond
namespace Six.CycleShift

variable {n : ℕ} {B : Finset (A n)} {μ : Babai.Law B}

def both (μ : Babai.Law B) (a b : A n) : Babai.Law (univ : Finset (A n)) where
  mean := {
    toFun := fun f => (μ.mean (fun g => f (a*g)) + μ.mean (fun g => f (b*g)))/2
    map_add' := by
      intro f g
      simp only [Pi.add_apply,Law.mean_add]
      ring
    map_smul' := by
      intro r f
      simp only [Pi.smul_apply,smul_eq_mul,Law.scale,RingHom.id_apply]
      ring }
  cap := by
    intro f c h
    change (μ.mean (fun g => f (a*g)) + μ.mean (fun g => f (b*g)))/2 ≤ c
    linarith only [μ.cap (fun g => f (a*g)) c (fun _ _ => h _ (mem_univ _)),
      μ.cap (fun g => f (b*g)) c (fun _ _ => h _ (mem_univ _))]

lemma spread (law : Opening μ) (a b : A n) : Opening (both μ a b) := by
  intro j hj x y
  have e (c : A n) : μ.prob (fun g => (c*g) • x = y) = μ.prob (fun g => g • x = c⁻¹ • y) := by
    apply μ.prob_congr
    intro g _
    change c • (g • x) = y ↔ _
    exact eq_inv_smul_iff.symm
  change |(μ.prob (fun g => (a*g) • x = y) + μ.prob (fun g => (b*g) • x = y))/2 - _| ≤ _
  rw [e,e]
  have h₁ := abs_le.mp (law j hj x (a⁻¹ • y))
  have h₂ := abs_le.mp (law j hj x (b⁻¹ • y))
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

lemma cost (p : Draw (A n)) (hp : p.I ⊆ B) (hμ : ∀ i ∈ p.I, p.μ i ≤ 2 * μ.weight i)
    (a b : A n) (f : A n → ℝ) (nn : ∀ g, 0 ≤ f g) (c : A n) (hc : c = a ∨ c = b) :
    p.avg (fun i => f (c*i)) ≤ 4 * (both μ a b).mean f := by
  have lower (d : A n) : 0 ≤ μ.mean (fun i => f (d*i)) := μ.lower _ _ (fun _ _ => nn _)
  have h : p.avg (fun i => f (c*i)) ≤ 2*μ.mean (fun i => f (c*i)) := by
    rw [μ.weighted,mul_sum]
    refine le_trans (sum_le_sum (s:=p.I) (fun i hi =>
      (mul_le_mul_of_nonneg_right (hμ i hi) (nn (c*i))).trans_eq (mul_assoc _ _ _))) ?_
    exact sum_le_sum_of_subset_of_nonneg hp (fun i _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (μ.weight_nonneg _) (nn _)))
  change _ ≤ 4*((μ.mean (fun g => f (a*g)) + μ.mean (fun g => f (b*g)))/2)
  have lo₁ := lower a
  have lo₂ := lower b
  rcases hc with rfl|rfl <;> linarith only [h,lo₁,lo₂]

lemma pair_cost (p : Draw (A n)) (hp : p.I ⊆ B) (hμ : ∀ i ∈ p.I, p.μ i ≤ 2 * μ.weight i)
    (a b : A n) (P : A n × A n → Prop) :
    p.avg (fun i => p.avg (fun j => bit (P (a*i,b*j)))) ≤
      16 * ((both μ a b).independent (both μ a b)).prob P := by
  let ν := both μ a b
  let f (g : A n) := ν.prob (fun d => P (g,d))
  have h (i) : p.avg (fun j => bit (P (a*i,b*j))) ≤ 4*f (a*i) :=
    cost p hp hμ a b (fun d => bit (P (a*i,d))) (fun _ => bit_pos _) b (.inr rfl)
  calc
    _ ≤ p.avg (fun i => 4*f (a*i)) :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i) (p.nn i hi))
    _ = 4 * p.avg (fun i => f (a*i)) := by
      unfold Draw.avg
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ ≤ 4 * (4*ν.mean f) := mul_le_mul_of_nonneg_left
      (cost p hp hμ a b f (fun _ => ν.prob_nonneg _) a (.inl rfl)) (by norm_num)
    _ = _ := by rw [Law.independent_prob,←mul_assoc]; norm_num; rfl

end Six.CycleShift
end
end

section
/- Six/CycleWalk.lean -/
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
end

section
/- Six/WalkSource.lean -/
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
end
end

section
/- Six/WalkComplete.lean -/
/-! The reading input of the last walk follows from the seed, the
ordinary third test, and failure of the current displacement test.
No mask, count, lifting or moment hypotheses remain.
See paper.tex lines 2193–2231 and 3244–3246. -/

noncomputable section
namespace Six.WalkComplete
open Real Babai.Alt Diameter250 GroupDiameter OnAlt WalkState

variable {n k N : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k} {x s r t e d l W σ : ℝ} {ν : A n → ℝ}

theorem reading (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : WalkSeed.Third S)
    (h : State z (ordinary hn gen) x s N ν) (ch : Choice n x s t r e d l W σ)
    (no : ¬ Hit z s r) :
    ReadingAt z (ordinary hn gen) x s r N := by
  obtain ⟨a,b,m,p⟩ := WalkSeed.prepare hn seed cap ch.limits.rho_high
  obtain ⟨b',prep,cov⟩ := CycleProof.filter_with_coverage hn p
  exact WalkBuild.reading hn h (WalkSeed.test no) ch.limits.rho_low ch.limits.rho_high
    ((rpow_pos_of_pos hn.pos _).trans_le ch.large) prep (WalkSeed.small hn seed gen ch.large)
    (WalkSource.samples hn gen seed cap ch.large prep cov)

end Six.WalkComplete
#print axioms Six.WalkComplete.reading
end
end
