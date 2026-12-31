import Formation.Step43
import Refine.Volume
import Mathlib.Algebra.Field.GeomSum

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/WalkTrainPower.lean -/
noncomputable section
namespace Six.WalkSeed

open Real Equiv Babai.Alt Diameter250 Vtlean.NonVN GroupDiameter OnAlt
open TraceFinal WalkState

variable {n k N : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k} {x s r t e d l W σ : ℝ} {ν : A n → ℝ}

theorem cheapTraining (hn : Room n) (seed : TrainingSeed S V u z)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (j : ℕ) :
    WalkStabiliser.len (metric z (ordinary hn gen)) (u^j) ≤
      6 * (1 + (j:ℝ) / cutoff n) := by
  have hc : 0 < (cutoff n:ℝ) := by exact_mod_cast cutoff_pos hn
  have hw : length S (u^j) ≤ (j:ℝ) * length S u := by
    induction j with
    | zero => simp [length_unit]
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (length_sub gen _ _).trans (add_le_add_left ih _)
  have hl : length S (u^j) / (n:ℝ)^(1.626:ℝ) ≤ (j:ℝ) / cutoff n := by
    rw [div_le_div_iff₀ (rpow_pos_of_pos hn.pos _) hc]
    linarith only [mul_le_mul_of_nonneg_right hw hc.le,
      mul_le_mul_of_nonneg_left (power_word hn gen seed.short) (Nat.cast_nonneg (α:=ℝ) j)]
  apply max_le (seed.powers j)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,hl.trans ?_⟩
  nlinarith [show 0 ≤ (j:ℝ) / cutoff n by positivity, sq_nonneg ((j:ℝ) / cutoff n)]

end Six.WalkSeed
end

/-!
# Powers at the selected training radius
Paper, lines 3100 and 3126–3149. The threshold contributes exp(√log n).
After allowing for the integer part of the seed cutoff, this is enough
to bound all powers used in training by a fixed fraction of the radius.
-/

noncomputable section
namespace Six.WalkTrainPower

open Real Babai.Alt Diameter250 GroupDiameter OnAlt

variable {n k : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k} {q : CostSaving.State} {v : CostTrain.Column}

theorem range (selected : CostTrain.Selected n q v) :
    0.56 ≤ (v.delta : ℝ) / 100 ∧ (v.delta : ℝ) / 100 ≤ 1 := by
  have all : ∀ w ∈ CostTrain.available, 56 ≤ w.delta ∧ w.delta ≤ 100 := by decide
  obtain ⟨lo, hi⟩ := all v selected.1
  have a : (56 : ℝ) ≤ v.delta := by exact_mod_cast lo
  have b : (v.delta : ℝ) ≤ 100 := by exact_mod_cast hi
  constructor <;> linarith only [a, b]

theorem delta (hn : Room n) (selected : CostTrain.Selected n q v) :
    (n : ℝ) ^ (0.55 : ℝ) ≤ (⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ : ℝ) ∧
      ⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ ≤ n := by
  obtain ⟨lo, hi⟩ := range selected
  constructor
  · apply (WalkSeed.cutoff_lower hn).trans
    exact Nat.cast_le.mpr (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn.one.le lo))
  · apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hn.one.le hi).trans_eq (Real.rpow_one _)

theorem big (hn : Room n) (selected : CostTrain.Selected n q v) : (10 : ℝ)^90 ≤ q.r := by
  have root : (1000 : ℝ) ≤ √(log n) :=
    Real.le_sqrt_of_sq_le (by linarith only [hn.long])
  have huge : (10 : ℝ)^90 ≤ exp (√(log n)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), root]
  exact huge.trans selected.2

theorem standard (hn : Room n) (p : CostTrain.Standard n q v) :
    CostTrain.Selected n q v := by
  have all : ∀ w ∈ CostTrain.available, 56 ≤ w.delta := by decide
  have a : (56 : ℝ) ≤ v.delta := by exact_mod_cast all v p.1
  refine ⟨p.1, le_trans ?_ p.2⟩
  unfold CostTrain.threshold
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn.one.le (by linarith only [a]))

theorem scaled (hn : Room n) (p : CostTrain.Standard n q v) :
    (10 : ℝ)^90 * (n : ℝ)^((v.delta : ℝ)/100 - 0.56) ≤ q.r := by
  have root : (1000 : ℝ) ≤ √(log n) :=
    Real.le_sqrt_of_sq_le (by linarith only [hn.long])
  have huge : (10 : ℝ)^90 ≤ exp (√(log n)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), root]
  exact (mul_le_mul_of_nonneg_right huge (rpow_pos_of_pos hn.pos _).le).trans p.2

theorem powers (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V u z) (selected : CostTrain.Standard n q v) :
    ∀ l : ℕ, 0 < l → l ≤ 10000 * ⌊(n : ℝ)^((v.delta : ℝ)/100)⌋₊ →
      WalkStabiliser.len (WalkState.metric z (OnAlt.ordinary hn gen)) (u^l) ≤ q.r / 10^80 := by
  intro l _ hl
  have hc : 0 < (cutoff n : ℝ) := by exact_mod_cast cutoff_pos hn
  have hc1 : 1 ≤ (cutoff n : ℝ) := Nat.one_le_cast.mpr (cutoff_pos hn)
  have cf : (n : ℝ)^(0.56 : ℝ) ≤ 2 * (cutoff n : ℝ) := by
    unfold cutoff at hc1 ⊢
    linarith only [Nat.lt_floor_add_one ((n : ℝ)^(0.56 : ℝ)), hc1]
  let d := (v.delta : ℝ) / 100 - 0.56
  have base : 1 ≤ (n : ℝ)^d := Real.one_le_rpow hn.one.le (sub_nonneg.mpr (range (standard hn selected)).1)
  have cast : (l : ℝ) ≤ 10000 * (⌊(n : ℝ)^((v.delta : ℝ)/100)⌋₊ : ℝ) := by exact_mod_cast hl
  have bound : (l : ℝ) / cutoff n ≤ 20000 * (n : ℝ)^d := by
    rw [div_le_iff₀ hc]
    apply cast.trans
    apply (mul_le_mul_of_nonneg_left
      (Nat.floor_le (rpow_pos_of_pos hn.pos ((v.delta : ℝ)/100)).le)
      (show (0 : ℝ) ≤ 10000 by norm_num)).trans
    have product : (n : ℝ)^d * (n : ℝ)^(0.56 : ℝ) = (n : ℝ)^((v.delta : ℝ)/100) := by
      rw [← Real.rpow_add hn.pos, show d + 0.56 = (v.delta : ℝ)/100 by unfold d; ring]
    rw [← product]
    linarith only [mul_le_mul_of_nonneg_left cf (rpow_pos_of_pos hn.pos d).le]
  apply (WalkSeed.cheapTraining hn seed gen l).trans
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (scaled hn selected)
  change _ ≤ 10^90 * (n : ℝ)^d
  linarith only [base, bound]

end Six.WalkTrainPower

#print axioms Six.WalkTrainPower.delta
#print axioms Six.WalkTrainPower.big
#print axioms Six.WalkTrainPower.powers
end
end

section
/- Six/WalkTrainImage.lean -/
/-!
# The training alphabet and images of arbitrary tuples

Paper, lines 1948–1972, 3100 and 3246. Restricting a tuple image to
the training alphabet is a coordinatewise condition. Repetitions are
permitted. The ordinary test bounds every period of the seed.
-/

noncomputable section
namespace Six.WalkTrainImage

open Real Finset Babai.Alt Diameter250 GroupDiameter Vtlean.NonVN OnAlt WalkState

variable {n k t : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k}

theorem image (u : A n) (d : ℕ) (z : OnAlt.Vector n k) (ord : WalkState.Ordinary (A n))
    (r : ℝ) (x : Fin t → Fin n) :
    PromoInsert.imagesIn (Function.Embedding.subtype fun j => j ∈ CyclePredict.colour u.val d)
      ((WalkStabiliser.ball (metric z ord) r).image Subtype.val) x =
    (WalkStabiliser.orbit (metric z ord) x r).filter
      (fun y => ∀ i, y i ∈ CyclePredict.colour u.val d) := by
  rw [PromoInsert.imagesIn, WalkStabiliser.orbit, Finset.image_image]
  apply Finset.filter_congr
  intro y _
  constructor
  · intro h i
    obtain ⟨b, hb⟩ := h i
    rw [← hb]
    exact b.property
  · exact fun h i => ⟨⟨y i, h i⟩, rfl⟩

theorem period_eq (u : A n) (x : Fin n) : CyclePredict.period u.val x = period u x := rfl

theorem fixes (u : A n) (d : ℕ) (x : Fin t → Fin n)
    (hx : ∀ i, x i ∈ CyclePredict.colour u.val d) : u^d • x = x := by
  funext i
  change (u^d).val (x i) = x i
  rw [period_dvd, ← period_eq, CyclePredict.mem_colour.mp (hx i)]

theorem period_cap (_hn : Room n) (_seed : TrainingSeed S V u z) (cap : PowerCap u)
    (x : Fin n) : (period u x : ℝ) ≤ (n : ℝ)^(5265/10000 : ℝ) := by
  have count : period u x ≤ (fixed (u ^ period u x)).card :=
    (period_le_colour u x).trans (Finset.card_le_card (colour_fixed (dvd_refl _)))
  rw [show (5265/10000 : ℝ) = 0.5265 by norm_num]
  exact (Nat.cast_le.mpr count).trans (cap _ (period_pos u x) (by have := period_le u x; omega))

end Six.WalkTrainImage

#print axioms Six.WalkTrainImage.image
#print axioms Six.WalkTrainImage.period_eq
#print axioms Six.WalkTrainImage.fixes
#print axioms Six.WalkTrainImage.period_cap
end
end

section
/- Six/WalkTrainSource.lean -/
noncomputable section
namespace Six.WalkSource
open Real Finset Equiv Babai.Alt Vtlean.NonVN Diameter250 GroupDiameter OnAlt
open RouteExitTuple WalkAverage WalkState WalkMasks CycleInterval CycleList CycleProof

variable {n k a b m : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {v r : ℝ}

theorem openedTraining (hn : Room n) (seed : TrainingSeed S V u z) : CycleSecond.Opening (asMean V) := by
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by have := hn.pos; positivity)
      (le_self_pow₀ hn.one.le (by have := hn.start_low; omega : 10*start n ≠ 0))
  apply Babai.Alt.spread_of_mix (seed.law.precise.weaken he)
  have := hn.start_low
  have := hn.toLarge.spare
  omega

theorem shortTraining (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V u z) {g : A n} (hg : V.mass g ≠ 0) :
    √(length S g / (n:ℝ)^(1.626:ℝ)) ≤ 1 := by
  refine sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
  rw [one_pow,div_le_iff₀ (rpow_pos_of_pos hn.pos _),one_mul]
  exact ((length_iff gen (by positivity)).mpr (seed.law.short g hg)).trans
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))



end Six.WalkSource
end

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
    (seed : TrainingSeed S V u z) (hv : 10^90 ≤ v) :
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
    exact max_le (mem_filter.mp h1).2 ((WalkSource.shortTraining hn gen seed h2).trans (by linarith only [hv']))
  · intro g hg
    have hne : μ g ≠ 0 := (mem_filter.mp hg).2
    exact Law.mem_support.mpr (WalkCondition.condition_support hne).2
  · intro i _
    have hh : WalkCondition.retained E V.mass * μ i ≤ V.mass i :=
      WalkCondition.condition_dom hV hm' i
    change μ i ≤ 2 * V.mass i
    linarith only [hh,mul_le_mul_of_nonneg_right hm (hl.1 i)]

theorem peak (hn : Room n) (_seed : TrainingSeed S V u z) (cap : PowerCap u)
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
  exact ⟨h,hn,prep.lower.trans (Nat.pow_le_pow_left h _),(cap _ hl hl').trans
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))⟩
theorem filtered (hn : Room n) (seed : TrainingSeed S V u z) (cap : PowerCap u)
    (lo : (n:ℝ)^(0.55:ℝ) ≤ D) (top : D ≤ n) :
    ∃ a b m, Filtered u D a b m := by
  have hfix : ∀ i : ℕ, 0 < i → i ≤ D →
      ((fixed (u^i)).card:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ) := by
    intro i hi hi'
    rw [show (5265/10000:ℝ) = 0.5265 by norm_num]
    exact cap i hi (by have := hi'.trans top; omega)
  rw [show (0.55:ℝ) = 55/100 by norm_num] at lo
  obtain ⟨a,b,m,ha,hD,hw,hl,_,_,_,marks,cl,cov,many⟩ :=
    CycleShort.interval hn lo top (WalkTrainImage.period_cap hn seed cap) hfix
  refine ⟨a,b,m,top,ha,hD,hw,hl,?_,cl,cov,many⟩
  simpa only [Subgroup.coe_pow] using marks

theorem predict (hn : Room n) (seed : TrainingSeed S V u z) (cap : PowerCap u)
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
  exact CycleWalk.error sc (WalkSource.openedTraining hn seed) (WalkSource.coverage_mono hn prep.cov hwin)
    (fun i hi hi' => (prep.classes i hi hi').trans hm) (U := WalkMasks.diff u a ij)
    rfl p hI hμ hg hp hd (hwin.trans_lt h1) h2 Y

end Six.WalkTrainSource
end
end

section
/- Six/WalkTrainLift.lean -/
/-!
# Lifts for training at the combined length

Paper.tex, lines 176–184, 1403–1407, 2193–2207 and 3228–3246.
The separation test is applied to differences of conjugates inside the
training ball. Only the powers up to the chosen exponent d are used.
-/

noncomputable section
namespace Six.WalkTrainLift
open Finset Equiv Real Babai Babai.Alt Diameter250
open Six.WalkState Six.CycleList Six.CycleInterval Six.RouteCoset
open Six.WalkStabiliser Six.CostSaving

variable {n k : ℕ} {z : OnAlt.Vector n k} {s : ℝ} {u : A n}
  {ord : Ordinary (A n)}

theorem len_inv (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (g : A n) :
    len (metric z ord) g⁻¹ = len (metric z ord) g :=
  TraceQuotients.ell_inv _ _ _ (metric z ord).inv g

theorem agreements (test : ¬ Training.Fixed z ord s) (_hn : Room n) (hs : 0 < s)
    {a b : A n} (ha : len (metric z ord) a ≤ 10^41 * s)
    (hb : len (metric z ord) b ≤ 10^41 * s) (hne : a ≠ b) :
    (fixed (a⁻¹ * b)).card ≤ CycleStart.cutoff n 0.545 := by
  have hlen : len (metric z ord) (a⁻¹ * b) ≤ M₀ * s := by
    have hinv := (len_inv z ord a).trans_le ha
    refine (len_mul (metric z ord) hinv hb).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [M₀]) hs.le
  refine Nat.le_floor (le_of_not_ge ?_)
  intro h
  exact test ⟨a⁻¹ * b, (mem_ball (metric z ord)).mpr hlen,
    fun he => hne (inv_mul_eq_one.mp he), h⟩

theorem separated (test : ¬ Training.Fixed z ord s) (hn : Room n) (hs : 0 < s)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, len (metric z ord) g ≤ 10^40 * s)
    {d : ℕ} (hp : ∀ i : ℕ, 0 < i → i ≤ d → len (metric z ord) (u^i) ≤ s) :
    CycleLift.ConjSeparated (view Y) u.val d (CycleStart.cutoff n 0.545) := by
  intro i hi hid v hv w hw hne
  rw [← Subgroup.coe_pow, view_conj] at hv hw
  have sub (a : A n) (ha : a ∈ conjugates Y (u ^ i)) :
      len (metric z ord) a ≤ 10^41 * s := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    have hl := len_mul (metric z ord) (len_mul (metric z ord) (hY g hg) (hp i hi hid))
      ((len_inv z ord g).trans_le (hY g hg))
    exact hl.trans (by linarith only [hs])
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  refine (card_le_card ?_).trans
    (agreements test hn hs (sub b hb) (sub a ha) (fun h => hne (congrArg Subtype.val h.symm)))
  intro x hx
  exact mem_fixed.mpr (b.val.symm_apply_eq.mpr (mem_filter.mp hx).2)

/-- Apply the incidence bound after restricting the conjugators to
the fibre of the d-th power. -/
theorem lifts (test : ¬ Training.Fixed z ord s) (hn : Room n) (hs : 0 < s)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, len (metric z ord) g ≤ 10^40 * s)
    {d b : ℕ} (hp : ∀ i : ℕ, 0 < i → i ≤ d → len (metric z ord) (u^i) ≤ s)
    (hd : 0 < d) (hdn : d ≤ 10000*n)
    (hm : ∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u.val^b) p).card) :
    Lifts (u^b) (u^d) Y (WalkLift.multiplicity n) := by
  intro v
  let Z := (fibre (u^d) Y v).image fun g => g⁻¹
  have hz (g : A n) (hg : g ∈ Z) : len (metric z ord) g ≤ 10^40 * s := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    rw [len_inv]
    exact hY _ (mem_filter.mp ha).1
  have hpos : 1 ≤ n := by have := hn.size; omega
  have hgap := CycleRootThreshold.gap hpos (show (0.545 : ℝ) ≤ 808/1000 by norm_num)
  have h := CycleLift.conjugates_le (A := view Z) (u := u.val) (b := b)
    (M := threshold n) (D := CycleStart.cutoff n 0.545) (by rw [Fintype.card_fin]; exact hpos)
    (by rw [Fintype.card_fin]; exact hgap)
    hd (hdn.trans (WalkLift.cap hn)) hm (separated test hn hs hz hp)
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, view_conj, view_conj,
    card_view, card_view, Fintype.card_fin] at h
  have e (a : A n) : conjugates Z a = (fibre (u^d) Y v).image (conjugate a) := by
    simp [CycleList.conjugates, Z, image_image, Function.comp_def]
    rfl
  rw [e,e] at h
  have hle : ((fibre (u^d) Y v).image (conjugate (u^d))).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hxv : conjugate (u^d) x = v := (mem_filter.mp hx).2
    have hyv : conjugate (u^d) y = v := (mem_filter.mp hy).2
    exact hxv.trans hyv.symm
  exact h.trans ((Nat.mul_le_mul_left _ hle).trans_eq (mul_one _))

end Six.WalkTrainLift
end
end

section
/- Six/WalkTrainDecode.lean -/
/-! ## Reading the training records
Paper.tex lines 2199–2231, 2246–2250 and 3107. We restrict the decoding
candidates by the combined length so that the failed training test bounds
their agreements. The retained triples may use either of the two radii. -/

noncomputable section
namespace Six.WalkTrainDecode

open Finset Real Babai.Alt Diameter250
open Six.RouteCoset Six.CycleList Six.WalkState Six.WalkStabiliser
open Six.WalkDecode Six.WalkFreeze

variable {n k : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)}
  {s t v τ : ℝ} {w a P Q U u : A n} {S T : Finset (A n)}

def candidates (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (v : ℝ) (w : A n) :=
  univ.filter fun g : A n => len (metric z ord) g ≤ 10^41 * v ∧ g*w = w*g

theorem separated (test : ¬ Training.Fixed z ord v) (hn : Room n) (hv : 0 < v)
    (w : A n) : CycleRead.Separated (view (candidates z ord v w)) := by
  intro f hf g hg hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
  have ht := WalkTrainLift.agreements test hn hv (a := a) (b := b)
    (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
    (fun h => hne (congrArg Subtype.val h))
  rw [Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left 5 (le_trans ?_ ht)) (CycleStart.small hn (by norm_num))
  refine card_le_card ?_
  intro x hx
  exact mem_fixed.mpr (mem_filter.mp hx).2

theorem belongs (hv : 0 < v) (ha : a ∈ S)
    (hS : ∀ g ∈ S, len (metric z ord) g ≤ 10^40 * v)
    {p : Data n} (hp : p ∈ triples w a S T) :
    (convert a U p).1 ∈ view (candidates z ord v w) ∧
    (convert a U p).2.1 ∈ view (candidates z ord v w) := by
  have hbound (g : A n) (hg : g ∈ slice w S a) :
      len (metric z ord) (g * a⁻¹) ≤ 10^41 * v := by
    refine (len_mul (metric z ord) (hS g (mem_slice.mp hg).1)
      ((WalkTrainLift.len_inv z ord a).trans_le (hS a ha))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hv.le
  obtain ⟨h1,h2⟩ := commuters hp
  obtain ⟨hg,hp'⟩ := mem_product.mp hp
  have hh := (mem_product.mp hp').1
  exact ⟨mem_image_of_mem Subtype.val (show (p.1 * a⁻¹)⁻¹ ∈ candidates z ord v w from
    mem_filter.mpr ⟨mem_univ _, (WalkTrainLift.len_inv z ord _).trans_le (hbound _ hg), h1⟩),
    mem_image_of_mem Subtype.val (show p.2.1 * a⁻¹ ∈ candidates z ord v w from
    mem_filter.mpr ⟨mem_univ _, hbound _ hh,h2⟩)⟩

/-- The two commuting differences can be recovered from the record whenever
the pointwise tests succeed on more than three fifths of the letters. -/
theorem reads (test : ¬ Training.Fixed z ord v) (hn : Room n) (hv : 0 < v)
    (ha : a ∈ S) (hS : ∀ g ∈ S, len (metric z ord) g ≤ 10^40 * v)
    {B : Finset (Data n)} (hB : B ⊆ triples w a S T)
    (tests : Tests n) (hh : ∀ p ∈ B, 3*n < 5 * hits tests a P Q U p) :
    Reads a P Q U B := by
  classical
  have choose (y : A n) : ∃ p : Data n, (∃ q ∈ B, masked a P Q U q = y) →
      p ∈ B ∧ masked a P Q U p = y := by
    by_cases h : ∃ q ∈ B, masked a P Q U q = y
    · obtain ⟨p,hp,he⟩ := h
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    · exact ⟨1,fun e => False.elim (h e)⟩
  choose f hf using choose
  refine ⟨fun y => (f y).2.1 * a⁻¹, fun y _ => ((f y).1 * a⁻¹)⁻¹, ?_⟩
  intro p hp
  let q := f (masked a P Q U p)
  have hq : q ∈ B ∧ masked a P Q U q = masked a P Q U p := hf _ ⟨p,hp,rfl⟩
  have he : convert a U q = convert a U p := by
    obtain ⟨h1,h2⟩ := belongs (U := U) hv ha hS (hB hq.1)
    obtain ⟨h3,h4⟩ := belongs (U := U) hv ha hS (hB hp)
    apply CycleRead.recover (separated test hn hv w) (first := tests.first)
      (second := tests.second) (m := masks a P Q) h1 h2 h3 h4
    · rw [Fintype.card_fin]; exact hh _ hq.1
    · rw [Fintype.card_fin]; exact hh _ hp
    · rw [WalkDecode.word, WalkDecode.word, hq.2]
  exact ⟨Subtype.ext (congrArg (fun t => t.2.1) he), Subtype.ext (congrArg Prod.fst he)⟩

/-- A common choice of masks and power works for at least one triple
in 20000. The ordinary length hypothesis uses the same slack as the
squared displacement estimate. -/
theorem retained (e : Experiment z ord w a u S T s t) (hn : Room n)
    (test : ¬ Training.Fixed z ord v) (hv : 0 < v)
    (ha : a ∈ S) (hmax : maxSlice w S = (slice w S a).card)
    (hS : ∀ g ∈ S, len (metric z ord) g ≤ 10^40 * v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    (hrange : τ = 0.01 ∨ (s ≤ 0.03*t ∧ τ = 0.0004))
    (hlen : ∀ i ∈ e.I, ∀ p ∈ triples w a S T,
      ord.L (record (e.P i) (e.Q i) (e.U i) p) ≤ ord.R * radiusSq s t τ)
    {M : ℕ} (hM : 0 < M) (hlift : ∀ i ∈ e.I, Lifts w (e.U i) T M)
    {R : Finset (A n)} (hR : ∀ g, len (metric z ord) g ≤
      √(radiusSq s t τ) → g ∈ R) :
    WalkReading.Retained w S T R (log M - log (1/20000)) := by
  obtain ⟨hpos,hgap⟩ := radius_slack hs ht (τ := τ) (hrange.imp_left fun h => ⟨hst,h⟩)
  have hg : radiusSq s t (1/20000) * (10001/10000) +
      radiusSq s t τ * (1/100000 + 1/20000) ≤ radiusSq s t τ := by
    linarith only [hgap,hpos]
  obtain ⟨i,hi,hgood⟩ := freeze e.I e.μ (triples w a S T) (good e)
    (fun i p => TraceFinal.D z (record (e.P i) (e.Q i) (e.U i) p)^2)
    e.nn e.mass (fun _ _ => filter_subset _ _) (fun _ _ _ _ => sq_nonneg _)
    (good_total e hn) e.energy hpos hg
  refine ⟨a,e.P i,e.Q i,e.U i,M,1/20000,_,ha,hmax,hM,by norm_num,le_rfl,hlift i hi,
    ?_,?_,hgood,?_⟩
  · exact reads test hn hv ha hS
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) (e.tests i)
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
  · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨hp,hD⟩ := mem_filter.mp hp
    have hL := hlen i hi p (mem_filter.mp hp).1
    apply hR
    apply max_le
    · exact Real.le_sqrt_of_sq_le hD
    · apply Real.sqrt_le_sqrt
      change ord.L _ / ord.R ≤ _
      rw [div_le_iff₀ ord.pos,mul_comm]
      exact hL

end Six.WalkTrainDecode
end
end

section
/- Six/WalkTrainCost.lean -/
/-!
Training cost at the shorter range of powers. See paper.tex, lines 2199–2231,
2246–2250 and 3126–3149. We use the actual multiplier a in the two-power
difference, which allows a to be smaller than the degree n. The same radius
estimate applies to both choices of the tolerance in the coset reading.
-/

noncomputable section
namespace Six.WalkTrainCost
open Finset Real Babai.Alt Diameter250 WalkAverage WalkState RouteCoset WalkDecode WalkMasks

variable {n k a : ℕ} {u w r : A n} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {s t v : ℝ} {p : Draw (A n)}

/-- A nonzero difference uses only the first 10000 a powers. -/
theorem difference (u : A n) (ha : 0 < a) (ha' : a ≤ n)
    {ij : J × J} (h : ij ∈ pairs.I) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 10000*a ∧ a ∣ l ∧ (diff u a ij = u^l ∨ diff u a ij = (u^l)⁻¹) := by
  rcases ha'.eq_or_lt with he | _
  · subst a
    exact WalkMasks.difference (n := n) u ha le_rfl h
  have hj : ij.1.val ≠ ij.2.val := fun he => (mem_offDiag.mp h).2.2 (Fin.ext he)
  have hpow (i j : J) (hij : i.val < j.val) :
      1 ≤ (j.val - i.val)*a ∧ (j.val - i.val)*a ≤ 10000*a ∧
      (power u a i)⁻¹ * power u a j = u^((j.val-i.val)*a) := by
    refine ⟨Nat.mul_pos (Nat.sub_pos_of_lt hij) ha,
      Nat.mul_le_mul_right _ (by omega), ?_⟩
    rw [power,power,inv_mul_eq_iff_eq_mul,← pow_add,← add_mul,Nat.add_sub_of_le hij.le]
  rcases lt_or_gt_of_ne hj with hij|hij
  · obtain ⟨h1,h2,h3⟩ := hpow ij.1 ij.2 hij
    exact ⟨_,h1,h2,dvd_mul_left _ _,Or.inl h3⟩
  · obtain ⟨h1,h2,h3⟩ := hpow ij.2 ij.1 hij
    exact ⟨_,h1,h2,dvd_mul_left _ _,Or.inr (by rw [← h3,diff,mul_inv_rev,inv_inv])⟩

theorem power_tiny
    (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80)
    (hv : 0 < v) (_ha' : a ≤ n) (i : J) :
    WalkStabiliser.len (metric z ord) (power u a i) ≤ v/10^80 := by
  unfold power
  by_cases h : i.val * a = 0
  · rw [h,pow_zero]
    exact (WalkStabiliser.mem_ball _).mp (WalkStabiliser.ball_one _ (by positivity))
  exact hu _ (Nat.pos_of_ne_zero h) (Nat.mul_le_mul_right _ (by omega))

theorem cost_right
    (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80)
    (hp : Tiny z ord p v) (hv : 0 < v)
    (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    {x Q : A n} (hx : x ∈ WalkBuild.ball z ord t) (hQ : Q ∈ p.I) (i : J) :
    TraceFinal.D z (power u a i * x * Q⁻¹) ≤ t + t/1000000 := by
  have h1 := cost (power_tiny hu hv ha' i)
  have h2 := cost (hp Q hQ)
  have h3 := cost ((WalkStabiliser.mem_ball (metric z ord)).mp hx)
  refine (TraceFinal.D_mul z (power u a i * x) Q⁻¹).trans ?_
  rw [TraceFinal.D_inv]
  linarith only [hv,h1,h2,h3,hs,hst,TraceFinal.D_mul z (power u a i) x]

set_option maxHeartbeats 250000 in
theorem energy (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    (hr : r ∈ WalkBuild.ball z ord s) (w : A n) :
    let T := triples w r (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)
    (draws p).avg (fun i => ∑ d ∈ T, TraceFinal.D z (output u a i d)^2) ≤
      radiusSq s t (1/20000) * (10001/10000) * (T.card : ℝ) := by
  let S := slice w (WalkBuild.ball z ord s) r
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs' : S.Nonempty := ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  have ht : (WalkBuild.ball z ord t).Nonempty :=
    ⟨1,WalkStabiliser.ball_one _ (hs0.le.trans hst)⟩
  apply combine p S _ hs' ht (fun i d => TraceFinal.D z (output u a i d)^2)
    (fun _ _ => sq_nonneg _)
  intro Q hQ x hx d
  let F := fun y : A n × A n => y.1 * y.2
  let H := fun i : J => power u a i * x * Q⁻¹
  have hF (y : A n × A n) (hy : y ∈ d.I) : TraceFinal.D z (F y) ≤ s + t/1000000 := by
    change y ∈ p.I ×ˢ S at hy
    have hy' : y.2 ∈ WalkBuild.ball z ord s := (mem_slice.mp (mem_product.mp hy).2).1
    exact cost_left hp hv hs hst hy' (mem_product.mp hy).1
  have hH (i : J) (_ : i ∈ all.I) : TraceFinal.D z (H i) ≤ t + t/1000000 :=
    cost_right hu hp hv ha' hs hst hx hQ i
  have ho (y y' : A n × A n) (i j : J) :
      output u a (Q,y.1,y'.1,i,j) (y.2,y'.2,x) = (F y)⁻¹ * F y' * ((H i)⁻¹ * H j) := by
    simp only [output,record,F,H,diff,conjugate,mul_inv_rev,inv_inv,mul_assoc]
  simp only [ho]
  exact d.energy all (TraceFinal.copies (A n) k) F H (WithLp.toLp 2 z) hs0.le hst hF hH
set_option maxHeartbeats 240000 in
theorem bound (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha : 0 < a) (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t) {τ : ℝ} (hτ : 0.0004 ≤ τ)
    {i : Index (A n)} (hi : i ∈ (draws p).I) {d : Data n}
    (hd : d ∈ triples w r (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)) :
    ord.L (output u a i d) ≤ ord.R * radiusSq s t τ := by
  change i ∈ p.I ×ˢ (p.I ×ˢ (p.I ×ˢ pairs.I)) at hi
  obtain ⟨hg,h⟩ := mem_product.mp hd
  obtain ⟨hh,hx⟩ := mem_product.mp h
  have h1 := WalkOrdCost.length ((WalkStabiliser.mem_ball (metric z ord)).mp (mem_slice.mp hg).1)
  have h2 := WalkOrdCost.length ((WalkStabiliser.mem_ball (metric z ord)).mp (mem_slice.mp hh).1)
  have h3 := WalkOrdCost.length ((WalkStabiliser.mem_ball (metric z ord)).mp hx)
  obtain ⟨hq,h⟩ := mem_product.mp hi
  obtain ⟨hy,h⟩ := mem_product.mp h
  obtain ⟨hz,hij⟩ := mem_product.mp h
  have h4 := WalkOrdCost.length (hp _ hq)
  have h5 := WalkOrdCost.length (hp _ hy)
  have h6 := WalkOrdCost.length (hp _ hz)
  have h7 : ord.L (diff u a i.2.2.2) ≤ ord.R * (v / 10^80)^2 := by
    obtain ⟨l,h1,h2,_,he|he⟩ := difference (n := n) u ha ha' hij
    · rw [he]; exact WalkOrdCost.length (hu l h1 h2)
    · rw [he,ord.inv]; exact WalkOrdCost.length (hu l h1 h2)
  have hs' : 0 ≤ s := le_trans (by positivity) hs
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hs.trans hst) 2)
    ord.pos.le
  have hst' := mul_nonneg ord.pos.le (mul_nonneg hs' (hs'.trans hst))
  refine (WalkOrdCost.word ord i.1 i.2.1 i.2.2.1 (diff u a i.2.2.2) d.1 d.2.1 d.2.2).trans ?_
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ (sq_nonneg t)) ord.pos.le
  unfold radiusSq
  linarith only [h1,h2,h3,h4,h5,h6,h7,he,ht,hst',mul_nonneg ord.pos.le (sq_nonneg v)]


end Six.WalkTrainCost
end
end

section
/- Six/WalkTrainRead.lean -/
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
    (seed : TrainingSeed S V u z) (cap : PowerCap u) (prep : Filtered u D a b m)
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
end
end

section
/- Six/WalkTrainStab.lean -/
/-! The stabiliser bounds in the promotion (paper.tex, lines 676–681,
1480–1482, 2246–2250 and 3229–3234). We charge the loss from taking short
differences at index zero to the first step. This gives an exact initial
inequality for the two sums in the list bound. -/

open Finset Real Six.WalkStabiliser Six.TraceShort Six.RouteCoset

namespace Six.WalkTrainStab
noncomputable section

def K (i : ℕ) : ℝ := 4.86 * 1.434 ^ i - 2.445

theorem K_ge (i : ℕ) : 1 ≤ K i := by
  unfold K
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.434) (n := i)]

theorem K_gap (i : ℕ) : 1.415 * K i + 0.001 ≤ K (i+1) - 1 := by
  unfold K
  rw [pow_succ]
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.434) (n := i)]

theorem K_mono : Monotone K := by
  apply monotone_nat_of_le_succ
  intro i
  linarith only [K_gap i, K_ge i]

variable {G V X : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq X] [MulAction G X]
  (m : WalkStabiliser.Metric G V)

/-- Use one fibre for each choice of a positive multiplier and the
resulting element of the stabiliser. The multiplier can depend on the word. -/
theorem step (x : X) (u w : G) {r : ℝ} (hr : 0 < r) {T : Finset X}
    (hT : T ⊆ orbit m x r) (d : ℕ) (hfix : ∀ y ∈ T, u ^ d • y = y)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.001 * r)
    (i M : ℕ) (hlift : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 →
      Lifts w (u ^ (j*d)) (ball m (K i * r)) M) :
    (fixers m x ((K i - 1) * r)).card * T.card ≤
      (fixers m x ((K (i+1) - 1) * r)).card * maxSlice w (ball m (K i * r)) *
        (10000 * M) := by
  let S := ball m (K i * r)
  let H := fixers m x ((K (i+1) - 1) * r)
  let I := Icc (1 : ℕ) 10000 ×ˢ H
  let F := fun p : ℕ × G => fibre (u ^ (p.1*d)) S p.2
  have hsub : (S.filter fun g => g • x ∈ T) ⊆ I.biUnion F := by
    intro g hg
    obtain ⟨hb, hy⟩ := mem_filter.mp hg
    obtain ⟨j, hj, hj', hc⟩ := short_conjugate m.ρ m.z m.L m.sub m.inv m.pos g u d hsmall
    have hv : conjugate (u ^ (j*d)) g ∈ H := by
      refine mem_filter.mpr ⟨(mem_ball m).mpr ?_, ?_⟩
      · have hg' : ell m.ρ m.z m.L m.R g ≤ K i * r := (mem_ball m).mp hb
        refine hc.trans ?_
        linarith only [hg', mul_le_mul_of_nonneg_right (K_gap i) hr.le]
      · rw [conjugate, mul_smul, mul_smul, fixed_by_multiple u d j (hfix _ hy), inv_smul_smul]
    exact mem_biUnion.mpr ⟨(j, conjugate (u ^ (j*d)) g),
      mem_product.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hv⟩, mem_filter.mpr ⟨hb,rfl⟩⟩
  have hbound (p : ℕ × G) (hp : p ∈ I) : (F p).card ≤ maxSlice w S * M := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hp).1
    exact (hlift p.1 h₁ h₂).bound p.2
  rw [sub_mul, one_mul]
  refine (disjoint m x hT).trans <| (card_le_card hsub).trans <| card_biUnion_le.trans ?_
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, smul_eq_mul, show I.card = 10000 * H.card by rw [card_product, Nat.card_Icc]]
  exact le_of_eq (by change 10000 * H.card * (maxSlice w S * M) = H.card * maxSlice w S * (10000 * M)
                     ac_rfl)

/-- The logarithmic orbit and stabiliser data used in the promotion. -/
theorem stabiliser (x : X) (u w : G) {r : ℝ} (hr : 0 < r) {T : Finset X}
    (hT : T ⊆ orbit m x r) (hne : T.Nonempty) (d : ℕ) (hfix : ∀ y ∈ T, u ^ d • y = y)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.001 * r)
    {M N : ℕ} (hM : 0 < M) (hlift : ∀ i < N, ∀ j : ℕ, 1 ≤ j → j ≤ 10000 →
      Lifts w (u ^ (j*d)) (ball m (K i * r)) M) :
    ∃ H : ℕ → ℝ, ∃ O : ℝ, log ((ball m r).card : ℝ) ≤ H 0 + O ∧
      (∀ i, i ≤ N → H i + O ≤ log ((ball m (K i * r)).card : ℝ)) ∧
      (∀ i, i < N → H i + log (T.card : ℝ) ≤ H (i+1) +
        log (maxSlice w (ball m (K i * r)) : ℝ) + (log 1000 + log (10000 * (M:ℝ)))) := by
  let O := log ((orbit m x r).card : ℝ)
  let F (i : ℕ) := log ((fixers m x ((K i - 1) * r)).card : ℝ)
  let H (i : ℕ) := if i = 0 then log ((ball m r).card : ℝ) - O else F i
  have hfixpos (i : ℕ) : 0 < ((fixers m x ((K i - 1) * r)).card : ℝ) := by
    exact_mod_cast fixers_pos m x (mul_nonneg (sub_nonneg.mpr (K_ge i)) hr.le)
  have horb : 0 < ((orbit m x r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (hne.mono hT)
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hvol : 0 < ((ball m r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (ball m r).Nonempty from ⟨1, ball_one m hr.le⟩)
  have hH (i : ℕ) : H i ≤ F i + log 1000 := by
    by_cases hi : i = 0
    · subst i
      have hinit := log_le_log hvol (Nat.cast_le (α := ℝ) |>.mpr (initial m x hr))
      rw [show WalkIntegral.A 0 = K 0 by norm_num [WalkIntegral.A, K],
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul
        (mul_pos (by norm_num) (hfixpos 0)).ne' horb.ne', log_mul (by norm_num) (hfixpos 0).ne'] at hinit
      simp only [H, O, F, ite_true]
      linarith only [hinit]
    · simp only [H, ite_eq_right hi]
      exact le_add_of_nonneg_right (log_nonneg (by norm_num))
  refine ⟨H,O, by simp [H], ?_, ?_⟩
  · intro i _
    by_cases hi : i = 0
    · subst i
      simp only [H, ite_true, sub_add_cancel]
      exact log_le_log hvol (Nat.cast_le.mpr (card_le_card (ball_mono m
        (le_mul_of_one_le_left hr.le (K_ge 0)))))
    · have hc : (fixers m x ((K i - 1) * r)).card * (orbit m x r).card ≤
          (ball m (K i * r)).card := by
        rw [sub_mul, one_mul]
        exact (disjoint m x (Subset.refl _)).trans (card_le_card (filter_subset _ _))
      simp only [H, ite_eq_right hi, F, O]
      rw [← log_mul (hfixpos i).ne' horb.ne']
      exact log_le_log (mul_pos (hfixpos i) horb) (by exact_mod_cast hc)
  · intro i hi
    have hpos := mul_nonneg (zero_le_one.trans (K_ge i)) hr.le
    have hq : 0 < (maxSlice w (ball m (K i * r)) : ℝ) := by
      exact_mod_cast maxSlice_pos w (show (ball m (K i * r)).Nonempty from ⟨1, ball_one m hpos⟩)
    have hm : 0 < 10000 * (M : ℝ) := by positivity
    have hc := (Nat.cast_le (α := ℝ)).mpr (step m x u w hr hT d hfix hsmall i M (hlift i hi))
    push_cast at hc
    have hl := log_le_log (mul_pos (hfixpos i) hcard) hc
    rw [log_mul (hfixpos i).ne' hcard.ne',
      log_mul (mul_pos (hfixpos (i+1)) hq).ne' hm.ne',
      log_mul (hfixpos (i+1)).ne' hq.ne'] at hl
    have h0 := hH i
    rw [show H (i+1) = F (i+1) by simp [H]]
    unfold F at h0 ⊢
    linarith only [hl, h0]

end
end Six.WalkTrainStab
end

section
/- Six/WalkTrainRadius.lean -/
/-! Training radii for the coset reading estimates, paper.tex lines
2246–2250 and 3107. The ratio bound 0.0272 retains the slack needed
in the squared radius inequality. -/

noncomputable section
namespace Six.WalkTrainRadius

open Six.RouteCoset

def K (i : ℕ) : ℝ := 4.86 * 1.434 ^ i - 2.445

theorem K_mono : Monotone K := by
  intro i j hij
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.434) hij)
    (by norm_num : (0 : ℝ) ≤ 4.86)) _

theorem K_low (i : ℕ) : 1 ≤ K i :=
  (show 1 ≤ K 0 by norm_num [K]).trans (K_mono (Nat.zero_le i))

theorem K_high {i : ℕ} (h : i ≤ 224) : K i ≤ 10 ^ 40 := by
  refine (K_mono h).trans ?_
  norm_num [K]

theorem K_growth (i d : ℕ) : 1.434 ^ d * K i ≤ K (i + d) := by
  unfold K
  rw [pow_add]
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.434) (n := d)]

variable {r : ℝ}

theorem pos (i : ℕ) (hr : 0 < r) : 0 < K i * r :=
  mul_pos (zero_lt_one.trans_le (K_low i)) hr

theorem ratio_tight (i : ℕ) (hr : 0 < r) :
    K i * r ≤ 0.0272 * (K (i + 10) * r) := by
  have hc : (1 : ℝ) ≤ 0.0272 * 1.434 ^ 10 := by norm_num
  have hi : 0 ≤ K i := zero_le_one.trans (K_low i)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  calc
    K i ≤ 0.0272 * 1.434 ^ 10 * K i := le_mul_of_one_le_left hi hc
    _ ≤ 0.0272 * K (i + 10) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (K_growth i 10) (by norm_num)

theorem ratio (i : ℕ) (hr : 0 < r) :
    K i * r ≤ 0.03 * (K (i + 10) * r) :=
  (ratio_tight i hr).trans (mul_le_mul_of_nonneg_right (by norm_num) (pos _ hr).le)

private theorem radius_tight {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s ≤ 0.0272 * t) : radiusSq s t 0.0004 ≤ (1.434 * t) ^ 2 := by
  unfold radiusSq
  linarith only [pow_le_pow_left₀ hs h 2, mul_le_mul_of_nonneg_right h ht, sq_nonneg t]

theorem shift (i : ℕ) (hr : 0 < r) :
    radiusSq (K i * r) (K (i + 10) * r) 0.0004 ≤ (K (i + 10 + 1) * r) ^ 2 := by
  refine (radius_tight (pos i hr).le (pos _ hr).le (ratio_tight i hr)).trans ?_
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pos _ hr).le) _ 2
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  simpa only [pow_one] using K_growth (i + 10) 1

theorem direct (i : ℕ) (hr : 0 < r) :
    radiusSq (K i * r) (K i * r) 0.01 ≤ (K (i + 5) * r) ^ 2 := by
  refine short_radius.trans ?_
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pos i hr).le) _ 2
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  refine le_trans ?_ (K_growth i 5)
  exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans (K_low i))

end Six.WalkTrainRadius
end
end

section
/- Six/TrainingTelescope.lean -/
/-!
The more economical radii in lines 1477–1498 give a five-step estimate.
Adapted from MomentTelescope. The charge at index zero is still E m − U.
-/

noncomputable section
open Finset
namespace Six.TrainingTelescope

/-- The three counting estimates required through the last relevant index.
Here D is the log number of peak images and U is the starting log volume. -/
structure Growth (N d T : ℕ) (U D : ℝ) where
  E : ℕ → ℝ
  H : ℕ → ℝ
  C : ℕ → ℝ
  A : ℝ
  B : ℝ
  O : ℝ
  small : d ≤ N
  init : U ≤ H 0 + O
  finish : ∀ i, i ≤ N → H i + O ≤ E i
  stab : ∀ i, i < N → H i + D ≤ H (i+1) + C i + A
  shift : ∀ i, i+d < N+T*d → 2*C i ≤ C (i+d) + E (i+d+1) - E (i+d) + B
  direct : ∀ i, T*d ≤ i → i < N+T*d → C i ≤ E (i+5) - E i + B
  mono : Monotone E

variable {N d T : ℕ} {U D : ℝ}

namespace Growth

variable (g : Growth N d T U D)

private def tail (m a : ℕ) := ∑ i ∈ range m, (g.C (a+i) - g.B)

private def charge (a : ℕ) :=
  g.E (a+d) - U + g.tail N a + g.tail d a

private theorem initial (m : ℕ) (hm : m ≤ N) :
    m * (D - (g.A+g.B)) ≤ g.E m - U + g.tail m 0 := by
  have step : ∀ i ∈ range m, D - (g.A+g.B) ≤
      (g.H (i+1) - g.H i) + (g.C (0+i) - g.B) := by
    intro i hi
    rw [zero_add]
    linarith only [g.stab i ((mem_range.mp hi).trans_le hm)]
  have h := sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_range_sub g.H] at h
  unfold tail
  linarith only [h, g.init, g.finish m hm]

private theorem shift_sum (m a : ℕ) (hm : m ≤ N) (ha : a+d ≤ T*d) :
    2 * g.tail m a ≤ g.tail m (a+d) + (g.E (a+d+m) - g.E (a+d)) := by
  let F := fun i => g.E (a+d+i)
  have step : ∀ i ∈ range m, 2 * (g.C (a+i) - g.B) ≤
      (g.C (a+d+i) - g.B) + (F (i+1) - F i) := by
    intro i hi
    have hi' := mem_range.mp hi
    unfold F
    rw [← Nat.add_assoc, show a+d+i = a+i+d by omega]
    linarith only [g.shift (a+i) (by omega)]
  have h := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, sum_range_sub F] at h
  exact h

private theorem advance (a : ℕ) (ha : a+d ≤ T*d) :
    2 * g.charge a ≤ g.E (N+(a+d)) - U + g.charge (a+d) := by
  unfold charge
  rw [Nat.add_comm N (a+d)]
  linarith only [g.shift_sum N a le_rfl ha, g.shift_sum d a g.small ha]

private theorem iterate (t : ℕ) (ht : t ≤ T) :
    ((N:ℝ)+d) * (D - (g.A+g.B)) ≤
      (∑ j ∈ range (t+1), (1/2:ℝ)^j * (g.E (N+j*d) - U)) +
        (1/2:ℝ)^t * g.charge (t*d) := by
  induction t with
  | zero =>
      simp only [zero_add, sum_range_one, pow_zero, zero_mul, Nat.add_zero, one_mul, charge]
      linarith only [g.initial N le_rfl, g.initial d g.small]
  | succ t ih =>
      have ha : t*d+d ≤ T*d := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ ht
      have h := mul_le_mul_of_nonneg_left (g.advance (t*d) ha)
        (by positivity : 0 ≤ (1/2:ℝ)^t)
      rw [sum_range_succ, pow_succ, Nat.succ_mul]
      linarith only [ih (by omega), h]

private theorem last_tail (m : ℕ) (hm : m ≤ N) :
    g.tail m (T*d) ≤ 5 * (g.E (N+T*d+5) - U) := by
  let a := T*d
  let F := fun i => g.E (a+i) + g.E (a+i+1) + g.E (a+i+2) + g.E (a+i+3) + g.E (a+i+4)
  have step : ∀ i ∈ range m, g.C (a+i) - g.B ≤ F (i+1) - F i := by
    intro i hi
    have hi' := mem_range.mp hi
    change g.C (a+i) - g.B ≤
      (g.E (a+i+1) + g.E (a+i+2) + g.E (a+i+3) + g.E (a+i+4) + g.E (a+i+5)) -
      (g.E (a+i) + g.E (a+i+1) + g.E (a+i+2) + g.E (a+i+3) + g.E (a+i+4))
    linarith only [g.direct (a+i) (by omega) (by omega)]
  have h := sum_le_sum step
  rw [sum_range_sub F] at h
  have lo (i : ℕ) : U ≤ g.E i :=
    g.init.trans ((g.finish 0 (Nat.zero_le _)).trans (g.mono (Nat.zero_le _)))
  have hi (i : ℕ) (h : i ≤ N+T*d+5) : g.E i ≤ g.E (N+T*d+5) := g.mono h
  change g.tail m a ≤ _
  change g.tail m a ≤
    (g.E (a+m) + g.E (a+m+1) + g.E (a+m+2) + g.E (a+m+3) + g.E (a+m+4)) -
    (g.E a + g.E (a+1) + g.E (a+2) + g.E (a+3) + g.E (a+4)) at h
  linarith only [h, lo a, lo (a+1), lo (a+2), lo (a+3), lo (a+4),
    hi (a+m) (by omega), hi (a+m+1) (by omega), hi (a+m+2) (by omega),
    hi (a+m+3) (by omega), hi (a+m+4) (by omega)]

/-- The two remaining centraliser sums cost five final volume increments
each. The uncancelled endpoint costs one more. -/
theorem telescope :
    ((N:ℝ)+d) * (D - (g.A+g.B)) ≤
      (∑ j ∈ range (T+1), (1/2:ℝ)^j * (g.E (N+j*d) - U)) +
        11 * (1/2:ℝ)^T * (g.E (N+T*d+5) - U) := by
  have last : g.charge (T*d) ≤ 11 * (g.E (N+T*d+5) - U) := by
    have hd := g.small
    unfold charge
    linarith only [g.last_tail N le_rfl, g.last_tail d hd,
      g.mono (show T*d+d ≤ N+T*d+5 by omega)]
  refine (g.iterate T le_rfl).trans (add_le_add le_rfl ?_)
  rw [mul_right_comm (11:ℝ), mul_comm (_ * _) ((1/2:ℝ)^T)]
  exact mul_le_mul_of_nonneg_left last (by positivity)

end Growth
end Six.TrainingTelescope
end
end

section
/- Six/WalkTrainGrowth.lean -/
/-! The finite list-growth inequalities for the final training table.
Use maximum cosets throughout, with two independent masks, the peak
power and its multiples. See paper.tex 1460–1498 and 3102–3110. -/
noncomputable section
namespace Six.WalkTrainGrowth

open Real Finset Babai.Alt Diameter250 GroupDiameter OnAlt WalkState WalkAverage
open WalkTrainSource WalkTrainRadius RouteCoset CostSaving

variable {n k a b m D d t : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {q : CostSaving.State} {v : CostTrain.Column}
  {row : CostTrainRow.Row}

theorem loss (hn : Room n) (hU : 10^9 * Real.log n ^ 2 ≤ q.U) :
    (log 1000 + log (10000 * (WalkLift.multiplicity n:ℝ))) + WalkBuild.loss n ≤
      0.000002*q.U := by
  have hM := WalkBuild.mult_pos hn
  rw [log_mul (by norm_num) (by positivity),WalkBuild.loss,
    log_div (by norm_num) (by norm_num),log_one]
  have h1 := log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num)
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 20000 by norm_num)
  have h4 : 100 ≤ log n := by linarith only [hn.long]
  linarith only [WalkLift.log_bound hn,hU,h1,h2,h3,h4,
    le_self_pow₀ (by linarith only [h4] : 1 ≤ log n) (show (2:ℕ) ≠ 0 by decide)]

theorem scale_le (q : CostSaving.State) {i : ℕ} (hi : i ≤ 224) :
    K i * q.r ≤ 10^40 * q.r := mul_le_mul_of_nonneg_right (K_high hi) q.hr.le


/-- On a short final column we separately control centralizers
of the powers selected by the period filter. -/
def Guard (z : OnAlt.Vector n k) (ord : WalkState.Ordinary (A n)) (u : A n)
    (q : State) (v : CostTrain.Column) : Prop :=
  CostTrain.Rapid v →
    ∀ {D a b m : ℕ}, Filtered u D a b m →
    ∀ s : ℝ, q.r ≤ s → s ≤ 10^40*q.r →
      C (u^b) (WalkBuild.ball z ord s) ≤ 0.00001*q.U

/-- Separating the condition on powers from the centralizer condition
allows an earlier start if a short element of large order is given. -/
def ReadyFor (z : OnAlt.Vector n k) (ord : WalkState.Ordinary (A n)) (u : A n)
    (q : State) (v : CostTrain.Column) : Prop :=
  Guard z ord u q v ∧
    WalkTrainRead.Short z ord u q.r ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊

theorem train (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V u z) (cap : PowerCap u)
    (good : Training.Good z (ordinary hn gen) q) (hU : 10^9 * Real.log n ^ 2 ≤ q.U)
    (free : ¬ Training.Fixed z (ordinary hn gen) q.r)
    (paid : CostTrain.Valid v row) (access : Guard z (ordinary hn gen) u q v)
    (big : 10^90 ≤ q.r) (hu : WalkTrainRead.Short z (ordinary hn gen) u q.r D)
    (prep : Filtered u D a b m) (hd : 0 < d) (hd' : d ≤ D) (x : Fin t → Fin n)
    {T : Finset (Fin t → Fin n)} (hT : T ⊆ WalkStabiliser.orbit (metric z (ordinary hn gen)) x q.r)
    (hne : T.Nonempty) (hfix : ∀ y ∈ T, u^d • y = y) :
    ∃ g : TrainingTelescope.Growth row.N 10 20 q.U (log (T.card:ℝ)),
      g.A+g.B ≤ 0.000002*q.U ∧
      (CostTrain.Rapid v → (v.rounds:ℝ)*(log (T.card:ℝ)-0.000012*q.U) ≤
        Training.E z (ordinary hn gen) (CostTrain.largeRadius v * q.r) - q.U) ∧
      ∀ i, g.E i = Training.E z (ordinary hn gen) ((4.86*1.434^i-2.445)*q.r) := by
  have hN := paid.row.N_high
  have hp (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 10000) :
      WalkStabiliser.len (metric z (ordinary hn gen)) (u ^ (j*d)) ≤ 0.001 * q.r :=
    (hu _ (Nat.mul_pos hj hd) (Nat.mul_le_mul hj' hd')).trans (by linarith only [q.hr])
  obtain ⟨H,O,init,fin,stab⟩ := WalkTrainStab.stabiliser (N := row.N)
    (metric z (ordinary hn gen)) x u (u^b) q.hr hT hne d hfix hp (WalkBuild.mult_pos hn)
    (fun i hi j hj hj' => WalkTrainRead.lift hn prep free q.hr hu
      (scale_le q (i := i) (by omega)) (Nat.mul_pos hj hd) (Nat.mul_le_mul hj' hd'))
  let E := fun i => Training.E z (ordinary hn gen) (K i * q.r)
  let cos := fun i => C (u^b) (WalkBuild.ball z (ordinary hn gen) (K i * q.r))
  have hr (i : ℕ) : q.r ≤ K i * q.r := le_mul_of_one_le_left q.hr.le (K_low i)
  have mono : Monotone E := fun i j hij => Training.increasing (pos i q.hr).le
    (mul_le_mul_of_nonneg_right (K_mono hij) q.hr.le)
  refine ⟨⟨E,H,cos,_,WalkBuild.loss n,O,paid.row.N_low,good.vol.le.trans init,fin,stab,?_,?_,mono⟩,
    loss hn hU,?_,fun _ => rfl⟩
  · intro i hi
    have hst := mul_le_mul_of_nonneg_right (K_mono (Nat.le_add_right i 10)) q.hr.le
    have h := WalkTrainRead.read hn gen seed cap prep free big hu (hr i) hst
      (scale_le q (by omega)) (.inr ⟨ratio i q.hr,rfl⟩) (pos _ q.hr) (shift i q.hr)
    rw [add_sub_assoc]
    exact h
  · intro i _ hi
    have h := WalkTrainRead.read hn gen seed cap prep free big hu (hr i) le_rfl
      (scale_le q (by omega)) (.inl rfl) (pos _ q.hr) (direct i q.hr)
    change 2 * cos i ≤ cos i + (E (i+5) - E i) + WalkBuild.loss n at h
    linarith only [h]
  · intro fast
    have fits := paid.limits fast
    have price : CostTrain.largeRadius v * q.r ≤ 10^40 * q.r :=
      mul_le_mul_of_nonneg_right fits.top q.hr.le
    have start : q.r ≤ CostTrain.largeRadius v * q.r :=
      le_mul_of_one_le_left q.hr.le ((by norm_num : (1:ℝ) ≤ 64).trans fits.big)
    have slice := access fast prep _ start price
    refine Centred.estimate (metric z (ordinary hn gen)) x u (u^b) q.hr hT hne d hfix ?_
      ((by decide : 1 ≤ 11).trans fits.long) (WalkBuild.mult_pos hn)
      (mul_le_mul_of_nonneg_right fits.final q.hr.le) ?_ good.vol slice ?_
    · intro j hj hj'
      exact (hu _ (Nat.mul_pos hj hd) (Nat.mul_le_mul hj' hd')).trans (by linarith only [q.hr])
    · exact fun j hj hj' => WalkTrainRead.lift hn prep free q.hr hu price
        (Nat.mul_pos hj hd) (Nat.mul_le_mul hj' hd')
    · have h1 := log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)
      have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num)
      have h3 : 100 ≤ log n := by linarith only [hn.long]
      linarith only [WalkLift.log_bound hn,hU,h1,h2,h3,
        le_self_pow₀ (by linarith only [h3] : 1 ≤ log n) (show (2:ℕ) ≠ 0 by decide)]

end Six.WalkTrainGrowth
end
end

section
/- Six/TrainingEnvelope.lean -/
/-! Absence of a training gain bounds the available volume. This gives
both the mask fee and the list bound at the radii of lines 1477–1498. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open CostTrainRow (Row)
variable {n j t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q : State} {v : CostTrain.Column} {b : Row} {μ : Law (A n)}

theorem envelope {e x y : ℝ} {k : ℕ} (good : Good z ord q)
    (ng : ¬ Gain z ord q v)
    (gpos : 0 < (v.G:ℝ)/100) (hpos : 0 < (v.H:ℝ)/10)
    (lo : 2 ≤ x) (hi : x ≤ M₀) (he : 0 ≤ e) (ex : e ≤ x)
    (acc : Accurate z ord (e*q.r) k μ)
    (grow : q.k ≤ (k:ℝ)) (kn : k ≤ n) (yp : 0 < y) (yk : y*q.k ≤ (k:ℝ)) :
    E z ord (x*q.r) - q.U ≤
      ((x / y^((v.H:ℝ)/10))^(1/((v.G:ℝ)/100)) - 1)*q.U := by
  have hu := q.hU
  have hr := q.hr
  have hX : 1 ≤ x := by linarith
  have bigger := le_mul_of_one_le_left hr.le hX
  have hE := hu.trans_le (good.vol.le.trans (increasing hr.le bigger))
  have hk := q.hk.trans_le grow
  let s : State := ⟨x*q.r, E z ord (x*q.r), (k:ℝ), hr.trans_le bigger, hE, hk⟩
  have ratio : s.r/q.r = x := mul_div_cancel_right₀ _ hr.ne'
  have gs : Good z ord s := by
    obtain ⟨u,low,_,eq,_⟩ := good.law
    have inc := (Nat.cast_le (α:=ℝ)).mp (eq.symm.le.trans grow)
    exact ⟨good.size.trans bigger,rfl,k,low.trans inc,kn,rfl,μ,
      acc.enlarge (mul_nonneg he hr.le) (mul_le_mul_of_nonneg_right ex hr.le)⟩
  have small : (s.U/q.U)^((v.G:ℝ)/100) * (s.k/q.k)^((v.H:ℝ)/10) < x := by
    by_contra! f
    exact ng ⟨s,gs,lo.trans ratio.ge,ratio.le.trans hi,grow,ratio.le.trans f⟩
  have bound : s.U/q.U ≤ (x / y^((v.H:ℝ)/10))^(1/((v.G:ℝ)/100)) := by
    have sp := s.hU
    have xp := zero_lt_one.trans_le hX
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) gpos,
      le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow yp.le
      ((le_div_iff₀ q.hk).mpr yk) hpos.le) (by positivity)) small.le
  rw [sub_mul,one_mul]
  exact sub_le_sub ((div_le_iff₀ hu).mp bound) le_rfl

theorem rowEnvelope (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0241:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    {x : ℝ} (low : 3 ≤ x) (high : x ≤ M₀) (le : (b.s:ℝ)/100 ≤ x) :
    E z ord (x*q.r) - q.U ≤
      ((x / ((b.b:ℝ)/1000-0.00001)^((v.H:ℝ)/10))^(1/((v.G:ℝ)/100)) - 1)*q.U := by
  refine envelope good ng paid.G_pos paid.H_pos ((by norm_num : (2:ℝ)≤3).trans low) high paid.row.s_pos.le le mask ?_
    ?_ paid.row.B_pos ?_
  · rw [ht]
    exact Nat.cast_le.mpr (Nat.le_floor (le_mul_of_one_le_left (by positivity)
      (by linarith only [paid.row.two_p_le,paid.row.p_low])))
  · have hpow := hn.power (x := 0.0241) (y := 1) (by norm_num)
    rw [rpow_one] at hpow
    have lim : (b.b:ℝ)/1000 ≤ log (n:ℝ)^10 :=
      le_trans (by linarith only [hn.long,paid.row.b_hi])
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    have kt : (t:ℝ) ≤ (n:ℝ)^(0.0241:ℝ) := ht ▸ ku.trans small.le
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (by positivity)).trans
      ((mul_le_mul lim kt (by positivity) (by positivity)).trans hpow)
  · rw [ht]
    have big : 100000 ≤ (t:ℝ) := by
      apply le_trans _ (Nat.cast_le.mpr lo)
      apply le_trans _ (start_sq n)
      exact le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    linarith only [big, Nat.lt_floor_add_one ((b.b:ℝ)/1000*t)]

theorem listEnvelope (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0241:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    (i : ℕ) (low : b.N ≤ i) (high : i ≤ b.N+205) :
    E z ord ((4.86*1.434^i-2.445)*q.r) - q.U ≤
      CostTrainPower.term 4.86 i ((b.b:ℝ)/1000-0.00001) (v.H/10) (v.G/100)*q.U := by
  have bound : 3 ≤ 4.86*(1.434:ℝ)^i :=
    by linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.434) (n := i)]
  have lim : 4.86*(1.434:ℝ)^i ≤ M₀ := by
    have sub := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.434) high
    unfold M₀
    linarith only [paid.row.list_upper,sub,bound]
  have ok : (b.s:ℝ)/100 ≤ 4.86*(1.434:ℝ)^i := by
    linarith only [paid.row.list_lower,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.434) low]
  have hp : 0 ≤ 4.86*(1.434:ℝ)^i-2.445 := by linarith only [bound]
  apply le_trans _ (rowEnvelope hn good small ku ng paid ht lo mask bound lim ok)
  exact sub_le_sub (increasing (mul_nonneg hp q.hr.le)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) q.hr.le)) le_rfl

theorem maskEnvelope (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0241:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    (old : Law (A n)) (acc : Accurate z ord q.r t old) :
    E z ord (((if (b.p:ℝ)/10000 = 0.5 then 1 else 2*((b.s:ℝ)/100)-1) + 3.01)*q.r) - q.U ≤
      CostTrain.theta v b * q.U := by
  have up : 2*((b.s:ℝ)/100)-1 + 3.01 ≤ M₀ := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.434)
      (Nat.le_add_right b.N 205)
    unfold M₀
    linarith only [paid.row.list_upper,paid.row.list_lower,h,paid.row.s_pos]
  unfold CostTrain.theta CostTrainPrice.theta
  split
  · have tn : t ≤ n := by
      obtain ⟨k,_,le,eq,_⟩ := good.law
      rwa [← Nat.cast_injective (R := ℝ) (eq.symm.trans ht)]
    have h := envelope (x:=4.01) (e:=1) (y:=1) good ng paid.G_pos paid.H_pos
      (by norm_num) (by norm_num [M₀]) (by norm_num) (by norm_num) (μ:=old) (k:=t)
      (by rwa [one_mul]) ht.le tn (by norm_num) (by rw [one_mul,ht])
    rw [Real.one_rpow,div_one] at h
    rw [show (1:ℝ) + 3.01 = 4.01 by norm_num]
    exact h
  · exact rowEnvelope hn good small ku ng paid ht lo mask
      (by linarith only [paid.row.s_one]) up (by linarith only [paid.row.s_one])

theorem relativeBound (good : Good z ord q) (ng : ¬ Gain z ord q v)
    (paid : CostTrain.Valid v b) (ht : q.k = (t:ℝ)) (acc : Accurate z ord q.r t μ) :
    E z ord (2.01*q.r) - q.U ≤ CostTrain.relativePrice v * q.U := by
  have tn : t ≤ n := by
    obtain ⟨k,_,le,eq,_⟩ := good.law
    rwa [← Nat.cast_injective (R := ℝ) (eq.symm.trans ht)]
  have h := envelope (x:=2.01) (e:=1) (y:=1) good ng paid.G_pos paid.H_pos
    (by norm_num) (by norm_num [M₀]) (by norm_num) (by norm_num) (μ:=μ) (k:=t)
    (by rwa [one_mul]) ht.le tn (by norm_num) (by rw [one_mul,ht])
  simpa only [CostTrain.relativePrice, CostTrainPower.term, pow_zero, mul_one,
    Real.one_rpow,div_one] using h

end Six.Training
#print axioms Six.Training.relativeBound
#print axioms Six.Training.maskEnvelope
end
end

section
/- Six/TrainingList.lean -/
/-! The logarithmic list bound with the five-step terminal sum,
short-conjugates.tex lines 1492–1498, 3101–3149. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open CostTrainRow (Row)
variable {n j t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q : State} {v : CostTrain.Column} {b : Row} {μ : Law (A n)} {D : ℝ}

theorem listBound (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0241:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    (g : TrainingTelescope.Growth b.N 10 20 q.U D)
    (err : g.A+g.B ≤ 0.000002*q.U)
    (control : CostTrain.Rapid v → (v.rounds:ℝ)*(D-0.000012*q.U) ≤
      E z ord (CostTrain.largeRadius v * q.r) - q.U)
    (size : ∀ i, b.N ≤ i → i ≤ b.N+205 →
      g.E i ≤ E z ord ((4.86*1.434^i-2.445)*q.r)) :
    D ≤ CostTrain.xi v b * q.U := by
  let a (i : ℕ) := CostTrainPower.term 4.86 i ((b.b:ℝ)/1000-0.00001) (v.H/10) (v.G/100)
  have each (i : ℕ) (hi : b.N ≤ i) (top : i ≤ b.N+205) : g.E i - q.U ≤ a i*q.U :=
    (sub_le_sub (size i hi top) le_rfl).trans
      (listEnvelope hn good small ku ng paid ht lo mask i hi top)
  rw [CostTrain.xi]
  split
  · rename_i fast
    have fits := paid.limits fast
    have le : 3 ≤ CostTrain.largeRadius v := by linarith only [fits.big]
    have hi : CostTrain.largeRadius v ≤ M₀ := fits.top.trans (by norm_num [M₀])
    have last := (control fast).trans (rowEnvelope hn good small ku ng paid ht lo mask le hi fits.mask)
    have pos : (0:ℝ) < v.rounds := by exact_mod_cast (show 0 < v.rounds by have := fits.long; omega)
    change D ≤ (0.000012 + CostTrainPower.term (v.lead/100) v.rounds
      ((b.b:ℝ)/1000-0.00001) (v.H/10) (v.G/100)/(v.rounds:ℝ))*q.U
    rw [add_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ pos]
    exact (mul_comm _ _).le.trans last
  have sum : (∑ i ∈ range 21, (1/2:ℝ)^i * (g.E (b.N+i*10) - q.U)) ≤
      (∑ i ∈ range 21, a (b.N+10*i) / 2^i) * q.U := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have il := mem_range.mp hi
    rw [Nat.mul_comm i 10,div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (each _ (by omega) (by omega)) (by positivity)
  have endterm := mul_le_mul_of_nonneg_left (each (b.N+205) (by omega) le_rfl)
    (by positivity : (0:ℝ) ≤ 11*(1/2:ℝ)^20)
  have total := g.telescope.trans (add_le_add sum endterm)
  push_cast at total
  change D ≤ (0.000002 + ((∑ i ∈ range 21, a (b.N+10*i) / 2^i) +
    11 * a (b.N+205) / 2^20) / ((b.N:ℝ)+10)) * q.U
  rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [total,mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ (b.N:ℝ)+10)]

end Six.Training
#print axioms Six.Training.listBound
end
end

section
/- Six/TrainingPeak.lean -/
/-! Pay for the tested tuple length from the list size, using the
ball mass of the current law. See short-conjugates.tex, line 1500. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving RouteExitKernel
variable {n t : ℕ} {μ : Law (A n)} {B : Finset (A n)} {F : Finset (Fin n)} {L : ℝ}

def peak (F : Finset (Fin n)) (B : Finset (A n)) (x : Fin t → Fin n) :=
  PromoInsert.imagesIn (Function.Embedding.subtype fun j => j ∈ F) (B.image Subtype.val) x

theorem count_peak (hn : Room n) (ht : t ≤ n)
    (mass : 0.001 ≤ ∑ g ∈ B, μ.mass g)
    (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mix : Relative.Graded (RandomPrefix.asMean (μ^2)) t)
    (lists : ∀ x : Fin t → Fin n, ((peak F B x).card:ℝ) ≤ exp L) :
    (F.card.descFactorial t : ℝ) ≤ 2000000 * exp L := by
  classical
  let T := (univ : Finset (Tuples n t)).filter fun y => ∀ i, y i ∈ F
  let hits (x : Tuples n t) := (B.image fun g => g • x) ∩ T
  have many : F.card.descFactorial t ≤ T.card := by
    let f (x : Fin t ↪ F) := x.trans (Function.Embedding.subtype fun j => j ∈ F)
    have m : ∀ x ∈ (univ : Finset (Fin t ↪ F)), f x ∈ T :=
      fun x _ => mem_filter.mpr ⟨mem_univ _,fun i => (x i).property⟩
    have i : Function.Injective f := by
      intro x y eq
      apply Function.Embedding.ext
      intro j
      apply Subtype.ext
      exact congrArg (fun a : Tuples n t => a j) eq
    simpa only [card_univ,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin]
      using card_le_card_of_injOn f m i.injOn
  have few (x : Tuples n t) : ((hits x).card:ℝ) ≤ exp L := by
    have inj : Function.Injective (fun y : Tuples n t => (y : Fin t → Fin n)) :=
      fun _ _ h => DFunLike.coe_injective h
    apply le_trans _ (lists x)
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn _ ?_ inj.injOn
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_image.mpr ⟨g.val,mem_image_of_mem _ hg,rfl⟩,?_⟩
    exact fun i => ⟨⟨_,(mem_filter.mp hy').2 i⟩,rfl⟩
  exact (Nat.cast_le (α:=ℝ) |>.mpr many).trans (Column.count hn ht mass sym mix T few)

theorem reclaim (hn : Room n) (low : 1 ≤ t) (small : (t:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (large : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (mass : 0.001 ≤ ∑ g ∈ B, μ.mass g)
    (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mix : Relative.Graded (RandomPrefix.asMean (μ^2)) t)
    (lists : ∀ x : Fin t → Fin n, ((peak F B x).card:ℝ) ≤ exp L) :
    0.498*(t:ℝ)*log n ≤ L := by
  have tn : t ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact small.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (show (0.0241:ℝ) ≤ 1 by norm_num)).trans_eq (rpow_one _))
  have two : 2 ≤ log (n:ℝ)^10 := le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have upper := count_peak hn tn mass sym mix lists
  have p := rpow_pos_of_pos hn.pos (0.499:ℝ)
  have twice := (mul_le_mul_of_nonneg_right two p.le).trans
    ((hn.power (y:=499999/1000000) (by norm_num)).trans large)
  have sm := small.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (show (0.0241:ℝ) ≤ 0.499 by norm_num))
  have le : (n:ℝ)^(0.499:ℝ) ≤ ((F.card+1-t:ℕ):ℝ) := by
    have h : t ≤ F.card+1 := (Nat.cast_le (α:=ℝ)).mp (by
      push_cast
      linarith only [sm,twice,p])
    rw [Nat.cast_sub h]
    push_cast
    linarith only [sm,twice]
  have cnt : ((n:ℝ)^(0.499:ℝ))^t ≤ (F.card.descFactorial t:ℝ) := by
    apply (pow_le_pow_left₀ p.le le _).trans
    exact_mod_cast Nat.pow_sub_le_descFactorial F.card t
  have comp := log_le_log (pow_pos p t) (cnt.trans upper)
  rw [log_pow,log_rpow hn.pos,log_mul (by norm_num) (exp_pos _).ne',log_exp] at comp
  have a := le_mul_of_one_le_left hn.plus.le ((Nat.one_le_cast (α:=ℝ)).mpr low)
  linarith only [comp,a,hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000000)]

end Six.Training
#print axioms Six.Training.reclaim
end
end

section
/- Six/WalkTrainLower.lean -/
/-!
# Lower bound for the logarithmic volume in training

Paper.tex, lines 1449–1451 and 1492–1500. Apply the list estimate on the
whole alphabet, retaining only the first start n factors of the tuple
count. This controls the additive losses even at the initial scale.
-/

noncomputable section
namespace Six.WalkTrainLower

open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.WalkState Six.CostSaving Six.Training

variable {n k t : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)} {q : State}

/-- Each of the retained factors is at least n / 2. -/
theorem first_factors (hn : Room n) (lo : start n ≤ t) (hi : t ≤ n) :
    ((n:ℝ) / 2) ^ start n ≤ (n.descFactorial t : ℝ) := by
  have hs : 3 * start n ≤ n := hn.toLarge.spare
  have hhalf : (n:ℝ)/2 ≤ ((n + 1 - start n : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show n ≤ (n + 1 - start n) * 2 by omega)
  refine (pow_le_pow_left₀ (by positivity) hhalf (start n)).trans ?_
  have hfac : (n + 1 - start n) ^ start n ≤ n.descFactorial t := by
    refine (Nat.pow_sub_le_descFactorial n (start n)).trans ?_
    have hpos : 1 ≤ (n - start n).descFactorial (t - start n) :=
      Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hi _)
    rw [← Nat.descFactorial_mul_descFactorial lo]
    exact le_mul_of_one_le_left (Nat.zero_le _) hpos
  exact_mod_cast hfac

theorem lower (hn : Room n) (good : Training.Good z ord q) :
    10 ^ 9 * log (n:ℝ) ^ 2 ≤ q.U := by
  obtain ⟨t, lo, hi, _, μ, sym, short, energy, mixing⟩ := good.law
  let B := WalkStabiliser.ball (metric z ord) q.r
  have mass : 0.001 ≤ ∑ g ∈ B, μ.mass g :=
    (PromotionVolume.ball_mass good.size μ short energy).trans_eq (μ.pr_mem B)
  have hcard : 0 < (B.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1, WalkStabiliser.ball_one _ q.hr.le⟩)
  have lists (x : Fin t → Fin n) :
      ((Training.peak univ B x).card : ℝ) ≤ exp q.U := by
    have hu : q.U = log (B.card : ℝ) := good.vol
    rw [hu, exp_log hcard]
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans (card_image_le.trans card_image_le)
  have hcount := Training.count_peak hn hi mass sym mixing lists
  rw [card_univ, Fintype.card_fin] at hcount
  have hpos := hn.pos
  have h := log_le_log (by positivity) ((first_factors hn lo hi).trans hcount)
  rw [log_pow, log_div hpos.ne' (by norm_num), log_mul (by norm_num) (exp_pos _).ne',
    log_exp] at h
  have hlarge : (10:ℝ)^9 + 2000000 ≤ log n - log 2 := by
    linarith only [hn.long, Real.log_two_lt_d9]
  have hsq : 1 ≤ log (n:ℝ) ^ 2 := one_le_pow₀ (by linarith only [hn.long])
  have hmul := mul_le_mul (start_sq n) hlarge (by positivity) (Nat.cast_nonneg _)
  linarith only [h, hmul, hsq, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2000000 by norm_num)]

end Six.WalkTrainLower
end
end
