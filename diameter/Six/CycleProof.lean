import Six.CycleTrue

/-!
# The remaining first-test estimates and their consequence

Paper.tex, lines 47–215. This module isolates the one-row and joint
score bounds for the first reading. All the events below involve
the actual permutations and the two independent opening masks.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder Equiv
open Diameter250 Diameter250.Faster
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleMasks Six.CycleWrong Six.CycleTrue
namespace Six.CycleProof

variable {n m N score a b : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w : A n} {S : Finset (A n)} {r s t R ρ : ℝ}

def density (w : A n) (N : ℕ) : ℝ := by
  classical
  exact ((univ.filter (fun p : Fin n × Fin n => CycleRead.matched w.val N p.1 p.2)).card : ℝ) /
    (n:ℝ)^2

def thresholdScore (w : A n) (N m : ℕ) : ℕ :=
  ⌈(window n m:ℝ) * density w N + CycleTrue.rate n m / 2⌉₊

def Coverage (w : A n) (N m : ℕ) : Prop :=
  log (n:ℝ) ^ (1/3:ℝ) * ((n:ℝ) -
    ((univ.filter fun x => window n m < period w x ∧ period w x ≤ N).card : ℝ)) ≤
    21000000 * n

/-- The two estimates still required for the first image in the reading
argument. Single bounds a score loss on a fixed row for a typical W.
Joint bounds the simultaneous score event on distinct cycle pairs after W. -/
structure Estimates (μ : Babai.Law B) (w : A n) (N m score : ℕ) : Prop where
  single : ∀ c : A n, c*w = w*c → ∀ u : A n, (fixed u).card = m →
    ∀ x, window n m < period w x → period w x ≤ N →
      Single μ w c u N (window n m) score x
  joint : ∀ c d : A n, c*w = w*c → d*w = w*d →
    ∀ x, window n m < period w x → period w x ≤ N → d.val x ≠ c.val x →
      Joint μ w c d N (window n m) (quota n m) score x

def ScoreEstimates (n : ℕ) : Prop :=
  ∀ {B : Finset (A n)} {μ : Babai.Law B}, Opening μ →
    ∀ {m N : ℕ}, Scale n m → ∀ w : A n, Coverage w N m →
      (∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) →
      Estimates μ w N m (thresholdScore w N m)

theorem first (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (comm : ∀ v ∈ C, v*w = w*v) (est : Estimates μ w N m score) :
    First μ C w m N (quota n m) score := by
  intro f hf c hc v hv x hx hx'
  have good := CycleTrue.true_bound sc law hx.le comm hf hc classes hv
    (est.single c (comm _ hc) v hv x hx hx')
  have bad := CycleWrong.false_bound (score := score) (h := quota n m) sc law hx.le comm hf hc
    (fun d hd he => est.joint c d (comm _ hc) (comm _ hd) x hx hx' he) v
  let P (y : Fin n) (p : A n × A n) := pass C w f c v N (window n m) (quota n m) score x y p
  let E (p : A n × A n) := ∀ y, P y p ↔ y = c.val x
  have fail : (μ.independent μ).prob (fun p => ¬ E p) ≤ 34/1000 + 101/10000 := by
    refine ((μ.independent μ).split_le ?_).trans (add_le_add good bad)
    intro p _ h
    by_contra! h'
    apply h
    intro y
    constructor
    · exact fun h => by_contra fun e => h'.2 y e h
    rintro rfl
    exact h'.1
  rw [Law.complement] at fail
  change 19/20 ≤ (μ.independent μ).prob E
  linarith only [fail]

/-- Keep the full quantitative loss bound for use with the scores. -/
theorem filter_with_coverage (hn : Room n) (pr : CycleStart.Prepared S u r ρ a b m) :
    ∃ c, CycleStart.Prepared S u r ρ a c m ∧ Coverage (u^c) (n/c) m := by
  have hf : CycleFilter.FixedBound u.val m := by
    intro i hi hin
    rw [Fintype.card_fin] at hin
    rw [CycleStart.fixedLetters_eq]
    exact pr.fixed_le i hi hin
  obtain ⟨c,hc,ht,cost,length,mark,cls,e⟩ := interval u.val (Fintype.card_fin n)
    pr.setup.size (by linarith only [hn.long]) hf pr.limit
  have cov : Coverage (u^c) (n/c) m := e
  let G := univ.filter fun x => window n m < period (u^c) x ∧ period (u^c) x ≤ n/c
  have low : 210000000 ≤ (log (n:ℝ))^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) hn.plus.le (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith only [hn.long]
  have sub : G.card ≤ n := by simpa using card_le_univ G
  have bnd := mul_le_mul_of_nonneg_right low
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr sub))
  change log (n:ℝ) ^ (1/3:ℝ) * ((n:ℝ) - G.card) ≤ _ at e
  have good : 9 * n ≤ 10 * G.card := by
    exact_mod_cast (show 9 * (n:ℝ) ≤ 10 * G.card by linarith only [bnd,e])
  exact ⟨c,⟨⟨pr.setup.size,pr.setup.rad,pr.setup.cap,pr.setup.gap,pr.setup.power,mark⟩,
    pr.index_pos,pr.index_le,pr.witness,pr.fixed_le,pr.lower,pr.limit,hc,ht,cost,length,cls,good⟩,cov⟩

theorem tests (hn : Room n) (pr : CycleStart.Prepared S u r ρ a b m)
    (base : Level S r (start n)) (cov : Coverage (u^b) (n/b) m) (est : ScoreEstimates n) :
    CycleLong.Tests S u r a b m := by
  obtain ⟨μ,law⟩ := opening hn base
  have sc : Scale n m := ⟨hn,pr.lower,pr.limit⟩
  have ht (s t : ℝ) : CycleLong.TestsAt S u r s t a b m := by
    have prob := est law sc (u^b) cov pr.classes
    exact ⟨_,_,_,_,reading pr hn law (first sc law pr.classes
      (fun _ hd => (mem_commuters.mp hd).2) prob)⟩
  exact ⟨fun _ _ => ht _ _,fun _ _ _ => ht _ _⟩

/-- The forecast used at the promotion radius, conditionally on the two
remaining finite score estimates. -/
theorem forecast (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hR : 0 ≤ R) (hr : (n:ℝ) * R ≤ r) (hu : u ∈ ball S R)
    (ho : n ^ 3 < orderOf u) (est : ScoreEstimates n)
    (base : Level S r (start n)) (sep : Tight S (14*stage r 219)) (cost : Calm S r) :
    ∃ d, Peak u d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour u d).card ∧
      Nonempty (Forecast13 (ball S r) (colour u d) (exp (4855/10000 * volume S r))
        ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) := by
  have hr0 := (mul_nonneg (Nat.cast_nonneg n) hR).trans hr
  have le : r ≤ 14*stage r 219 := (by linarith : r ≤ 100*r).trans (stage_local hr0)
  have hρ : (804:ℝ)/1000 ≤ 808/1000 := by norm_num
  obtain ⟨a,b,m,pr⟩ := CycleStart.prepare_of_order hn hρ hR hr hu ho (sep.mono le)
  obtain ⟨c,pc,cov⟩ := filter_with_coverage hn pr
  exact CycleBridge.forecast_of_tests hn large hρ pc (tests hn pc base cov est)
    base.size (CycleStart.tight_at sep) cost

end Six.CycleProof
end
