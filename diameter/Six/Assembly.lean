import Six.Separated
import Six.WalkState
import Six.BlockActual
import Six.RouteExit

/-! The last walk. The fixed test is on the entire displacement ball, so a
negative answer covers both the actual powers and the reading argument.
See the two starts and the four intervals at lines 3211–3308. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostBounds CostWalk WalkState WalkCondition WalkOrbit

variable {n k : ℕ} {S : Finset (A n)} {z : Vector n k} {V : Law (A n)} {g : A n}

def ordinary (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Ordinary (A n) :=
  ⟨length S,(n:ℝ)^(1.626:ℝ),rpow_pos_of_pos hn.pos _,length_unit _,length_sub gen,length_inv gen⟩

def Hit (z : Vector n k) (s r : ℝ) : Prop :=
  ∃ a : A n, a ≠ 1 ∧ D z a ≤ s * (n:ℝ)^(0.002:ℝ) ∧
    (n:ℝ)^r ≤ (Finset.univ.filter (fun i : Fin n => a.val i = i)).card

structure Choice (n : ℕ) (x s u r e d l W σ : ℝ) : Prop where
  large : (n:ℝ)^(0.71865:ℝ) ≤ s
  limits : Limits x 0.125 u r e
  tree : CostRoute.Valid e d l u W
  lower : 0.71865 ≤ σ
  upper : σ < 2.011
  radius : log s / log n ≤ σ + 0.00002
  cheap : displacement σ (fee r) u W < 2.52

variable {ord : Ordinary (A n)} {x s u r e d l W σ : ℝ} {t : ℕ} {ν : A n → ℝ}

def Few (ν : A n → ℝ) (x r : ℝ) : Prop :=
  ∀ m ≤ BlockNext.M (index x), ∀ a : A n, a ≠ 1 → power (gram ν) m a ≠ 0 →
    ((Finset.univ.filter (fun i : Fin n => a.val i = i)).card : ℝ) < (n:ℝ)^r

def ReadingAt (z : Vector n k) (ord : Ordinary (A n)) (x s r : ℝ) (t : ℕ) : Prop :=
  Nonempty (WalkRun.Reading n (metric z ord) (index (BlockReady.target n x r t))
    (BlockReady.next_radius n x r t s) (nextSize (index x) r x t))

/-- A reading can use all the already established traces of the current block. -/
structure LocalInputs (z : Vector n k) (ord : Ordinary (A n)) : Prop where
  prepared : Prepared z ord
  fixed : ∀ {x s u r e d l W σ t ν}, State z ord x s t ν →
    Choice n x s u r e d l W σ → Hit z s r → Many z u (displacement σ (fee r) u W)
  reading : ∀ {x s u r e d l W σ t ν}, State z ord x s t ν →
    Choice n x s u r e d l W σ → ¬ Hit z s r → BlockReady.Data ν x r t →
    ReadingAt z ord x s r t

theorem exit_fixed (hn : Room n) (seed : SeedData S V g z)
    (ch : Choice n x s u r e d l W σ) (words : Many z u (displacement σ (fee r) u W)) :
    Early z u (displacement σ (fee r) u W) := by
  obtain ⟨w,vol,short⟩ := words
  exact RouteExit.early hn ch.limits.target ch.limits.cap
    (displacement_pos ch.tree ch.limits ch.lower) w vol short
    (separates hn seed ch.cheap short) V seed.law.precise seed.energy

def Current (z : Vector n k) (ord : Ordinary (A n)) (x s : ℝ) : Prop :=
  (n:ℝ)^(0.71865:ℝ) ≤ s ∧ ∃ t ν, State z ord x s t ν

theorem iterate (hn : Room n) (seed : SeedData S V g z)
    (localData : LocalInputs z ord) : Dynamics z (Current z ord) := by
  constructor
  · rcases WalkState.opening hn localData.prepared with ⟨ν,h⟩|⟨ν,h⟩
    · exact Or.inl ⟨le_rfl,_,ν,h⟩
    · exact Or.inr ⟨rpow_le_rpow_of_exponent_le hn.one.le (by norm_num),_,ν,h⟩
  · rintro x s ⟨_,t,ν,h⟩ hx
    exact BlockReady.active hn h.ready hx
  · rintro x s u r e d l w σ ⟨big,t,ν,h⟩ hs _ lim tree lower upper price cheap
    have ch : Choice n x s u r e d l w σ := ⟨big,lim,tree,lower,upper,price,cheap⟩
    by_cases hit : Hit z s r
    · exact Or.inl (exit_fixed hn seed ch (localData.fixed h ch hit))
    have few : Few ν x r :=
      (BlockSupport.dichotomy z ν (index x) r h.support).resolve_left hit
    have data := BlockActual.data hn h.ready lim.rho_low few
    obtain ⟨μ,hμ⟩ := WalkState.advance hn h hs lim.order lim.rho_low lim.rho_high data
      (localData.reading h ch hit data)
    have inc (i j : Fin 4) : 1 ≤ BlockNext.scale i j := by
      have one : 1 ≤ BlockNext.S i := by fin_cases i <;> norm_num [BlockNext.S]
      unfold BlockNext.scale
      split <;> linarith only [one]
    exact Or.inr ⟨BlockReady.target n x r t, advance_size (index x) h.ready.pos h.ready.level,
      big.trans (le_mul_of_one_le_left hs.le (inc _ _)),_,μ,hμ⟩

/-- Conditional on the initial ordinary walk and local estimates. -/
theorem uniform_of_local
    (build : ∀ᶠ n : ℕ in atTop, ∀ (hn : Room n) {S : Finset (A n)}
      (gen : Subgroup.closure (S : Set (A n)) = ⊤), (n:ℝ)^(6.21999:ℝ) < diam S →
        StartResult S ∧ ∀ {k}, 0 < k → k ≤ Fintype.card (A n) →
          ∀ V g (z : Vector n k), SeedData S V g z → LocalInputs z (ordinary hn gen)) :
    Faster.RealBound (6.22:ℝ) := by
  apply uniform_of_construction
  filter_upwards [eventually_room,build] with n hn make
  intro S gen
  rcases le_or_gt (diam S : ℝ) ((n:ℝ)^(6.21999:ℝ)) with easy|hard
  · exact Or.inl easy
  obtain ⟨op,steps⟩ := make hn gen hard
  refine Or.inr (from_seed hn gen op ?_)
  intro k hk hk' V g z h
  exact ⟨_,iterate hn h (steps hk hk' V g z h)⟩

end Six.OnAlt
#print axioms Six.OnAlt.uniform_of_local
