import Six.WalkStateCore
/-! Walk invariant for the actual alternating action. The earlier blocks
are retained so the volume of the next uniform ball follows from the
history and the two finite readings. See paper.tex 2781–2835, 3236–3246. -/

noncomputable section
namespace Six.WalkState
set_option maxHeartbeats 175000
open Real GroupDiameter Babai.Alt Diameter250 OnAlt CostWalk BlockNext
  WalkCondition WalkOrbit WalkPotential WithLp WalkRun BlockReady

variable {n k t : ℕ} {x s ρ : ℝ} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {ν : A n → ℝ}

/-- The stop volume and the walk before adding the first uniform law.
Only the ordinary length of this walk, its quadratic displacement and
one trace of its Gram law enter the initial step. -/
def Seed (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (a σ u : ℝ) : Prop :=
  let N := initial n a
  let s := (n:ℝ) ^ σ
  let i := index (Block.level (log n) N)
  BlockRatio.minimumSize ≤ N ∧
  (n:ℝ)^a ≤ log ((WalkStabiliser.ball (metric z ord) ((n:ℝ)^u)).card : ℝ) ∧
  ∃ ν : A n → ℝ, IsLaw ν ∧
    (∑ g, ν g * TraceFinal.D z g ^ 2) ≤ 0.04 * (s ^ 2 / d i) ∧
    fixedTrace (Tuple n N) (gram ν) ≤ 5/4 ∧
    LengthBound ord.L ν (ord.R * (s^2 / d i) / 4)

def Prepared (z : OnAlt.Vector n k) (ord : Ordinary (A n)) : Prop :=
  Seed z ord 0.0158 0.71865 0.71072 ∨ Seed z ord 0.04795 1.326 1.302

private theorem begin_seed (hn : Room n) {a σ u : ℝ} (ha : 0.0158 ≤ a)
    (ha' : a ≤ 0.04795) (hgap : u + 0.001 ≤ σ) (h : Seed z ord a σ u) :
    ∃ ν, State z ord (Block.level (log n) (initial n a)) ((n:ℝ)^σ) (initial n a) ν := by
  obtain ⟨hlarge,hstop,μ,hμ,hcost,htrace,hl⟩ := h
  obtain ⟨_,hlo,hhi⟩ := initial_bounds hn.one hn.long hn.logs
    (show 0.01 ≤ a by linarith)
  let y := Block.level (log n) (initial n a)
  let S := (n:ℝ)^σ
  have hs : 0 < S := rpow_pos_of_pos hn.pos _
  let o : Opening n (metric z ord) S (initial n a) :=
    ⟨a,σ,u,hgap,rfl,rfl,hstop,hlarge⟩
  have hb : Ball z y S (initial n a) (W z ord y S) :=
    ball_of_volume hs (start_volume hn.pos hn.long o (index y))
  have hready := begin_walk hn hs (show 0.0147 ≤ y by dsimp [y]; linarith)
    (show y ≤ 0.128 by dsimp [y]; linarith) rfl hlarge hμ hb hcost htrace
  refine ⟨_,hready,?_,BlockSupport.first hn hs z (W z ord y S) μ (index y),
    index y,S,initial n a,⟨o⟩,Run.start⟩
  exact (initial_length (TraceFinal.copies (A n) k) (z := toLp 2 z) (W := W z ord y S)
    (s := S) (k := 262144) (j := index y) ord.pos.le ord.unit ord.sub (inv_sub ord) hl
    (fun g hg => (W_bounds g hg).2)).1

theorem opening (hn : Room n) (h : Prepared z ord) :
    (∃ ν, State z ord (Block.level (log n) (initial n 0.0158)) ((n:ℝ)^(0.71865:ℝ))
        (initial n 0.0158) ν) ∨
    (∃ ν, State z ord (Block.level (log n) (initial n 0.04795)) ((n:ℝ)^(1.326:ℝ))
        (initial n 0.04795) ν) := by
  rcases h with h|h
  · exact Or.inl (begin_seed hn (u := 0.71072) (by norm_num) (by norm_num) (by norm_num) h)
  · exact Or.inr (begin_seed hn (u := 1.302) (by norm_num) (by norm_num) (by norm_num) h)

private theorem level_le (hn : Room n) (h : Ready z x s t ν) (hx : x < 0.125)
    (hl : 0.524 ≤ ρ) :
    (nextSize (index x) ρ x t : ℝ) ≤ (n:ℝ) ^ (13/100:ℝ) := by
  have hx' : 0 < x := by linarith only [h.lower]
  have hp : 0 < ρ := by linarith only [hl]
  have ht := nextSize_pos (index x) h.pos hx' hp
  have hadv := advance_size (ρ := ρ) (index x) h.pos h.level
  have hh := overshoot hn.plus hp hx' hadv
  have he : 262144 / log (n : ℝ) ≤ 0.003 := by
    rw [div_le_iff₀ hn.plus]
    linarith only [hn.long]
  have hb : Block.level (log n) (nextSize (index x) ρ x t) ≤ 13/100 := by
    linarith only [hx,hh,he]
  rw [Block.level, div_le_iff₀ hn.plus] at hb
  rw [← log_le_log_iff (Nat.cast_pos.mpr ht) (rpow_pos_of_pos hn.pos _), log_rpow hn.pos]
  exact hb

/-- Completed traces, with the same ceilings as the numerical step. -/
theorem completed (hn : Room n) (h : State z ord x s t ν)
    (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808) (data : Data ν x ρ t) :
    Completed n (metric z ord) (index x) s (Block.beta (index x) ρ x)
      (sizes (index x) ρ x t) ν := by
  have hx : 0 < x := by linarith only [h.ready.lower]
  have hp : 0 < ρ := by linarith only [hl]
  refine ⟨⟨le_min (by positivity) (B_pos _).le, min_le_right _ _⟩,
    sizes_step _ _ _ _, h.ready.law, h.ready.quadratic, h.length, ?_⟩
  exact fun m hm hm' => (traces hn h.ready hl hr data m hm hm').1


/-- A single step of the six-interval volume argument. The new ball is
constructed by the proof from the earlier history and the reading inputs. -/
theorem advance (hn : Room n) (h : State z ord x s t ν) (hs : 0 < s)
    (hx : x < 0.125) (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808) (data : Data ν x ρ t)
    (hread : Nonempty (Reading n (metric z ord) (index (target n x ρ t))
      (next_radius n x ρ t s) (nextSize (index x) ρ x t))) :
    ∃ μ, State z ord (target n x ρ t) (next_radius n x ρ t s)
      (nextSize (index x) ρ x t) μ := by
  let y := target n x ρ t
  let R := next_radius n x ρ t s
  let T := nextSize (index x) ρ x t
  have hy := index_mono (grows hn h.ready hl).le
  obtain ⟨i,r,N,⟨o⟩,p⟩ := h.path
  have p' : Run n (metric z ord) i r N (index y) R T :=
    WalkRun.append p hy (completed hn h hl hr data) (sizes_base _ _ _ _).symm
  obtain ⟨q⟩ := hread
  have hv := WalkRun.volume hn.pos hn.long o p' (level_le hn h.ready hx hl) q
  have hb : Ball z y R T (W z ord y R) :=
    ball_of_volume (mul_pos (scale_pos _ _) hs) hv
  have hrdy := BlockReady.advance hn h.ready hs hx hl hr data hb
  refine ⟨_,hrdy,?_,BlockSupport.next hn hs z (W z ord y R) ν (index x) (index y),
    i,r,N,⟨o⟩,p'⟩
  exact (next_length (TraceFinal.copies (A n) k) (z := toLp 2 z) (W := W z ord y R)
    (k := 262144) hy hs ord.pos.le ord.unit ord.sub (inv_sub ord) h.length
    (fun g hg => (W_bounds g hg).2)).1

end Six.WalkState
