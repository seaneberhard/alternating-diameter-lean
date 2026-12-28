import Six.WalkChain
import Six.WalkReading
import Six.BlockEarly

/-! Building the history needed to supply a uniform law, paper.tex
lines 2781–2835 and 3236–3246. A completed block stores only its own
walk, the cost and the traces. No later volume is part of the history. -/
noncomputable section
namespace Six.WalkRun

open Real Set Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.WalkStabiliser Six.WalkChain

variable {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n : ℕ} [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
  {m : Metric G V}

structure Completed (n : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) (i : Fin 4) (s : ℝ) (β : ℝ) (t : ℕ → ℕ) (μ : G → ℝ) : Prop where
  rate : 0 ≤ β ∧ β ≤ B i
  powers : ∀ k, d i ≤ k → k < M i →
    t (k+1) = ⌈(1 + β / ((k:ℝ)+1)) * (t k:ℝ)⌉₊
  law : IsLaw μ
  cost : StepBound (meanOp m.ρ (gram μ)) m.z (s^2 / d i)
  length : LengthBound m.L (gram μ) (m.R * (s^2 / d i))
  trace : ∀ k, d i ≤ k → k ≤ M i → fixedTrace (Fin (t k) ↪ Fin n)
    (power (gram μ) k) ≤ 3/2

/-- A run has an initial level and radius, with a possibly empty list of
completed blocks. The law at its last level is still to be constructed. -/
inductive Run (n : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) : Fin 4 → ℝ → ℕ → Fin 4 → ℝ → ℕ → Prop where
  | start {i s N} : Run n m i s N i s N
  | cons {i j k s r N β t μ} (hij : i ≤ j)
      (done : Completed n m i s β t μ)
      (tail : Run n m j (scale i j * s) (t (M i)) k r N) :
      Run n m i s (t (d i)) k r N

variable {i j k : Fin 4} {s r : ℝ} {N T : ℕ}

theorem rows (run : Run n m i s N j r T) : i ≤ j := by
  induction run with
  | start => exact le_rfl
  | cons h _ _ ih => exact h.trans ih

theorem append (run : Run n m i s N j r T)
    {β : ℝ} {t : ℕ → ℕ} {μ : G → ℝ} (hjk : j ≤ k)
    (done : Completed n m j r β t μ) (ht : T = t (d j)) :
    Run n m i s N k (scale j k * r) (t (M j)) := by
  induction run with
  | start => subst_vars; exact .cons hjk done .start
  | cons h hd _ ih => exact .cons h hd (ih hjk done ht)

private def prepend {α : Type*} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | b+1 => f b


/-- Index a path so the radius and entropy comparisons apply verbatim. -/
theorem history (run : Run n m i s N j r T) (hs : 0 < s)
    (hN : BlockRatio.minimumSize ≤ N) :
    ∃ (J : ℕ) (row : ℕ → Fin 4) (u β : ℕ → ℝ) (t : ℕ → ℕ → ℕ) (μ : ℕ → G → ℝ),
      History n J m μ row u β t ∧ row 0 = i ∧ u 0 = s ∧ t 0 (d (row 0)) = N ∧
        row J = j ∧ u J = r ∧ t J (d (row J)) = T := by
  induction run with
  | @start i s N =>
    refine ⟨0,fun _ => i,fun _ => s,fun _ => 0,fun _ _ => N,fun _ _ => 0,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    constructor
    · constructor
      · exact hs
      · exact hN
      all_goals intro k hk; omega
    all_goals intro k hk; omega
  | @cons i j k s r N b v ν hij done tail ih =>
    have ht := BlockRound.block_mono_ceil (d_lt_M i).le done.rate.1 done.powers
    obtain ⟨J,row,u,β,t,μ,h,hstart,hu,hv,hrow,hu',hv'⟩ :=
      ih (mul_pos (scale_pos _ _) hs) (hN.trans ht)
    refine ⟨J+1,prepend i row,prepend s u,prepend b β,prepend v t,prepend ν μ,
      ?_,rfl,rfl,rfl,hrow,hu',hv'⟩
    constructor
    · constructor
      · exact hs
      · exact hN
      · rintro (_|a) ha
        · exact hij.trans ((rows tail).trans_eq hrow.symm)
        · exact h.chain.row_le a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · change u 0 = scale i (row 0) * s
          rw [hstart, hu]
        · exact h.chain.radius_step a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · exact done.rate
        · exact h.chain.rate a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · exact done.powers
        · exact h.chain.power a (Nat.lt_of_succ_lt_succ ha)
      · rintro (_|a) ha
        · exact hv
        · exact h.chain.join a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.law
      · exact h.law a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.cost
      · exact h.cost a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.length
      · exact h.length a (Nat.lt_of_succ_lt_succ ha)
    · rintro (_|a) ha
      · exact done.trace
      · exact h.trace a (Nat.lt_of_succ_lt_succ ha)


/-- Uniform volume available at the starting level, lines 3238–3241. -/
structure Opening (n : ℕ) (m : Metric G V) (s : ℝ) (N : ℕ) where
  x : ℝ
  σ : ℝ
  u : ℝ
  gap : u + 0.001 ≤ σ
  scale : s = (n:ℝ) ^ σ
  level : N = ⌊(n:ℝ) ^ x / (log n)^2⌋₊
  stop : (n:ℝ) ^ x ≤ log ((WalkStabiliser.ball m ((n:ℝ) ^ u)).card : ℝ)
  large : BlockRatio.minimumSize ≤ N

open Six.WalkSigned Six.WalkSupply Six.WalkIntegral Six.WalkReading

/-- Finite inputs for the two readings, lines 2312–2335 and 2830. -/
structure Reading (n : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) (j : Fin 4) (s : ℝ) (N : ℕ) where
  w : G
  g : G
  d : ℕ
  M : ℕ
  ζ : ℝ
  θ : ℝ
  F : Finset (Fin n)
  peak : (n:ℝ) ^ (499999/1000000:ℝ) ≤ (F.card : ℝ)
  pos : 0 < M
  fixed : ∀ t (z : Fin t ↪ Fin n), (∀ i, z i ∈ F) → g ^ d • z = z

  small : ∀ x ∈ Icc (-100 : ℝ) 0, ∀ l : ℕ, 1 ≤ l → l ≤ 10000 →
    len m (g ^ (l*d)) ≤ 0.001 * radius j s x
  lift : ∀ x ∈ Icc (-100 : ℝ) 0, ∀ i < 6, ∀ l : ℕ, 1 ≤ l → l ≤ 10000 →
    RouteCoset.Lifts w (g ^ (l*d)) (WalkReading.B m j s (x + log (A i))) M
  nonneg : 0 ≤ θ
  error : 100 * (log 1000 + 6 * log (10000 * M) + 6 * (ζ + 131072 * log (n:ℝ))) +
    12 * θ ≤ 0.004 * (N * log (n:ℝ))
  read : ∀ k < 6, ∀ x ∈ Icc (-100 : ℝ) 0, Retained w (WalkReading.B m j s (x + log (A k)))
    (WalkReading.B m j s (x + log (b k))) (WalkReading.B m j s (x + log (long k))) ζ
  short : ∀ k < 6, ∀ x ∈ Icc (log (A k)) (log (b k)),
    Retained w (WalkReading.B m j s x) (WalkReading.B m j s x) (WalkReading.B m j s (x + log 2.46)) θ

omit [DecidableEq G] in
private theorem log_mono (m : Metric G V) :
    Monotone (fun x => log ((WalkStabiliser.ball m x).card : ℝ)) := by
  intro u v huv
  have h := Finset.card_le_card (ball_mono m huv)
  by_cases hu : (WalkStabiliser.ball m u).card = 0
  · simp only [hu, Nat.cast_zero, log_zero]
    by_cases hv : (WalkStabiliser.ball m v).card = 0
    · simp [hv]
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv)
  exact log_le_log (by positivity) (Nat.cast_le.mpr h)


def uniformSet (m : Metric G V) (j : Fin 4) (r : ℝ) :=
  WalkStabiliser.ball m (r / (BlockNext.D j * √(BlockNext.d j : ℝ)))

omit [DecidableEq G] [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)] in
theorem early {J : ℕ} {row : ℕ → Fin 4} {u β : ℕ → ℝ} {t : ℕ → ℕ → ℕ}
    (hn : 0 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ)) (w : Opening n m (u 0) (t 0 (d (row 0))))
    (h : BlockEntropy.Chain J row u β t) (hj : J < 200) :
    exp ((nu (row J) + 0.0001) * (t J (d (row J)) * log (n:ℝ))) ≤
      ((uniformSet m (row J) (u J)).card : ℝ) := by
  have hr := (h.bounds J le_rfl).1
  have hD := D_pos (row J)
  have hd := d_pos (row J)
  have hpos : 0 < ((uniformSet m (row J) (u J)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,ball_one m (by positivity)⟩)
  rw [← le_log_iff_exp_le hpos, ← mul_assoc]
  exact BlockEarly.early h hj hn hL w.gap w.scale w.level (log_mono m) w.stop

omit [DecidableEq G] [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)] in
theorem start_volume (hn : 0 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ)) (w : Opening n m s N)
    (i : Fin 4) : exp ((nu i + 0.0001) * (N * log (n:ℝ))) ≤
      ((uniformSet m i s).card : ℝ) := by
  have h : BlockEntropy.Chain 0 (fun _ => i) (fun _ => s) (fun _ => 0) (fun _ _ => N) := by
    constructor
    · rw [w.scale]; positivity
    · exact w.large
    all_goals intro k hk; omega
  exact early (J := 0) (row := fun _ => i) (u := fun _ => s) (β := fun _ => 0)
    (t := fun _ _ => N) hn hL w h (by decide)

/-- The word supply bound, switching from the opening volume to the
thirty-six-draw estimate after the first 200 blocks. -/
theorem volume (hn : 0 < (n:ℝ)) (hL : 10^60 ≤ log (n:ℝ)) (w : Opening n m s N)
    (h : Run n m i s N j r T) (ht : (T:ℝ) ≤ (n:ℝ) ^ (13/100:ℝ))
    (q : Reading n m j r T) :
    exp ((nu j + 0.0001) * (T * log (n:ℝ))) ≤ ((uniformSet m j r).card : ℝ) := by
  have hs : 0 < s := by rw [w.scale]; positivity
  obtain ⟨J,row,u,β,t,μ,hh,_,h₀,h₁,rfl,rfl,rfl⟩ := history h hs w.large
  by_cases hj : J < 200
  · have w₀ : Opening n m (u 0) (t 0 (d (row 0))) := by rw [h₀,h₁]; exact w
    exact early (J := J) (m := m) (row := row) (u := u) (t := t) hn hL w₀ hh.chain hj
  apply WalkReading.supply m q.w (row J) (hh.chain.bounds J le_rfl).1
    (by linarith) (BlockEntropy.minimumSize_pos.trans_le (hh.chain.bounds J le_rfl).2)
    q.pos q.fixed q.small q.lift q.nonneg q.error q.read q.short
  exact targets hh (not_lt.mp hj) (by linarith only [hL]) q.peak ht

end Six.WalkRun
