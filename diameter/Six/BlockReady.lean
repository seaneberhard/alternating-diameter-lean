import Six.BlockGram
import Six.Reduction
import Six.WalkTraceLate
import Six.BlockEarly

/-!
# The state of the last walk

Paper.tex 2741–2804 and 3244–3308. All estimates in Ready concern the
same law and the common test vector of the reduction. The input to each
successive transition consists of the ball volume, the harmonic spectrum
and the cycle and tensor estimates at the actual rounded tuple sizes.
-/

namespace Six.BlockReady

open Real GroupDiameter Babai.Alt Diameter250 OnAlt CostWalk BlockNext
    WalkCondition WalkOrbit WalkPotential WalkTraceLate WithLp

noncomputable section

variable {n k t : ℕ}

structure Ready (z : OnAlt.Vector n k) (x s : ℝ) (t : ℕ) (ν : A n → ℝ) : Prop where
  lower : 0.0147 ≤ x
  upper : x ≤ 0.128
  level : x = Block.level (log n) t
  size : BlockRatio.minimumSize ≤ t
  pos : 0 < t
  law : IsLaw ν
  trace : fixedTrace (Tuple n t) (power (gram ν) (d (index x))) ≤ 3/2
  atom : gram ν 1 ≤ exp (-(nu (index x) * (t * log (n : ℝ))))
  quadratic : StepBound (meanOp (TraceFinal.copies (A n) k) (gram ν)) (toLp 2 z)
    (s ^ 2 / d (index x))
  displacement : ∑ g, power (gram ν) (d (index x)) g * TraceFinal.D z g ^ 2 ≤ s ^ 2

structure Ball (z : OnAlt.Vector n k) (x s : ℝ) (t : ℕ) (W : Finset (A n)) : Prop where
  nonempty : W.Nonempty
  symm : ∀ g ∈ W, g⁻¹ ∈ W
  volume : Real.exp ((nu (index x) + 0.0001) * (t * Real.log (n : ℝ))) ≤ W.card
  radius : ∀ g ∈ W, TraceFinal.D z g ^ 2 ≤ s ^ 2 / (D (index x) ^ 2 * d (index x))

variable {z : OnAlt.Vector n k} {x s ρ : ℝ} {ν : A n → ℝ} {W : Finset (A n)}

def Data (ν : A n → ℝ) (x ρ : ℝ) (t : ℕ) : Prop :=
  let i := index x
  let β := Block.beta i ρ x
  let T := sizes i ρ x t
  Nonempty (Spectrum n ν i β T) ∧
  ∀ m, d i ≤ m → m < M i → F n ν (T m) m ≤ 3/2 →
    Nonempty (WalkMean.CycleData n (log n) ρ x (power (gram ν) m 1) β m (T m)
      (F n ν (WalkLate.level β m (T m)) (m+1)))

theorem active (hn : Room n) (h : Ready z x s t ν) (hx : 0.125 ≤ x) : Active z x s := by
  have ht := tuple_third hn.one (by linarith only [hn.long]) h.pos (h.level ▸ h.upper)
  have htn : t ≤ n := by omega
  have hlarge := Nat.ceil_le.mp (terminal_size hn.one h.pos (hx.trans_eq h.level))
  have past := (BlockGram.threshold (by linarith only [hn.long]) htn hlarge).1
  obtain ⟨μ,hm,hmix,hpd,hk⟩ := BlockGram.law htn h.law h.trace
  refine ⟨μ,t,h.level,past,hpd,hk,hmix,?_⟩
  rw [Energy, TraceFinal.energy_eq, hm]
  exact h.displacement

theorem traces (hn : Room n) (h : Ready z x s t ν) (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808)
    (data : Data ν x ρ t) :
    ∀ m, d (index x) ≤ m → m ≤ M (index x) →
      F n ν (sizes (index x) ρ x t m) m ≤ 3 / 2 ∧
      (d (index x) < m → F n ν (sizes (index x) ρ x t m) m ≤ 3 / 2 - 1 / 524288) := by
  obtain ⟨⟨spec⟩, cycles⟩ := data
  refine block_traces h.law (by linarith only [hn.long])
    (by linarith only [h.upper,hl]) hr h.lower ?_ rfl ?_ (sizes_step _ _ _ _)
    ?_ ?_ spec cycles
  · rw [sizes_base, h.level, Block.level, div_mul_cancel₀ _ hn.plus.ne']
  · rw [sizes_base]
    exact (le_max_left _ _).trans h.size
  · rw [sizes_base]
    exact h.trace
  · rw [sizes_base]
    exact h.atom

private theorem T_lower (hn : Room n) (ht : 0 < t) :
    2 ≤ (t : ℝ) * log (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  linarith only [hn.long, le_mul_of_one_le_left hn.plus.le h1]

private theorem copies_mul (g u : A n) (w : TraceFinal.Space (A n) k) :
    TraceFinal.copies (A n) k (g*u) w =
      TraceFinal.copies (A n) k g (TraceFinal.copies (A n) k u w) := by
  rw [map_mul]
  rfl

/-- A fixed cutoff suffices since the numerical trace margin in every
nonempty power block is uniform, at least 1/524288. -/
theorem begin_walk (hn : Room n) (hs : 0 < s) (hl : 0.0147 ≤ x) (hu : x ≤ 0.128)
    (he : x = Block.level (log n) t) (ht : BlockRatio.minimumSize ≤ t)
    (hi : IsLaw ν) (volume : Ball z x s t W)
    (hc : ∑ g, ν g * TraceFinal.D z g ^ 2 ≤ 0.04 * (s ^ 2 / d (index x)))
    (htrace : fixedTrace (Tuple n t) (gram ν) ≤ 5/4) :
    Ready z x s t (initialLaw (TraceFinal.copies (A n) k) (toLp 2 z) W ν (index x) s 262144) := by
  have hp := BlockEntropy.minimumSize_pos.trans_le ht
  obtain ⟨hz, _, tr, atom, quad, cost⟩ := initial_law (TraceFinal.copies (A n) k)
    copies_mul (Tuple n t) (j := index x) (k := 262144) (z := toLp 2 z)
    hi volume.nonempty volume.symm hs (by norm_num) (T_lower hn hp)
    volume.volume volume.radius hc htrace
  exact ⟨hl, hu, he, ht, hp, hz, tr, atom, quad, cost⟩

abbrev target (n : ℕ) (x ρ : ℝ) (t : ℕ) : ℝ :=
  Block.level (log n) (nextSize (index x) ρ x t)

abbrev next_radius (n : ℕ) (x ρ : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  scale (index x) (index (target n x ρ t)) * s

theorem grows (hn : Room n) (h : Ready z x s t ν) (hl : 0.524 ≤ ρ) :
    x < target n x ρ t := by
  have hp : 0 < sizes (index x) ρ x t (d (index x)) := by rw [sizes_base]; exact h.pos
  exact (Block.step (by linarith only [hn.long]) (by linarith only [hl])
    (by linarith only [h.lower]) (by rw [sizes_base]; exact h.level)
    hp (sizes_step (index x) ρ x t)).1

theorem advance (hn : Room n) (h : Ready z x s t ν) (hs : 0 < s) (hx : x < 0.125)
    (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808) (data : Data ν x ρ t)
    (volume : Ball z (target n x ρ t) (next_radius n x ρ t s) (nextSize (index x) ρ x t) W) :
    Ready z (target n x ρ t) (next_radius n x ρ t s) (nextSize (index x) ρ x t)
      (nextLaw (TraceFinal.copies (A n) k) (toLp 2 z) W ν (index x)
        (index (target n x ρ t)) s 262144) := by
  have hxy := grows hn h hl
  have hij := index_mono hxy.le
  have hx' : 0 < x := by linarith only [h.lower]
  have hp : 0 < ρ := by linarith only [hl]
  have hu : target n x ρ t ≤ 0.128 := by
    have hadv := advance_size (ρ := ρ) (index x) h.pos h.level
    have hh := overshoot hn.plus hp hx' hadv
    have he : 262144 / log (n : ℝ) ≤ 0.003 := by
      rw [div_le_iff₀ hn.plus]
      linarith only [hn.long]
    unfold target
    linarith only [hx, hh, he]
  have iht := d_lt_M (index x)
  have hb : 0 ≤ Block.beta (index x) ρ x := le_min (by positivity) (B_pos _).le
  have hm := BlockRound.block_mono_ceil iht.le hb (sizes_step (index x) ρ x t)
  rw [sizes_base] at hm
  have htr := (traces hn h hl hr data _ iht.le le_rfl).2 iht
  have ht : 0 < nextSize (index x) ρ x t := h.pos.trans_le hm
  obtain ⟨hz, _, tr, atom, quad, cost⟩ := next_law (TraceFinal.copies (A n) k)
    copies_mul (Tuple n (nextSize (index x) ρ x t)) (k := 262144) (z := toLp 2 z)
    hij h.law volume.nonempty volume.symm hs (by norm_num) (T_lower hn ht)
    volume.volume volume.radius h.quadratic htr (by norm_num)
  exact ⟨h.lower.trans hxy.le, hu, rfl, h.size.trans hm, ht, hz, tr, atom, quad, cost⟩

end
end Six.BlockReady
