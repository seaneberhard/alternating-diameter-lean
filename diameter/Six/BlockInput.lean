import Six.BlockFibres

/-!
# Supplying the cycle recurrence

Paper.tex 1640–1675. The local walk information used here consists only of
the bound on the number of fixed letters, the old trace and the bounds on
tuple size. The outstanding permutation arguments are independent of the
state and the schedule.
-/

namespace Six.BlockInput

open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition
  WalkOrbit WalkTraceLate WalkMean CostWalk BlockNext BlockReady BlockSpectrum
  BlockCounts BlockFibres

noncomputable section
variable {n k t : ℕ} {ν : A n → ℝ} {z : OnAlt.Vector n k} {x s ρ : ℝ}

structure Facts (n : ℕ) : Prop where
  matching : ∀ h, Even h → Generating (pairs h)
  square : ∀ h, Generating (squares h)
  split : ∀ {ν : A n → ℝ} (hν : IsLaw ν) (m : ℕ) {a h : ℕ} (_ha : a ≤ n)
    (hh : h ≤ a) (χ : Perm (Fin h)), 2 ≤ χ.numCycles →
      PairBound a h χ.numCycles (W hν m a) (price hν m hh χ)

theorem combine {a m : ℕ} (hn : Diameter250.Room n) (hν : IsLaw ν)
    (hf : BlockDelete.Few ν m ρ) (ht : t ≤ a) (ha : a ≤ n)
    (hl : log (n : ℝ) ^ 4 ≤ a) (htr : F n ν t m ≤ 3/2) (facts : Facts n) :
    let p := power (gram ν) m 1
    ∃ w : ℕ → ℝ, (∀ k, 0 ≤ w k) ∧
      (∀ k, k < a / (m+1) → Even k →
        Nonempty (Counts n (log n) ρ x p a (a-t) k w (w k))) ∧
      Nonempty (Counts n (log n) ρ x p a (a-t) (a / (m+1)) w (mean hν m a)) := by
  have many : 2 ≤ (a:ℝ)/(log n)^2 := by
    have plus := hn.plus
    have big : 2 ≤ log (n:ℝ)^2 := by nlinarith only [hn.long]
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by nlinarith only [big] : 2 * log (n:ℝ)^2 ≤ log (n:ℝ)^4) hl
  have bound {h : ℕ} (hh : h ≤ a) (χ : Perm (Fin h)) (hb : (a:ℝ)/(log n)^2 ≤ χ.numCycles) :
      PairBound a h χ.numCycles (W hν m a) (price hν m hh χ) :=
    facts.split hν m ha hh χ (by exact_mod_cast many.trans hb)
  have hk := Nat.div_le_self a (m+1)
  refine ⟨W hν m a, W_nonneg hν m a, ?_, ?_⟩
  · intro k small even
    have hka := small.le.trans hk
    rw [show W hν m a k = (pairs k).ex (price hν m hka) from dite_eq_left hka]
    exact BlockFibres.count hn.one.le hν hf ht ha htr hka _ (facts.matching k even) (bound hka)
  · have eq : mean hν m a = (squares (a / (m+1))).ex (price hν m hk) :=
      (Law.ex_map ..).symm
    rw [eq]
    exact BlockFibres.count hn.one.le hν hf ht ha htr hk _ (facts.square _) (bound hk)

theorem derived (hn : Diameter250.Room n) (h : Ready z x s t ν)
    (hl : 0.524 ≤ ρ) (few : ∀ m ≤ M (index x), BlockDelete.Few ν m ρ)
    (facts : Facts n) : Input h.law x ρ t := by
  let i := index x
  let T := sizes i ρ x t
  have hb : 0 ≤ Block.beta i ρ x := by
    have hx : 0 < x := by linarith only [h.lower]
    have hp : 0 < ρ := by linarith only [hl]
    exact le_min (by positivity) (B_pos i).le
  have hB : Block.beta i ρ x ≤ B i := min_le_right _ _
  have he : T (d i) = t := sizes_base i ρ x t
  have ht : 3 * T (d i) ≤ n := by
    rw [he]
    exact tuple_third hn.one (by linarith only [hn.long]) h.pos (h.level ▸ h.upper)
  have hcut : BlockAux.cutoff ≤ T (d i) := by
    rw [he]
    exact (le_max_left _ _).trans h.size
  have ht4 : log (n:ℝ) ^ 4 ≤ t := by
    apply log_fourth (by linarith only [hn.long]) h.lower (Nat.cast_pos.mpr h.pos)
    rw [h.level, Block.level, div_mul_cancel₀ _ hn.plus.ne']
  intro m hd hm htr
  let a := WalkLate.level (Block.beta i ρ x) m (T m)
  have hnu (r : Fin 4) : nu r ≤ 3 := by fin_cases r <;> norm_num [nu]
  have ha : (a:ℝ) ≤ n := by
    refine le_trans (BlockAux.aux_bounds i (t := T) hb hB hcut (sizes_step i ρ x t) hd hm).2.le ?_
    exact (mul_le_mul_of_nonneg_right (hnu i) (Nat.cast_nonneg _)).trans (by exact_mod_cast ht)
  have hta : T m ≤ a := Nat.le_add_right _ _
  have hmono := BlockRound.block_mono_ceil (t := T) hd hb
    (fun j hj hj' => sizes_step i ρ x t j hj (hj'.trans hm))
  have h4 := ht4.trans (Nat.cast_le.mpr (he.ge.trans (hmono.trans hta)))
  exact combine hn h.law (few m hm.le) hta (Nat.cast_le.mp ha) h4 htr facts

end
end Six.BlockInput
