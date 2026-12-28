import Six.BlockReady
import GroupDiameter.Levels

/-!
# A common spectrum for all tuple powers

Paper.tex 1633–1643 and 2751–2777. Young's rule expresses each tuple trace
as the same finite list of eigenvalue powers with binomial multiplicities.
The list is independent of both the tuple length and the exponent.
-/

namespace Six.BlockSpectrum

open Finset Equiv GroupDiameter YoungDiagram UnitaryRep Babai.Alt OnAlt
  WalkCondition WalkOrbit WalkTraceLate BlockNext BlockReady CostWalk

noncomputable section

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem mass_mix (μ ν : Law G) : (μ * ν).mass = mix μ.mass ν.mass := by
  funext g
  change (μ.bind (fun h => ν.map (fun u => h * u))).mass g = _
  rw [Law.mass_bind, μ.ex_eq_sum_mass]
  refine Finset.sum_congr rfl fun h _ => congrArg (μ.mass h * ·) ?_
  rw [Law.mass_map, Law.mass]
  simp only [eq_inv_mul_iff_mul_eq]

theorem mass_power (μ : Law G) (m : ℕ) : (μ ^ m).mass = power μ.mass m := by
  induction m with
  | zero =>
    rw [pow_zero]
    funext g
    change (Law.pure (1 : G)).mass g = WalkKernel.oneLaw G g
    simp [WalkKernel.oneLaw, Law.mass_pure, eq_comm]
  | succ m ih =>
    rw [pow_succ', mass_mix, ih, power]

variable {n : ℕ}

abbrev Part (n k : ℕ) := ↥((ofCard n).filter fun Y => GroupDiameter.level Y = k)

abbrev Index (n : ℕ) :=
  Σ k : ↥(Icc 1 n), Σ Y : Part n k,
    Fin Y.val.tail.numTableaux × StandardTableau.OfShape n Y.val

variable {μ : Law (Perm (Fin n))}

def eig (pd : PositiveDefinite μ) (i : Index n) : ℝ :=
  (pd (specht n i.2.1.val)).1.eigenvalues i.2.2.2

theorem eig_nonneg (pd : PositiveDefinite μ) (i : Index n) : 0 ≤ eig pd i :=
  (pd (specht n i.2.1.val)).eigenvalues_nonneg i.2.2.2

theorem formula (pd : PositiveDefinite μ) {t : ℕ} (ht : 2 * t ≤ n) (m : ℕ) :
    fixedTuples t (μ ^ m) = WalkPower.trace (fun i : Index n => i.1.val) (eig pd) t m := by
  rw [fixedTuples_eq_sum_levels ht, WalkPower.trace, Fintype.sum_sigma]
  congr 1
  rw [← Finset.sum_coe_sort]
  refine sum_congr rfl fun k _ => ?_
  rw [levelTrace, ← Finset.sum_coe_sort, mul_sum, Fintype.sum_sigma]
  refine sum_congr rfl fun Y _ => ?_
  have e : tr (specht n Y.val) (μ ^ m) =
      ∑ i, (pd (specht n Y.val)).1.eigenvalues i ^ m := by
    rw [tr, map_pow, (pd (specht n Y.val)).1.sum_eigenvalues_pow]
    rfl
  rw [e, Fintype.sum_prod_type]
  change _ = ∑ _ : Fin Y.val.tail.numTableaux,
    ∑ i, (t.choose k : ℝ) * ((pd (specht n Y.val)).1.eigenvalues i) ^ m
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem common {ν : A n → ℝ} (hν : IsLaw ν) :
    ∃ (N : ℕ) (lev : Fin N → ℕ) (ev : Fin N → ℝ),
      (∀ i, 1 ≤ lev i) ∧ (∀ i, 0 ≤ ev i) ∧
      ∀ t m, 2 * t ≤ n → F n ν t m = WalkPower.trace lev ev t m := by
  let μ := symmetrize (Law.ofMass ν hν.1 hν.2)
  have hm : μ.mass = gram ν := by
    unfold μ
    rw [BlockMix.mass_symmetrize]
    exact congrArg gram (funext fun g => Law.mass_ofMass ν hν.1 hν.2 g)
  have pd : PositiveDefinite (extend μ) := by
    unfold μ
    rw [BlockMix.extend_symmetrize]
    exact positiveDefinite_symmetrize _
  let e := (Fintype.equivFin (Index n)).symm
  refine ⟨_, fun j => (e j).1.val, fun j => eig pd (e j),
    fun j => (mem_Icc.mp (e j).1.property).1, fun j => eig_nonneg pd (e j), ?_⟩
  intro t m ht
  have hf := formula pd ht m
  rw [extend_pow, BlockMix.tuple_trace, mass_power, hm] at hf
  rw [F, hf, WalkPower.trace, WalkPower.trace]
  congr 1
  exact (Equiv.sum_comp e (fun i => (t.choose i.1.val : ℝ) * eig pd i ^ m)).symm

variable {k t : ℕ} {z : OnAlt.Vector n k} {x s ρ : ℝ} {ν : A n → ℝ}

/-- All principal and auxiliary lengths fit the range of Young's rule. -/
theorem spectrum {i : Fin 4} {T : ℕ → ℕ} {β : ℝ}
    (hν : IsLaw ν) (ht : 3 * T (d i) ≤ n) (hcut : BlockAux.cutoff ≤ T (d i))
    (hb : 0 ≤ β) (hB : β ≤ B i)
    (hstep : ∀ m, d i ≤ m → m < M i → T (m+1) = WalkPower.nextSize β m (T m)) :
    Nonempty (Spectrum n ν i β T) := by
  obtain ⟨N, lev, ev, pos, nn, calcF⟩ := common hν
  have small (m : ℕ) (hd : d i ≤ m) (hm : m < M i) :
      2 * WalkLate.level β m (T m) ≤ n := by
    have hnu : nu i ≤ 3/2 := by fin_cases i <;> norm_num [nu]
    have h := (BlockAux.aux_bounds i (t := T) hb hB hcut hstep hd hm).2.le
    have hu : (WalkLate.level β m (T m) : ℝ) ≤ (3/2) * (T (d i) : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hnu (Nat.cast_nonneg _))
    have hh : (3:ℝ) * T (d i) ≤ n := by exact_mod_cast ht
    exact_mod_cast (show (2:ℝ) * WalkLate.level β m (T m) ≤ n by
      linarith only [hu,hh])
  refine ⟨⟨N, lev, ev, pos, nn, ?_, ?_⟩⟩
  · intro m hd hm
    apply calcF
    rcases eq_or_lt_of_le hd with rfl | h
    · omega
    cases m with
    | zero => omega
    | succ m =>
      have h : d i ≤ m := by omega
      have hz : T (m+1) ≤ WalkLate.level β m (T m) :=
        (BlockAux.aux_bounds i (t := T) hb hB hcut hstep h hm).1
      exact (Nat.mul_le_mul_left _ hz).trans (small m h hm)
  · intro m hd hm
    exact calcF _ _ (small m hd hm)

/-- The remaining per-power cycle and tensor information, before
the generating-function estimates of WalkTraceLate. -/
def Raw (ν : A n → ℝ) (x ρ : ℝ) (t : ℕ) : Prop :=
  let i := index x
  let β := Block.beta i ρ x
  let T := sizes i ρ x t
  ∀ m, d i ≤ m → m < M i → F n ν (T m) m ≤ 3/2 →
    Nonempty (RawCycleData n ρ x (power (gram ν) m 1) β m (T m)
      (F n ν (WalkLate.level β m (T m)) (m+1)))

theorem data (hn : Diameter250.Room n) (h : Ready z x s t ν)
    (hl : 0.524 ≤ ρ) (raw : Raw ν x ρ t) : Data ν x ρ t := by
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
  have hlog : x * Real.log (n : ℝ) ≤ Real.log (T (d i) : ℝ) := by
    rw [he, h.level, Block.level, div_mul_cancel₀ _ hn.plus.ne']
  exact ⟨spectrum h.law ht hcut hb hB (sizes_step i ρ x t),
    data_of_counts h.law (by linarith only [hn.long]) h.lower hlog hb hB hcut
      (by omega : 2 * T (d i) ≤ n) (sizes_step i ρ x t) raw⟩

end
end Six.BlockSpectrum
