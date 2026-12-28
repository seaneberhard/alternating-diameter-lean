import Six.BlockCounts

/-! # Removing the h places

Paper.tex 1667–1675. A representative of each cycle recovers every
deleted entry. The identity is treated separately when extending a tuple.
-/

namespace Six.BlockDelete
noncomputable section
open Real Finset Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkTraceLate
    WalkCondition WalkOrbit BlockCounts

set_option maxHeartbeats 120000
variable {n h a t m : ℕ} {ν : A n → ℝ} {ρ : ℝ}

def letters (σ : A n) := (univ.filter (fun i : Fin n => σ.val i = i)).card

theorem count (σ : A n) (t : ℕ) :
    (∑ w : Tuple n t, if σ • w = w then (1 : ℝ) else 0) =
      ((letters σ).descFactorial t : ℝ) := by
  rw [letters, ← WalkCard.card_tuples_in, sum_boole]
  congr 2
  ext w
  simp only [mem_filter, mem_univ, true_and]
  exact Function.Embedding.ext_iff

theorem extend_desc (r t l : ℕ) (ht : t ≤ l) :
    r.descFactorial l ≤ r.descFactorial t * r ^ (l-t) := by
  induction ht with
  | refl => simp
  | @step k h ih =>
    rw [Nat.descFactorial_succ, Nat.succ_sub h, pow_succ, ← mul_assoc, mul_comm (r-k)]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

theorem indicator (hν : IsLaw ν) (m t : ℕ) :
    fixedTuples t ((extend (symLaw hν))^m) = F n ν t m := by
  rw [extend_pow, BlockMix.tuple_trace, BlockSpectrum.mass_power, symLaw_mass]
  rfl

theorem falling (ν : A n → ℝ) (m t : ℕ) :
    F n ν t m = ∑ σ, power (gram ν) m σ * ((letters σ).descFactorial t : ℝ) := by
  unfold F fixedTrace
  exact sum_congr rfl fun σ _ => congrArg (power (gram ν) m σ * ·) (count σ t)

def Few (ν : A n → ℝ) (m : ℕ) (ρ : ℝ) : Prop :=
  ∀ g : A n, g ≠ 1 → power (gram ν) m g ≠ 0 → (letters g : ℝ) < (n : ℝ) ^ ρ

theorem extend_upper (hn : 1 ≤ (n : ℝ)) (hν : IsLaw ν)
    (hf : Few ν m ρ) (ht : t ≤ n) (htr : F n ν t m ≤ 3/2) (l : ℕ) :
    F n ν l m ≤ 3/2 * (n : ℝ) ^ (ρ * ((l-t : ℕ) : ℝ)) +
      power (gram ν) m 1 * (n : ℝ) ^ l := by
  have np := zero_lt_one.trans_le hn
  let q := power (gram ν) m
  have law : IsLaw q := power_law (gram_law hν) m
  rcases le_total l t with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (law.1 _) (by positivity))
    rw [← indicator hν] at htr ⊢
    exact (((positive hν).pow m).fixedTuples_mono h ht).trans htr
  rw [Real.rpow_mul_natCast np.le]
  let c := ((n : ℝ) ^ ρ) ^ (l - t)
  have upper (σ : A n) :
      q σ * ((letters σ).descFactorial l : ℝ) ≤
      q σ * ((letters σ).descFactorial t : ℝ) * c +
        (if σ = 1 then q 1 * (n:ℝ)^l else 0) := by
    by_cases hσ : σ = 1
    · subst σ
      rw [ite_eq_left rfl]
      apply le_add_of_nonneg_of_le (mul_nonneg
        (mul_nonneg (law.1 _) (Nat.cast_nonneg _)) (by unfold c; positivity))
      apply mul_le_mul_of_nonneg_left _ (law.1 _)
      have hn' : letters (1 : A n) ≤ n := by simp [letters]
      exact_mod_cast (Nat.descFactorial_le_pow _ l).trans (Nat.pow_le_pow_left hn' _)
    rw [ite_eq_right hσ, add_zero, mul_assoc]
    by_cases hq : q σ = 0
    · simp [hq]
    apply mul_le_mul_of_nonneg_left _ (law.1 _)
    have hh : ((letters σ).descFactorial l : ℝ) ≤
        ((letters σ).descFactorial t : ℝ) * (letters σ : ℝ) ^ (l-t) := by
      exact_mod_cast extend_desc (letters σ) t l h
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hf σ hσ hq).le _) (Nat.cast_nonneg _))
  have hsum := sum_le_sum (s := univ) (fun σ _ => upper σ)
  rw [sum_add_distrib, ← Finset.sum_mul, sum_ite_eq', ite_eq_left (mem_univ _)] at hsum
  rw [falling] at htr ⊢
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_right htr (by unfold c; positivity)) le_rfl)

theorem remove (hn : 1 ≤ (n : ℝ)) {μ : Law (Perm (Fin n))} (pd : PositiveDefinite μ)
    (ha : a ≤ n) (e : Fin h ↪ Fin a) (χ : Perm (Fin h)) :
    twistedTrace μ (viaEmbeddingHom e χ) ≤
      (n:ℝ)^χ.numCycles * fixedTuples (a-h) μ := by
  have hha : h ≤ a := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨R, hR, long⟩ := exists_long_cycles χ (m := χ.numCycles) le_rfl
  rw [Fintype.card_fin] at long
  refine (twistedTrace_le_of_cycles pd _ (R.map e) (t := a-h) (by omega) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ fixedTuples_nonneg)
  · rw [Fintype.card_fin]
    by_cases hp : h = 0
    · omega
    letI : Nonempty (Quotient (Perm.SameCycle.setoid χ)) :=
      ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have cyc_pos : 0 < χ.numCycles := χ.numCycles_eq_card_quotient ▸ Nat.card_pos
    have hh := Nat.le_of_mul_le_mul_left long cyc_pos
    refine (show a ≤ a-h + h by omega).trans (Nat.add_le_add_left (hh.trans ?_) _)
    refine card_le_card_of_injOn e (fun i hi => ?_) e.injective.injOn
    obtain ⟨r, hr, cycle⟩ : ∃ r ∈ R, χ.SameCycle r i := by simpa using hi
    simpa using ⟨r, hr, sameCycle_viaEmbeddingHom cycle⟩
  · rw [card_map]
    exact pow_le_pow_right₀ hn hR

theorem small (hn : 1 ≤ (n : ℝ)) (hν : IsLaw ν) (hf : Few ν m ρ)
    (ht : t ≤ a) (ha : a ≤ n) (htr : F n ν t m ≤ 3/2)
    (e : Fin h ↪ Fin a) (χ : Perm (Fin h)) :
    twistedTrace ((extend (symLaw hν))^m) (viaEmbeddingHom e χ) ≤
      (n:ℝ) ^ (χ.numCycles : ℝ) *
        (3 / 2 * (n:ℝ) ^ (ρ * (((a - t) - h : ℕ) : ℝ)) +
          power (gram ν) m 1 * (n:ℝ) ^ ((a:ℝ) - h)) := by
  have hha : h ≤ a := by simpa using Fintype.card_le_of_embedding e
  rw [Real.rpow_natCast, ← Nat.cast_sub hha, Real.rpow_natCast,
    show a - t - h = a - h - t by omega]
  apply (remove hn ((positive hν).pow m) ha e χ).trans
  rw [indicator]
  exact mul_le_mul_of_nonneg_left (extend_upper hn hν hf (ht.trans ha) htr _) (by positivity)

end
end Six.BlockDelete
