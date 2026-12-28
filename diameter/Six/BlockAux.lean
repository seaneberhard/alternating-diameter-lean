import Six.BlockCap

/-!
# The auxiliary tuples fit the identity-atom bound

In paper.tex, lines 1633–1643, the auxiliary level is obtained by rounding
down the extra number of letters. Lines 2560–2563 and 2772–2777 specify
the extra rate and allow a start at any of the four values of `d`.
-/

namespace Six.BlockAux

open Real Six.BlockRound
noncomputable section

def auxSize (t : ℕ → ℕ) (β ε : ℝ) (m : ℕ) : ℕ :=
  t m + ⌊(β + ε) * (t m : ℝ) / ((m : ℝ) + 1)⌋₊

section
variable {t : ℕ → ℕ} {β B ε : ℝ} {d m M : ℕ}

theorem aux_covers (hgap : (m : ℝ) + 1 ≤ ε * (t m : ℝ))
    (hstep : t (m+1) = ⌈(1 + β / ((m : ℝ)+1)) * (t m : ℝ)⌉₊) :
    t (m+1) ≤ auxSize t β ε m := by
  have h := Nat.lt_floor_add_one ((β + ε) * (t m : ℝ) / ((m : ℝ)+1))
  have he := (one_le_div (show 0 < (m : ℝ)+1 by positivity)).mpr hgap
  have hsplit : (β + ε) * (t m : ℝ) / ((m : ℝ)+1) =
      β * (t m : ℝ) / ((m : ℝ)+1) + ε * (t m : ℝ) / ((m : ℝ)+1) := by ring
  rw [hstep, Nat.ceil_le, auxSize, Nat.cast_add, add_mul 1, one_mul, div_mul_eq_mul_div]
  linarith only [h, he, hsplit]

theorem aux_le_exp (hdm : d ≤ m) (hmM : m < M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (he : 0 ≤ ε)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    (auxSize t β ε m : ℝ) ≤ Real.exp ((B + ε) * H d M) *
      ((t d : ℝ) + ((M - d : ℕ) : ℝ)) := by
  have hBe := add_nonneg (hb.trans hbB) he
  have hm := block_upper_G_ceil (t := t) hdm hb (hbB.trans (le_add_of_nonneg_right he))
    (fun i hi hi' => hstep i hi (hi'.trans hmM))
  have hfactor : 0 ≤ 1 + (B + ε) / ((m : ℝ)+1) := by positivity
  have hG := (G_mono (Nat.le_succ_of_le hdm) hmM hBe).trans (G_le_exp d M hBe)
  calc
    (auxSize t β ε m : ℝ) ≤ (1 + (B + ε) / ((m : ℝ)+1)) * (t m : ℝ) := by
      have hf := Nat.floor_le (show 0 ≤ (β + ε) * (t m : ℝ) / ((m : ℝ)+1) by positivity)
      rw [auxSize, Nat.cast_add, add_mul 1, one_mul, div_mul_eq_mul_div]
      exact add_le_add_right (hf.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add_left hbB ε) (by positivity)) (by positivity))) _
    _ ≤ (1 + (B + ε) / ((m : ℝ)+1)) *
        (G d m (B + ε) * ((t d : ℝ) + ((m - d : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hm hfactor
    _ = G d (m+1) (B + ε) * ((t d : ℝ) + ((m - d : ℕ) : ℝ)) := by
      rw [G_succ hdm]
      ring
    _ ≤ _ := mul_le_mul hG (add_le_add_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hmM.le d)) _) (by positivity) (Real.exp_pos _).le

end

open Six.BlockNext Six.BlockCap

/-- The real multiplier from the harmonic upper bound. -/
def factor (i : Fin 4) : ℝ := Real.exp ((B i + 0.000003) * H (d i) (M i))

/-- The first threshold covers the floor/ceiling difference. The second
absorbs the additive error accumulated in all the preceding powers. -/
def rowCutoff (i : Fin 4) : ℕ :=
  ⌊max ((M i : ℝ) / 0.000003)
    (factor i * ((M i - d i : ℕ) : ℝ) / (nu i - factor i))⌋₊ + 1

def cutoff : ℕ := Finset.univ.sup rowCutoff

/-- A single threshold works for every block and every intermediate power,
including the fourth row extended through exponent 0.125. -/
theorem aux_bounds (i : Fin 4) {t : ℕ → ℕ} {β : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B i)
    (ht : cutoff ≤ t (d i))
    (hstep : ∀ j, d i ≤ j → j < M i →
      t (j+1) = ⌈(1 + β / ((j : ℝ)+1)) * (t j : ℝ)⌉₊)
    {m : ℕ} (hdm : d i ≤ m) (hmM : m < M i) :
    t (m+1) ≤ auxSize t β 0.000003 m ∧
    (auxSize t β 0.000003 m : ℝ) < nu i * (t (d i) : ℝ) := by
  have hi : rowCutoff i ≤ cutoff := Finset.le_sup (Finset.mem_univ i)
  have hcut : max ((M i : ℝ) / 0.000003)
      (factor i * ((M i - d i : ℕ) : ℝ) / (nu i - factor i)) < (t (d i) : ℝ) := by
    apply lt_of_lt_of_le _ (Nat.cast_le (α := ℝ) |>.mpr (hi.trans ht))
    rw [rowCutoff, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hcut
  constructor
  · have hdm' := block_mono_ceil (t := t) hdm hb (fun j hj hj' => hstep j hj (hj'.trans hmM))
    have hm : (m : ℝ) + 1 ≤ (M i : ℝ) := by exact_mod_cast hmM
    apply aux_covers _ (hstep m hdm hmM)
    calc
      (m : ℝ) + 1 ≤ M i := hm
      _ ≤ (t (d i) : ℝ) * 0.000003 := ((div_lt_iff₀ (by norm_num)).mp h₁).le
      _ = 0.000003 * (t (d i) : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdm') (by norm_num)
  · have hpos : 0 < nu i - factor i := sub_pos.mpr (auxiliary_cap i)
    have hroom := (div_lt_iff₀ hpos).mp h₂
    refine lt_of_le_of_lt (aux_le_exp hdm hmM hb hbB (by norm_num : (0 : ℝ) ≤ 0.000003) hstep) ?_
    change factor i * _ < _
    linarith only [hroom]

end
end Six.BlockAux
