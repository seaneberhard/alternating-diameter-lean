import Six.Obstruction

/-!
# Trimming a law on triples

Paper.tex lines 1706–1712, 2094 and 3228. Redirect the exceptional mass to
the identity. This preserves the law's total mass without a normalising factor.
The second moment controls the change in each matrix entry separately.
-/

noncomputable section
namespace Six.TraceMoveTrim

open Babai.Alt TraceFinal

variable {n k : ℕ}

def redirect (V : Law (A n)) (f : A n → A n) (S : Finset (A n)) (hf : ∀ g, f g ∈ S) :
    Babai.Law S where
  mean := {
    toFun := fun φ => V.ex fun g => φ (f g)
    map_add' := fun φ ψ => V.ex_add (fun g => φ (f g)) (fun g => ψ (f g))
    map_smul' := fun c φ => V.ex_const_mul c (fun g => φ (f g)) }
  cap _ _ h := V.ex_le_const (fun g => h _ (hf g))

private theorem error_bound {m : ℝ} (hn : 6 ≤ n) (hm : 0 < m) (hc : m ≤ (n : ℝ) ^ 3) :
    4 / (n : ℝ) ^ 5 + (1 / (n : ℝ) ^ 2) * m⁻¹ ≤ (1 / (n : ℝ)) * m⁻¹ := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  apply (mul_le_mul_iff_left₀ hm).mp
  rw [add_mul, mul_assoc _ m⁻¹ m, mul_assoc _ m⁻¹ m, inv_mul_cancel₀ hm.ne', mul_one, mul_one]
  calc
    _ ≤ 4 / (n : ℝ) ^ 5 * (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hc (by positivity)) _
    _ ≤ _ := by field_simp; linarith

/-- Replacement by the identity changes each event probability by at most 4/n^5. -/
theorem change_le (hn : 6 ≤ n) (V : Law (A n)) (z : OnAlt.Vector n k)
    (hE : OnAlt.Energy z V ≤ 4) (φ : A n → ℝ) (hφ : ∀ g, φ g ∈ Set.Icc (0 : ℝ) 1) :
    |V.ex (fun g => φ (if D z g ≤ (n : ℝ) ^ (2.58 : ℝ) then g else 1)) - V.ex φ|
      ≤ 4 / (n : ℝ) ^ 5 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow : (n : ℝ) ^ 5 ≤ ((n : ℝ) ^ (2.58 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hE' : V.ex (fun g => D z g ^ 2) ≤ 4 := by
    rw [V.ex_eq_sum_mass]
    rwa [OnAlt.Energy, energy_eq] at hE
  rw [← V.ex_sub]
  refine (V.abs_ex_le _).trans ?_
  calc
    _ ≤ V.ex (fun g => D z g ^ 2 / (n : ℝ) ^ 5) := by
      apply V.ex_mono
      intro g
      split
      · rw [sub_self, abs_zero]
        positivity
      · rename_i h
        have hbig := hpow.trans (pow_le_pow_left₀ (by positivity) (not_le.mp h).le 2)
        apply le_trans _ ((one_le_div (by positivity)).mpr hbig)
        have hg := hφ g
        have he := hφ 1
        rw [abs_le]
        constructor <;> linarith [hg.1, hg.2, he.1, he.2]
    _ ≤ _ := by rw [V.ex_div_const]; exact div_le_div_of_nonneg_right hE' (by positivity)

theorem trim (hn : 6 ≤ n) (V : Law (A n)) (z : OnAlt.Vector n k) (hE : OnAlt.Energy z V ≤ 4)
    (hflat : ∀ x y : Tuples n 3, |V.ex (fun g => if g • x = y then (1 : ℝ) else 0) -
      (Fintype.card (Tuples n 3) : ℝ)⁻¹| ≤
      (1 / (n : ℝ) ^ 2) * (Fintype.card (Tuples n 3) : ℝ)⁻¹)
    (S : Finset (A n)) (hS : ∀ g, D z g ≤ (n : ℝ) ^ (2.58 : ℝ) → g ∈ S) :
    ∃ μ : Babai.Law S, μ.Mixes (Tuples n 3) (1 / (n : ℝ)) := by
  let f : A n → A n := fun g => if D z g ≤ (n : ℝ) ^ (2.58 : ℝ) then g else 1
  have hf (g : A n) : f g ∈ S := by
    unfold f
    split
    · exact hS _ ‹_›
    · apply hS
      rw [show D z 1 = 0 by simp [D]]
      positivity
  refine ⟨redirect V f S hf, Babai.Law.mixes_iff.mpr ?_⟩
  intro x y
  let φ : A n → ℝ := fun g => if g • x = y then 1 else 0
  have hφ (g : A n) : φ g ∈ Set.Icc (0 : ℝ) 1 := by
    unfold φ
    split <;> simp
  let m := (Fintype.card (Tuples n 3) : ℝ)
  have hm : 0 < m := by
    let _ : Nonempty (Tuples n 3) := ⟨x⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hc : m ≤ (n : ℝ) ^ 3 := by
    unfold m
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n 3
  change |V.ex (fun g => φ (f g)) - m⁻¹| ≤ _
  exact (abs_sub_le _ (V.ex φ) _).trans
    ((add_le_add (change_le hn V z hE φ hφ) (hflat x y)).trans (error_bound hn hm hc))

end Six.TraceMoveTrim
