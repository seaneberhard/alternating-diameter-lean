import EdgeMain
/-! Keep the opening law available and ask for n to the power
minus k as the relative error at later levels. -/
noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n k : ℕ} {S : Finset (A n)} {r s : ℝ}

def softError (n k : ℕ) : ℝ := ((n:ℝ)^k)⁻¹

lemma soft_small (hn : 100 ≤ n) (hk : 1 ≤ k) : softError n k ≤ 1/100 := by
  have b : (100:ℝ) ≤ n := by exact_mod_cast hn
  rw [one_div]
  exact inv_anti₀ (by norm_num) (b.trans (le_self_pow₀ (by linarith) (by omega)))

lemma soft_lt (hk : 1 ≤ k) (hn : 2 ≤ n) : softError n k < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Nat.one_lt_cast.mpr hn) (by omega))

/-- We use only levels at which there are two spare labels. -/
def SoftLevel (S : Finset (A n)) (r : ℝ) (k : ℕ) : Prop :=
  k+2 ≤ n ∧ ∃ μ : Law (ball S r), μ.Mixes (Tuples n k) (softError n k)

lemma SoftLevel.radius (h : SoftLevel S r k) (hrs : r ≤ s) : SoftLevel S s k := by
  obtain ⟨hk,μ,hμ⟩ := h
  exact ⟨hk,_,hμ.enlarge (ball_mono hrs)⟩

lemma SoftLevel.card (h : SoftLevel S r k) : n.descFactorial k ≤ (ball S r).card := by
  by_cases hk : 1 ≤ k
  · obtain ⟨hn,μ,hμ⟩ := h
    rw [←tuple_card]
    exact hμ.card (soft_lt hk (by omega)) (Fin.castLEEmb (by omega))
  rw [show k = 0 by omega, Nat.descFactorial_zero]
  exact Finset.card_pos.mpr ⟨1,one_ball _ _⟩

lemma SoftLevel.size (h : SoftLevel S r k) : (k:ℝ) ≤ volume S r := by
  have hk := h.1
  have hcard : (3:ℝ)^k ≤ (ball S r).card := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 3 ≤ n+1-k) k).trans
      ((Nat.pow_sub_le_descFactorial n k).trans h.card)
  have ht := Real.log_le_log (by positivity) hcard
  rw [Real.log_pow] at ht
  exact (le_mul_of_one_le_right (Nat.cast_nonneg k) log_three).trans ht


lemma Level.soft (h : Level S r k) : SoftLevel S r k := by
  obtain ⟨hk,μ,hμ⟩ := h
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  exact ⟨hk,μ,hμ.weaken (inv_anti₀ (pow_pos (zero_lt_one.trans_le one) _)
    (pow_le_pow_right₀ one (show k ≤ 10*k by omega)))⟩

end Babai.Alt
end
