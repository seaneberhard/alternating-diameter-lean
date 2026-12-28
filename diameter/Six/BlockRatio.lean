import Six.BlockCap
import Six.BlockAux
import Six.BlockStep

/-!
The tuple ratio at paper.tex 2810–2832, with the cumulative rounding loss
made explicit. A fixed lower threshold on the initial tuple size absorbs
the ceilings in every full intervening block.
-/

namespace Six.BlockRatio

noncomputable section
open Real BlockNext BlockRound BlockCap

def threshold (i : Fin 4) : ℕ :=
  ⌈G (d i) (M i) (B i) * ((M i - d i : ℕ) : ℝ) /
      (S i ^ a i - G (d i) (M i) (B i))⌉₊

def minimumSize := max BlockAux.cutoff (Finset.univ.sup threshold)

theorem S_one_le (i : Fin 4) : 1 ≤ S i := by fin_cases i <;> norm_num [S]

theorem a_nonneg (i : Fin 4) : 0 ≤ a i := by fin_cases i <;> norm_num [a]

theorem a_mono {i j : Fin 4} (h : i ≤ j) : a i ≤ a j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num [a]

theorem S_le_scale (i j : Fin 4) : S i ≤ scale i j := by
  unfold scale
  split
  · exact le_rfl
  · linarith only [S_pos i]

/-- Cost of one whole block measured using the exponent of any later row. -/
theorem full {i j : Fin 4} (hij : i ≤ j) (q : Fin 4)
    {t : ℕ → ℕ} {β : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B i)
    (ht : minimumSize ≤ t (d i))
    (hstep : ∀ u, d i ≤ u → u < M i →
      t (u+1) = ⌈(1 + β / ((u : ℝ)+1)) * (t u : ℝ)⌉₊) :
    (t (M i) : ℝ) ≤ scale i q ^ a j * (t (d i) : ℝ) := by
  have h0 : threshold i ≤ t (d i) :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ i)).trans ((le_max_right _ _).trans ht)
  have hc := (div_le_iff₀ (sub_pos.mpr (G_lt i))).mp
    ((Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr h0))
  apply (block_upper_G_ceil (d_lt_M i).le hb hbB hstep).trans
  calc
    _ ≤ S i ^ a i * (t (d i) : ℝ) := by linarith only [hc]
    _ ≤ _ := by
      have he := Real.rpow_le_rpow_of_exponent_le (S_one_le i) (a_mono hij)
      have hs := Real.rpow_le_rpow (S_pos i).le (S_le_scale i q) (a_nonneg j)
      exact mul_le_mul_of_nonneg_right (he.trans hs) (Nat.cast_nonneg _)

/-- A chain of complete blocks following the initial test, ending in row j. -/
inductive Tail (j : Fin 4) (s : ℝ) (n : ℕ) : ℝ → ℕ → Prop where
  | start : Tail j s n s n
  | more {i : Fin 4} (hi : i ≤ j) (q : Fin 4) {v : ℝ} {u : ℕ → ℕ}
      (past : Tail j s n v (u (d i))) {β : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B i)
      (hstep : ∀ w, d i ≤ w → w < M i →
        u (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (u w : ℝ)⌉₊) :
      Tail j s n (scale i q * v) (u (M i))

theorem cumulative {j : Fin 4} {s v : ℝ} {n m : ℕ}
    (hs : 0 < s) (hn : minimumSize ≤ n) (h : Tail j s n v m) :
    n ≤ m ∧ 0 < v ∧ (m : ℝ) * (s / v) ^ a j ≤ (n : ℝ) := by
  induction h with
  | start => exact ⟨le_rfl, hs, by simp [div_self hs.ne']⟩
  | @more i hi q v u past β hb hbB hstep ih =>
    obtain ⟨hn', hv, hr⟩ := ih
    have hph := scale_pos i q
    refine ⟨hn'.trans (block_mono_ceil (d_lt_M i).le hb hstep), mul_pos hph hv, ?_⟩
    calc
      _ ≤ (scale i q ^ a j * (u (d i) : ℝ)) * (s / (scale i q * v)) ^ a j :=
        mul_le_mul_of_nonneg_right (full hi q hb hbB (hn.trans hn') hstep) (by positivity)
      _ = (u (d i) : ℝ) * (s / v) ^ a j := by
        rw [mul_comm (scale i q ^ a j), mul_assoc, ← Real.mul_rpow hph.le (by positivity)]
        congr 2
        field_simp
      _ ≤ _ := hr

theorem tuple_ratio {i j : Fin 4} {s v : ℝ} {N k : ℕ} {t : ℕ → ℕ}
    {β : ℝ} (hs : 0 < s) (hb : 0 ≤ β) (hbB : β ≤ B i)
    (ht : minimumSize ≤ t (d i)) (hN : 0 < N)
    (hstep : ∀ w, d i ≤ w → w < M i →
      t (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (t w : ℝ)⌉₊)
    (hdk : d i ≤ k) (hkM : k ≤ M i)
    (h : Tail j s (t (M i)) v N) :
    G (d i) k (B i) / G (d i) (M i) (B i) * (s / v) ^ a j -
      ((M i - k : ℕ) : ℝ) / (N : ℝ) ≤ (t k : ℝ) / (N : ℝ) := by
  have hn := ht.trans (block_mono_ceil (d_lt_M i).le hb hstep)
  have htail := (cumulative hs hn h).2.2
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hg := zero_lt_one.trans_le (G_one_le (d i) (M i) (B_pos i).le)
  have hk := zero_lt_one.trans_le (G_one_le (d i) k (B_pos i).le)
  have hm := block_upper_G_ceil hkM hb hbB (t := t)
    (fun w hw hw' => hstep w (hdk.trans hw) hw')
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn', mul_assoc, mul_comm ((s / v) ^ a j)]
  apply (mul_le_mul_of_nonneg_left htail (div_pos hk hg).le).trans
  apply (mul_le_mul_of_nonneg_left hm (div_pos hk hg).le).trans
  rw [G_split hdk hkM]
  have hg' := zero_lt_one.trans_le (G_one_le k (M i) (B_pos i).le)
  exact le_of_eq (by field_simp)

end
end Six.BlockRatio
