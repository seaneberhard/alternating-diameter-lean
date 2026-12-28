import Six.BlockPrice

/-!
# Cost at the chosen radius

The grid price and the actual rounded recursion imply the coefficient in
paper.tex, lines 2820–2833. The only loss is from the uncompleted powers
of the initial block and is bounded by 131072 divided by the final tuple size.
-/

namespace Six.BlockEntropy
open Real Six.BlockNext Six.BlockGrid Six.BlockRound Six.BlockRatio

private theorem combine {s v r y W X S' A E L T : ℝ}
    (hs : 0 < s) (hv : 0 < v) (hS : 0 < S') (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hW' : W ≤ 1)
    (he : 0 ≤ E) (he' : E ≤ L) (hry : r / s ≤ 1.015 * y)
    (hprice : 0.447 * (1.015 * y / 3.05) ^ A ≤ W * X * S' ^ A)
    (hratio : X * (S' * s / v) ^ A - E ≤ T) :
    0.447 * (r / (3.05 * v)) ^ A - L ≤ W * T := by
  have hrv : r / (3.05*v) ≤ (1.015*y/3.05) * (s/v) := by
    have h := (div_le_iff₀ hs).mp hry
    calc
      r / (3.05*v) ≤ (1.015*y*s) / (3.05*v) :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hy : 0 ≤ 1.015*y/3.05 :=
    div_nonneg ((div_nonneg hr hs.le).trans hry) (by norm_num)
  calc
    0.447 * (r / (3.05*v)) ^ A - L
        ≤ 0.447 * ((1.015*y/3.05) * (s/v)) ^ A - L :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hrv hA) (by norm_num)) le_rfl
    _ = 0.447 * (1.015*y/3.05) ^ A * (s/v) ^ A - L := by
      rw [Real.mul_rpow hy (by positivity), mul_assoc]
    _ ≤ W * X * S' ^ A * (s/v) ^ A - W*E :=
      sub_le_sub (mul_le_mul_of_nonneg_right hprice (by positivity))
        ((mul_le_of_le_one_left he hW').trans he')
    _ = W * (X * (S' * s / v) ^ A - E) := by
      rw [mul_div_assoc, Real.mul_rpow hS.le (by positivity)]
      ring
    _ ≤ W * T := mul_le_mul_of_nonneg_left hratio hW

private theorem probability_bounds (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) :
    0 ≤ 0.49999 * (1 - 1 / P i y) ∧ 0.49999 * (1 - 1 / P i y) ≤ 1 := by
  have hp : 1 ≤ P i y := le_trans (by norm_num) (P_lower i hy)
  have hq := div_le_self zero_le_one hp
  have hq' : 0 ≤ 1 / P i y := div_nonneg zero_le_one (zero_le_one.trans hp)
  constructor <;> linarith only [hq, hq']

theorem entropy_ratio_of_grid {i j q : Fin 4} {s v r y : ℝ} {N : ℕ} {t : ℕ → ℕ} {β : ℝ}
    (hs : 0 < s) (hy : 4 ≤ y) (hys : y ≤ r / s) (hry : r / s < 1.015 * y)
    (hb : 0 ≤ β) (hbB : β ≤ B i) (ht : minimumSize ≤ t (d i)) (hN : 0 < N)
    (hstep : ∀ w, d i ≤ w → w < M i →
      t (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (t w : ℝ)⌉₊)
    (h : Tail j (scale i q * s) (t (M i)) v N)
    (hgrid : 0.447 * (1.015 * y / 3.05) ^ a j <
        0.49999 * (1 - 1 / P i y) *
          (G (d i) (2 * trials i y) (B i) / G (d i) (M i) (B i)) * scale i q ^ a j) :
    0.447 * (r / (3.05 * v)) ^ a j - 131072 / (N : ℝ) ≤
      0.49999 * (1 - 1 / P i y) * ((t (2 * trials i y) : ℝ) / (N : ℝ)) := by
  have hs' := mul_pos (scale_pos i q) hs
  have h0 := ht.trans (block_mono_ceil (d_lt_M i).le hb hstep)
  have hv := (cumulative hs' h0 h).2.1
  have hr : 0 ≤ r := by
    have hr' := (le_div_iff₀ hs).mp (hy.trans hys)
    exact le_trans (by positivity) hr'
  obtain ⟨hdk, hkM⟩ := trials_range i y
  have hratio := tuple_ratio hs' hb hbB ht hN hstep hdk hkM h
  obtain ⟨hp, hp'⟩ := probability_bounds i hy
  have herr : ((M i - 2 * trials i y : ℕ) : ℝ) ≤ 131072 := by
    exact_mod_cast (Nat.sub_le (M i) (2 * trials i y)).trans (M_le i)
  exact combine hs hv (scale_pos i q) hr (a_nonneg j) hp hp' (by positivity)
    (div_le_div_of_nonneg_right herr (by positivity)) hry.le hgrid.le hratio


/-- A sequence of blocks through a fixed final index `J`. All tuple sizes
are generated from the preceding block's final power. -/
structure Chain (J : ℕ) (row : ℕ → Fin 4) (s β : ℕ → ℝ) (t : ℕ → ℕ → ℕ) : Prop where
  radius_pos : 0 < s 0
  start : minimumSize ≤ t 0 (d (row 0))
  row_le : ∀ k, k < J → row k ≤ row J
  radius_step : ∀ k, k < J → s (k+1) = scale (row k) (row (k+1)) * s k
  rate : ∀ k, k < J → 0 ≤ β k ∧ β k ≤ B (row k)
  power : ∀ k, k < J → ∀ w, d (row k) ≤ w → w < M (row k) →
    t k (w+1) = ⌈(1 + β k / ((w : ℝ)+1)) * (t k w : ℝ)⌉₊
  join : ∀ k, k < J → t (k+1) (d (row (k+1))) = t k (M (row k))

variable {J : ℕ} {row : ℕ → Fin 4} {s β : ℕ → ℝ} {t : ℕ → ℕ → ℕ}

theorem Chain.bounds (c : Chain J row s β t) (k : ℕ) (hk : k ≤ J) :
    0 < s k ∧ minimumSize ≤ t k (d (row k)) := by
  induction k with
  | zero => exact ⟨c.radius_pos, c.start⟩
  | succ k ih =>
    obtain ⟨hs, ht⟩ := ih (Nat.le_of_succ_le hk)
    rw [c.radius_step k hk, c.join k hk]
    exact ⟨mul_pos (scale_pos _ _) hs, ht.trans
      (block_mono_ceil (d_lt_M _).le (c.rate k hk).1 (c.power k hk))⟩

theorem Chain.tail (c : Chain J row s β t) {b : ℕ} (hb : b < J) :
    Tail (row J) (scale (row b) (row (b+1)) * s b) (t b (M (row b)))
      (s J) (t J (d (row J))) := by
  suffices ∀ k, b + 1 ≤ k → k ≤ J →
      Tail (row J) (scale (row b) (row (b+1)) * s b) (t b (M (row b)))
        (s k) (t k (d (row k))) from this J hb le_rfl
  intro k hbk
  induction hbk with
  | refl =>
    intro _
    rw [c.radius_step b hb, c.join b hb]
    exact .start
  | @step k _ ih =>
    intro hk
    rw [c.radius_step k hk, c.join k hk]
    exact .more (c.row_le k hk) (row (k+1)) (u := t k) (ih (Nat.le_of_succ_le hk))
      (c.rate k hk).1 (c.rate k hk).2 (c.power k hk)

theorem minimumSize_pos : 0 < minimumSize := by
  have h : BlockAux.rowCutoff 0 ≤ BlockAux.cutoff :=
    Finset.le_sup (Finset.mem_univ (0 : Fin 4))
  exact lt_of_lt_of_le (Nat.succ_pos _) (h.trans (le_max_left _ _))


theorem Chain.levels (c : Chain J row s β t) {b k : ℕ}
    (hb : b < J) (hd : d (row b) ≤ k) (hm : k ≤ M (row b)) :
    1 ≤ t b k ∧ t b k ≤ t J (d (row J)) := by
  obtain ⟨hs, ht⟩ := c.bounds b hb.le
  have h0 := block_mono_ceil (t := t b) hd (c.rate b hb).1
    (fun w hw hw' => c.power b hb w hw (hw'.trans_le hm))
  have h1 := block_mono_ceil (t := t b) hm (c.rate b hb).1
    (fun w hw hw' => c.power b hb w (hd.trans hw) hw')
  have h2 := (cumulative (mul_pos (scale_pos _ _) hs) (ht.trans (h0.trans h1)) (c.tail hb)).1
  exact ⟨minimumSize_pos.trans_le (ht.trans h0), h1.trans h2⟩

/-- The mesh choice alone converts the block's mean square displacement
estimate into the form used for the 36 independent draws. -/
theorem moment_scale {i : Fin 4} {s r y : ℝ} (hs : 0 < s) (hy : 4 ≤ y)
    (hys : y ≤ r / s) (m : ℕ) :
    ((m:ℝ)+1) * (trials i y : ℝ) / (d i : ℝ) * s ^ 2 ≤
      ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y^2)) * r ^ 2 := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hy' : 0 < y := by linarith
  have hr := (le_div_iff₀ hs).mp hys
  have hsqr := pow_le_pow_left₀ (mul_pos hy' hs).le hr 2
  apply le_trans _ (mul_le_mul_of_nonneg_left hsqr (by positivity :
    0 ≤ ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y^2))))
  exact le_of_eq (by field_simp)


/-- Finite entropy price with the exact cap, mesh, partial block and tail
of the paper. Here `s` is the radius of the chosen earlier block and `v`
is the final block radius. -/
theorem entropy_ratio {i j q : Fin 4} {s v r y : ℝ} {N : ℕ} {t : ℕ → ℕ} {β : ℝ}
    (hij : i ≤ j) (hs : 0 < s) (hy : 4 ≤ y) (hys : y ≤ r / s)
    (hry : r / s < 1.015 * y) (hr : r / s < 4 * scale i q)
    (hb : 0 ≤ β) (hbB : β ≤ B i) (ht : minimumSize ≤ t (d i)) (hN : 0 < N)
    (hstep : ∀ w, d i ≤ w → w < M i →
      t (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (t w : ℝ)⌉₊)
    (h : Tail j (scale i q * s) (t (M i)) v N) :
    0.447 * (r / (3.05 * v)) ^ a j - 131072 / (N : ℝ) ≤
      0.49999 * (1 - 1 / P i y) * ((t (2 * trials i y) : ℝ) / (N : ℝ)) :=
  entropy_ratio_of_grid hs hy hys hry hb hbB ht hN hstep h
    (BlockPrice.grid hij hy (S_le_scale i q) (hys.trans hr.le))

/-- The construction chooses the grid point and block index. The selected
level lies between one and the current level. -/
theorem entropy_window (c : Chain J row s β t) (hj : 200 ≤ J) {r : ℝ}
    (hr : Real.exp (-100) * BlockGrid.radius (s J) (row J) ≤ r)
    (hr' : r ≤ BlockGrid.radius (s J) (row J)) :
    ∃ b h : ℕ, J - 200 ≤ b ∧ b < J ∧ h < 280 ∧
      4 ≤ mesh h ∧ mesh h ≤ r / s b ∧ r / s b < 1.015 * mesh h ∧
      1 ≤ t b (2 * trials (row b) (mesh h)) ∧
      t b (2 * trials (row b) (mesh h)) ≤ t J (d (row J)) ∧
      0.447 * (r / (3.05 * s J)) ^ a (row J) - 131072 / (t J (d (row J)) : ℝ) ≤
        0.49999 * (1 - 1 / P (row b) (mesh h)) *
          ((t b (2 * trials (row b) (mesh h)) : ℝ) / (t J (d (row J)) : ℝ)) := by
  obtain ⟨b, hb₀, hb, _, hlow, hhigh⟩ :=
    latest hj (fun k hk => (c.bounds k hk).1) c.radius_step hr hr'
  obtain ⟨h, hh, hy, hy'⟩ := mesh_exists hlow
    (hhigh.trans_le (mul_le_mul_of_nonneg_left (scale_bounds _ _).2 (by norm_num)))
  obtain ⟨hk, hk'⟩ := trials_range (row b) (mesh h)
  obtain ⟨ht₀, ht₁⟩ := c.levels hb hk hk'
  obtain ⟨hs, ht⟩ := c.bounds b hb.le
  obtain ⟨hβ, hB⟩ := c.rate b hb
  have hN := minimumSize_pos.trans_le (c.bounds J le_rfl).2
  exact ⟨b, h, hb₀, hb, hh, mesh_ge h, hy, hy', ht₀, ht₁,
    entropy_ratio (c.row_le b hb) hs (mesh_ge h) hy hy' hhigh hβ hB ht hN
      (c.power b hb) (c.tail hb)⟩

end Six.BlockEntropy
