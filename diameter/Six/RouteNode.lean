import Six.RouteSupply

/-!
# Finite-law construction at a routing split

See paper.tex 2399–2417, 2634–2636. A single side is conditioned on having
no bad suffix letters at small nodes. At large nodes we retain the original
law and use a fixed pool of replacements. The two sides can then be paired
arbitrarily, including via the diagonal.
-/
namespace Six.RouteNode
open Finset RouteSplit RouteLaw RouteLoss

noncomputable section
variable {I J L M Ω : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype M]

/-- Conditional law on zero loss. We keep the original sample type and give
zero weight to the excluded outcomes. -/
theorem condition_zero (p : Law I) (x : I → ℕ) {ε : ℝ} (he : ε < 1)
    (h : p.mean (fun i => (x i : ℝ)) ≤ ε) :
    ∃ q : Law I, (∀ i, q.mass i ≤ (1 - ε)⁻¹ * p.mass i) ∧
      (∀ i, 0 < q.mass i → x i = 0) ∧ q.mean (fun i => (x i : ℝ)) = 0 := by
  let r i := if x i = 0 then p.mass i else 0
  let s := ∑ i, r i
  have hr (i : I) : 0 ≤ r i := by
    unfold r
    split
    · exact p.nn i
    · exact le_rfl
  have hs : 1 - ε ≤ s := by
    have h' : 1 ≤ s + p.mean (fun i => (x i : ℝ)) := by
      rw [← p.total]
      unfold s Law.mean
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      unfold r
      split
      · exact le_add_of_nonneg_right (mul_nonneg (p.nn i) (Nat.cast_nonneg _))
      · rename_i hx
        rw [zero_add]
        exact le_mul_of_one_le_right (p.nn i) (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hx))
    linarith
  have ha := sub_pos.mpr he
  have hs0 := ha.trans_le hs
  let q : Law I := {
    mass := fun i => s⁻¹ * r i
    nn := fun i => mul_nonneg (inv_nonneg.mpr hs0.le) (hr i)
    total := by rw [← mul_sum]; exact inv_mul_cancel₀ hs0.ne'
  }
  have hq (i : I) (hi : x i ≠ 0) : q.mass i = 0 := by simp [q, r, hi]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    exact mul_le_mul (by simpa using one_div_le_one_div_of_le ha hs)
      (by unfold r; split; exact le_rfl; exact p.nn i) (hr i) (by positivity)
  · intro i hi
    by_contra hx
    exact hi.ne' (hq i hx)
  · apply sum_eq_zero
    intro i _
    by_cases hx : x i = 0
    · simp [hx]
    · simp [hq i hx]

variable [DecidableEq Ω]

/-- The local mistake allowance for one side. At most two sides are charged. -/
def allowance (b c η t : ℝ) := (56 * t^4 * η^2) * (b+c)^2 / 2

/-- Patch every suffix by the same rule, retaining the original law on a
large split. A small split incurs no errors in any positive-mass outcome. -/
theorem prepare_side [Fintype Ω] (p : Law I) (x : I → J ↪ Ω) (U B : Finset Ω)
    {b t η K cap : ℝ} (hb : 1 ≤ b) (ht : 6 ≤ t) (hη : 0 ≤ η) (hK : K ≤ 2)
    (hB : B ⊆ U) (hpool : 2 * Fintype.card J ≤ B.card)
    (hmiss : cap * Uᶜ.card ≤ 4 * η)
    (hspare : ∀ j, p.Diffuse (fun i => x i j) cap (K * (2*η + 10*(b-1)*η^2))) :
    ∃ (q : Law I) (y : I → J ↪ Ω),
      (∀ i, q.mass i ≤ (1 - 1/t^2)⁻¹ * p.mass i) ∧
      (∀ i j, y i j ∈ U) ∧
      (∀ i j, x i j ∈ U → y i j = x i j) ∧
      (∀ i v, v ∉ B → (∀ j, v ≠ x i j) → ∀ j, v ≠ y i j) ∧
      ((b + Fintype.card J) * η * t^4 ≤ 1 → ∀ i, 0 < q.mass i → x i = y i) ∧
      (1 < (b + Fintype.card J) * η * t^4 → q = p) ∧
      q.mean (fun i => (mistakes (x i) (y i) : ℝ)) ≤ allowance b (Fintype.card J) η t := by
  classical
  choose y hy using fun i => patch_suffix (x i) U B hB hpool
  let m i := mistakes (x i) (y i)
  have he : p.mean (fun i => (m i : ℝ)) ≤ bad b (Fintype.card J) η K := by
    have ha := p.expected_bad (fun i => x i) U hspare
    refine le_trans ?_ (ha.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hmiss _) (Nat.cast_nonneg (Fintype.card J))))
    apply p.mono
    intro i
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hj).2 ((hy i).2.1 j h).symm⟩
  have ht2 : 1 < t^2 := by nlinarith
  have ht' : 1/t^2 < 1 := (div_lt_one (by positivity)).mpr ht2
  by_cases h : (b + Fintype.card J) * η * t^4 ≤ 1
  · have hsmall := small_split hb (Nat.cast_nonneg _) hη hK ht h
    obtain ⟨q,hq,hzero,hm⟩ := condition_zero p m ht' (he.trans hsmall.le)
    refine ⟨q, y, hq, fun i => (hy i).1, fun i => (hy i).2.1,
      fun i => (hy i).2.2.2, ?_, fun h' => (h'.not_ge h).elim, ?_⟩
    · intro _ i hi
      have hempty := card_eq_zero.mp (hzero i hi)
      ext j
      by_contra hne
      have hj : j ∈ univ.filter (fun j => x i j ≠ y i j) :=
        mem_filter.mpr ⟨mem_univ _, hne⟩
      rw [hempty] at hj
      exact notMem_empty _ hj
    · change q.mean (fun i => (m i : ℝ)) ≤ _
      rw [hm]
      unfold allowance
      positivity
  · refine ⟨p, y, ?_, fun i => (hy i).1, fun i => (hy i).2.1,
      fun i => (hy i).2.2.2, fun h' => (h h').elim, fun _ => rfl, ?_⟩
    · intro i
      apply le_mul_of_one_le_left (p.nn i)
      rw [← one_div]
      exact (one_le_div (sub_pos.mpr ht')).mpr (sub_le_self _ (by positivity))
    · apply le_trans he
      have hl := large_split hb (Nat.cast_nonneg _) hη hK (show 1 ≤ t by linarith) (le_of_not_ge h)
      unfold allowance
      linarith only [hl]

/-- Lift pointwise bounds through a conditional choice. -/
theorem joint_bound (p : Law I) (q : I → Law J) (a : I → ℝ) (b : I → J → ℝ)
    (f : I × J → ℝ) {A B : ℝ} (h : ∀ i j, f (i,j) ≤ a i + b i j)
    (ha : p.mean a ≤ A) (hb : ∀ i, (q i).mean (b i) ≤ B) :
    (p.joint q).mean f ≤ A + B := by
  rw [Law.tower]
  refine le_trans (b := p.mean (fun i => a i + B)) (p.mono ?_) ?_
  · intro i
    refine le_trans ((q i).mono (h i)) ?_
    rw [Law.add, Law.const]
    exact add_le_add le_rfl (hb i)
  · rw [Law.add, Law.const]
    exact add_le_add ha le_rfl

/-- Parent bounds for the two cases in which the left child contributes
two errors. The first marginal may be paired with an arbitrary second marginal. -/
theorem split_expected (p : Law I) (q : I → Law J)
    (x y : L ⊕ M → Ω) (pin : L → Ω)
    (u w : I → Equiv.Perm Ω) (v : I → J → Equiv.Perm Ω)
    (x' y' : I → M → Ω) {P Q R Z : ℝ}
    (fix : ∀ i j l, v i j (pin l) = pin l)
    (hp : p.mean (fun i => (mistakes (u i ∘ x ∘ Sum.inl) pin : ℝ)) ≤ P)
    (hq : p.mean (fun i => (mistakes (w i ∘ y ∘ Sum.inl) pin : ℝ)) ≤ Q)
    (hx : p.mean (fun i => (mistakes (u i ∘ x ∘ Sum.inr) (x' i) : ℝ)) ≤ Z / 2)
    (hy : p.mean (fun i => (mistakes (w i ∘ y ∘ Sum.inr) (y' i) : ℝ)) ≤ Z / 2)
    (hr : ∀ i, (q i).mean (fun j => (mistakes (v i j ∘ x' i) (y' i) : ℝ)) ≤ R) :
    (p.joint q).mean (fun ij =>
      (mistakes (glue (u ij.1) (w ij.1) (v ij.1 ij.2) ∘ x) y : ℝ)) ≤
      P + Q + R + Z := by
  rw [add_right_comm (P + Q) R Z]
  refine joint_bound p q (fun i =>
    ((mistakes (u i ∘ x ∘ Sum.inl) pin : ℝ) + mistakes (w i ∘ y ∘ Sum.inl) pin) +
    ((mistakes (u i ∘ x ∘ Sum.inr) (x' i) : ℝ) + mistakes (w i ∘ y ∘ Sum.inr) (y' i)))
    _ _ ?_ ?_ hr
  · intro i j
    have h := Nat.cast_le (α := ℝ) |>.mpr
      (split_cost (u i) (w i) (v i j) x y pin (x' i) (y' i) (fix i j))
    simp only [Nat.cast_add] at h
    dsimp
    linarith only [h]
  · rw [Law.add, Law.add, Law.add]
    linarith only [hp, hq, hx, hy]

/-- Parent bounds for both repeated-endpoint cases. -/
theorem return_expected (p : Law I) (q : I → Law J)
    (x : L ⊕ M → Ω) (pin : L → Ω) (u : I → Equiv.Perm Ω)
    (v : I → J → Equiv.Perm Ω) (x' : I → M → Ω) {P R Z : ℝ}
    (fix : ∀ i j l, v i j (pin l) = pin l)
    (hp : p.mean (fun i => (mistakes (u i ∘ x ∘ Sum.inl) pin : ℝ)) ≤ P)
    (hx : p.mean (fun i => (mistakes (u i ∘ x ∘ Sum.inr) (x' i) : ℝ)) ≤ Z / 2)
    (hr : ∀ i, (q i).mean (fun j => (mistakes (v i j ∘ x' i) (x' i) : ℝ)) ≤ R) :
    (p.joint q).mean (fun ij =>
      (mistakes (glue (u ij.1) (u ij.1) (v ij.1 ij.2) ∘ x) x : ℝ)) ≤
      P + R + Z := by
  have h0 : 0 ≤ p.mean (fun i => (mistakes (u i ∘ x ∘ Sum.inr) (x' i) : ℝ)) :=
    sum_nonneg (fun i _ => mul_nonneg (p.nn i) (Nat.cast_nonneg _))
  rw [add_right_comm P R Z]
  refine joint_bound p q (fun i =>
    (mistakes (u i ∘ x ∘ Sum.inl) pin : ℝ) + mistakes (u i ∘ x ∘ Sum.inr) (x' i))
    _ _ ?_ ?_ hr
  · intro i j
    have h := Nat.cast_le (α := ℝ) |>.mpr
      (return_cost (u i) (v i j) x pin (x' i) (fix i j))
    simp only [Nat.cast_add] at h
    dsimp
    linarith only [h]
  · rw [Law.add]
    linarith only [hp, hx, h0]

omit [Fintype M] in
/-- The extra letter can use the right child's cap whenever its image by u
missed the replacement pool. No independence assumption is required. -/
theorem split_extra [Fintype Ω] (p : Law I) (q : I → Law J)
    (u w : I → Equiv.Perm Ω) (v : I → J → Equiv.Perm Ω)
    (x : M → Ω) (x' : I → M → Ω) (a : Ω) (off : ∀ j, a ≠ x j)
    (B : Finset Ω) (g : Ω → ℝ) {κ K cap δ b c gx : ℝ}
    (hk : 1 ≤ κ) (hK : 1 ≤ K) (hc : 1 ≤ c) (ha : 0 ≤ cap) (hd : 0 ≤ δ)
    (hg : ∀ y, 0 ≤ g y) (havg : cap * ∑ y, g y ≤ 4 * δ)
    (hpool : cap * B.card ≤ 2 * δ)
    (hpatch : ∀ i z, z ∉ B → (∀ j, z ≠ u i (x j)) → ∀ j, z ≠ x' i j)
    (left : p.Diffuse (fun i => u i a) (κ * cap) (κ * K * (2 * gx + 10 * (b-1) * δ)))
    (right : ∀ i z, (∀ j, z ≠ x' i j) →
      (q i).Diffuse (fun j => v i j z) cap (K * (2 * g z + 10 * (c-1) * δ))) :
    (p.joint q).Diffuse (fun ij => glue (u ij.1) (w ij.1) (v ij.1 ij.2) a) cap
      (κ * K * (2 * gx + 10 * (b+c-1) * δ)) := by
  apply Law.diffuse_split (fun i => u i a) (fun i j => v i j (u i a))
    (fun i => (w i)⁻¹) B g hk hK hc ha hd hg havg hpool left
  intro i hi
  exact right i _ (hpatch i _ hi (fun j => (u i).injective.ne (off j)))

section Cost
open Real Filter

/-- A uniform finite bound for every possible amount of conditioning in a path.
The same bound is used in the one-side mistake estimate. -/
theorem conditioning_path {t : ℝ} {j d : ℕ}
    (ht : 1 < t) (hd : 2 * (d : ℝ) ≤ t^2) (hj : j ≤ d) :
    1 ≤ (1 - 1 / t^2)⁻¹ ∧ ((1 - 1 / t^2)⁻¹)^j ≤ 2 := by
  have ht2 : 1 < t^2 := by nlinarith
  have hp : 0 < 1 - 1 / t^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr ht2)
  have ha : 1 ≤ (1 - 1 / t^2)⁻¹ := by
    rw [← one_div]
    exact (one_le_div hp).mpr (sub_le_self _ (by positivity))
  refine ⟨ha, (pow_le_pow_right₀ ha hj).trans ?_⟩
  rw [inv_pow, ← one_div, div_le_iff₀ (pow_pos hp d)]
  have hb := one_add_mul_le_pow (show -2 ≤ -(1 / t^2) by linarith only [hp]) d
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg, ← mul_div_assoc, mul_one] at hb
  linarith only [hb, (div_le_iff₀ (show 0 < t^2 by positivity)).mpr
    (show (d:ℝ) ≤ (1/2:ℝ)*t^2 by linarith only [hd])]

/-- Convert the finite displacement radius to the exponent uW of (dispcost635).
The ceiling in k and the path conditioning cost only a fixed factor. -/
theorem final_radius {E D q u W : ℝ} (v : CostRoute.Valid E D q u W) (hu : 0 ≤ u) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}, k = ⌈(n:ℝ)^u⌉₊ → k ≤ n →
      ∀ {C : ℝ}, 0 ≤ C →
        2 * (C * (√((1 - 1/(log (n:ℝ))^2)⁻¹)) ^ ⌈D * logb 2 (k:ℝ)⌉₊ *
          q * (k:ℝ)^W) ≤ (4*q*(2:ℝ)^W) * C * (n:ℝ)^(u*W) := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (2 * (D / log 2 + 1)))] with n hn ht1 ht2
  intro k hk hkn C hC
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hD := zero_lt_one.trans v.d_low
  have hq := zero_lt_one.trans v.weights.lam_one
  have hW : 0 ≤ W := by linarith only [hD, v.weight_low, v.weight]
  have hku := one_le_rpow hn' hu
  have hk1 : 1 ≤ (k:ℝ) := by rw [hk]; exact hku.trans (Nat.le_ceil _)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlog : 0 ≤ logb 2 (k:ℝ) := div_nonneg (log_nonneg hk1) hl.le
  let d := ⌈D * logb 2 (k:ℝ)⌉₊
  have hd : 2 * (d:ℝ) ≤ (log (n:ℝ))^2 := by
    have he : D * logb 2 (k:ℝ) ≤ D / log 2 * log (n:ℝ) := by
      rw [div_mul_eq_mul_div, logb, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (log_le_log (zero_lt_one.trans_le hk1) (Nat.cast_le.mpr hkn)) hD.le) hl.le
    have hceil : (d:ℝ) < D * logb 2 (k:ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hD.le hlog)
    linarith only [he, hceil, ht1, mul_le_mul_of_nonneg_right ht2
      (show 0 ≤ log (n:ℝ) by linarith only [ht1])]
  obtain ⟨hκ, hpath⟩ := conditioning_path (show 1 < log (n:ℝ) by linarith) hd le_rfl
  have hs : (√((1 - 1/(log (n:ℝ))^2)⁻¹))^d ≤ 2 := by
    apply le_trans _ hpath
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hκ, by nlinarith only [hκ]⟩
  have hk2 : (k:ℝ) ≤ 2 * (n:ℝ)^u := by
    rw [hk]
    linarith only [hku, Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^u by positivity)]
  have hw : (k:ℝ)^W ≤ (2:ℝ)^W * (n:ℝ)^(u*W) := by
    rw [rpow_mul (Nat.cast_nonneg n), ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hk2 hW
  apply le_trans (b := 2 * (C * 2 * q * ((2:ℝ)^W * (n:ℝ)^(u*W))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) hq.le)
      hw (by positivity) (by positivity)) (by norm_num)
  · exact le_of_eq (by ring)

/-- Lines 2460–2463 with the certified constants of lines 3249–3256. C is the
leaf bound including its logarithmic overhead. The assumptions on the two
moment trees refer to the same law for each target and need no independence. -/
theorem costed_volume {E D q u W : ℝ} (v : CostRoute.Valid E D q u W) (hu : 0 ≤ u) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}, k = ⌈(n : ℝ)^u⌉₊ →
      ∀ {α U Ω : Type*} [Fintype α] [Fintype U] [Fintype Ω] [DecidableEq Ω],
      Fintype.card Ω = n → n ≤ 2 * (Fintype.card U + 1 - k) →
      ∀ (inc : U ↪ Ω) (act : α → Fin k → Ω) (cost : α → ℝ) {C : ℝ}, 0 < C →
      (∀ y : Fin k ↪ U, ∃ (p : Law α) (T H S A : ℝ) (c : RouteWeights.Costs),
        RouteLoss.Recurrence (56 * (log (n : ℝ))^4 * ((n : ℝ)^(-0.1158 : ℝ))^2)
          ⌈D * logb 2 (k : ℝ)⌉₊ ⌊E * logb 2 (k : ℝ)⌋₊ k T H S A ∧
        RouteWeights.Recurrence (1 - 1/(log (n:ℝ))^2)⁻¹ C
          (CostRoute.aStar E q) (CostRoute.bStar E q)
          ⌈D * logb 2 (k : ℝ)⌉₊ ⌊E * logb 2 (k : ℝ)⌋₊ 0 c ∧
        p.mean (fun w => (mistakes (act w) (inc ∘ y) : ℝ)) ≤ T ∧
        0 ≤ c.T ∧ p.mean (fun w => cost w ^ 2) ≤ c.T ^ 2) →
      exp ((n : ℝ)^u) < ((univ.filter fun w =>
        cost w ≤ (4*q*(2:ℝ)^W) * C * (n:ℝ)^(u*W)).card : ℝ) := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop 1),
    RouteSupply.certified_volume v hu, final_radius v hu] with n hn ht1 hv hR
  intro k hk α U Ω _ _ _ _ hΩ hU inc act cost C hC hr
  have hkn : k ≤ n := by
    have := Fintype.card_le_of_embedding inc
    omega
  have hκ := (conditioning_path (d := 0) ht1 (by simp [sq_nonneg]) le_rfl).1
  have ha := hv hk hΩ hU inc act cost hκ hC hr
  refine ha.trans_le (Nat.cast_le.mpr (card_le_card ?_))
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.trans (hR hk hkn hC.le)⟩

end Cost

end
end Six.RouteNode
