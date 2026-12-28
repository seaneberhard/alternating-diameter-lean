import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Volume from partial routing

See paper.tex, lines 2455–2463. The input alphabet of a target tuple is a finite
type `U`, embedded in an ambient alphabet `Ω`. The centre may use letters outside
`U`. Each chosen word gives a centre, and the error set specifies which positions
may disagree with it. The proofs use no independence between these errors.
-/

namespace Six.RouteCapacity

open Finset

variable {U Ω α : Type*} [Fintype Ω] [DecidableEq Ω] {k h : ℕ}

/-- With the error set fixed, a target is determined by its values there. -/
theorem card_error_fibre_le (inc : U ↪ Ω) (centre : Fin k → Ω)
    (T : Finset (Fin k ↪ U)) (S : Finset (Fin k)) :
    (T.filter fun y => (univ.filter fun i => centre i ≠ inc (y i)) = S).card ≤
      Fintype.card Ω ^ S.card := by
  classical
  let restrict : (Fin k ↪ U) → (S → Ω) := fun y i => inc (y i)
  calc
    _ ≤ (univ : Finset (S → Ω)).card := by
      apply card_le_card_of_injOn restrict (fun _ _ => mem_univ _)
      intro y hy z hz heq
      have ey := (mem_filter.mp hy).2
      have ez := (mem_filter.mp hz).2
      ext i
      apply inc.injective
      by_cases hi : i ∈ S
      · exact congrFun heq ⟨i, hi⟩
      · have hyi : centre i = inc (y i) := by
          by_contra hne
          exact hi (ey ▸ mem_filter.mpr ⟨mem_univ _, hne⟩)
        have hzi : centre i = inc (z i) := by
          by_contra hne
          exact hi (ez ▸ mem_filter.mpr ⟨mem_univ _, hne⟩)
        exact hyi.symm.trans hzi
    _ = _ := by rw [card_univ, Fintype.card_fun, Fintype.card_coe]

/-- The exact sum used for the upper bound in line 2460, grouped by error count. -/
theorem error_budget_sum (k h n : ℕ) :
    (∑ S ∈ (univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ h), n ^ S.card) =
      ∑ j ∈ range (h + 1), k.choose j * n ^ j := by
  let sets := (univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ h)
  have hmap : ∀ S ∈ sets, S.card ∈ range (h + 1) := by
    intro S hS
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2)
  rw [← sum_fiberwise_of_maps_to' hmap (fun j => n ^ j)]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hf : sets.filter (fun S => S.card = j) = univ.powersetCard j := by
    ext S
    simp only [sets, mem_filter, mem_univ, true_and, mem_powersetCard_univ]
    exact and_iff_right_of_imp (fun he => he.symm ▸ hj')
  rw [hf, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

/-- A single word can serve this many targets at most. -/
theorem target_capacity (inc : U ↪ Ω) (centre : Fin k → Ω)
    (T : Finset (Fin k ↪ U))
    (herr : ∀ y ∈ T, (univ.filter fun i => centre i ≠ inc (y i)).card ≤ h) :
    T.card ≤ ∑ j ∈ range (h + 1), k.choose j * Fintype.card Ω ^ j := by
  let bad (y : Fin k ↪ U) := univ.filter fun i => centre i ≠ inc (y i)
  let sets := (univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ h)
  have hmap : (T : Set (Fin k ↪ U)).MapsTo bad sets :=
    fun y hy => mem_filter.mpr ⟨mem_univ _, herr y hy⟩
  rw [card_eq_sum_card_fiberwise hmap, ← error_budget_sum]
  exact sum_le_sum (fun S _ => card_error_fibre_le inc centre T S)

variable [Fintype U]

/-- Covering estimate for a finite set of words with arbitrary representatives. -/
theorem cover_volume (inc : U ↪ Ω) (W : Finset α) (act : α → Fin k → Ω)
    (hcover : ∀ y : Fin k ↪ U, ∃ w ∈ W,
      (univ.filter fun i => act w i ≠ inc (y i)).card ≤ h) :
    (Fintype.card U).descFactorial k ≤
      W.card * (∑ j ∈ range (h + 1), k.choose j * Fintype.card Ω ^ j) := by
  classical
  let served (w : α) := (univ : Finset (Fin k ↪ U)).filter fun y =>
    (univ.filter fun i => act w i ≠ inc (y i)).card ≤ h
  have hc : univ ⊆ W.biUnion served := by
    intro y _
    obtain ⟨w, hw, hy⟩ := hcover y
    exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have hu := card_le_card hc
  rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin] at hu
  refine hu.trans (card_biUnion_le_card_mul W served _ ?_)
  exact fun w _ => target_capacity inc (act w) (served w) fun _ hy => (mem_filter.mp hy).2

theorem error_budget_le (k h n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range (h + 1), k.choose j * n ^ j) ≤ 2 ^ k * n ^ h := by
  rw [← error_budget_sum]
  let sets := (univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ h)
  calc
    _ ≤ ∑ _S ∈ sets, n ^ h :=
      sum_le_sum fun _ hS => Nat.pow_le_pow_right hn (mem_filter.mp hS).2
    _ = sets.card * n ^ h := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using sets.card_le_univ)

variable [Nonempty Ω]

/-- A logarithmic lower bound for the supply of distinct words. For an ambient
alphabet of size `n`, each mistaken letter costs at most `log n` in log volume. -/
theorem log_cover_volume (inc : U ↪ Ω) (W : Finset α) (act : α → Fin k → Ω)
    (hcover : ∀ y : Fin k ↪ U, ∃ w ∈ W,
      (univ.filter fun i => act w i ≠ inc (y i)).card ≤ h)
    (hk : k ≤ Fintype.card U) :
    (k : ℝ) * (Real.log ((Fintype.card U + 1 - k : ℕ) : ℝ) - Real.log 2)
      - (h : ℝ) * Real.log (Fintype.card Ω) ≤ Real.log W.card := by
  have hv := (Nat.pow_sub_le_descFactorial _ k).trans
    ((cover_volume inc W act hcover).trans
      (Nat.mul_le_mul_left _ (error_budget_le k h _ Fintype.card_pos)))
  have hu : 0 < Fintype.card U + 1 - k := by omega
  have hn : 0 < Fintype.card Ω := Fintype.card_pos
  have hw : 0 < W.card := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hv)
  have hv' : ((Fintype.card U + 1 - k : ℕ) : ℝ) ^ k ≤
      (W.card : ℝ) * (2 ^ k * (Fintype.card Ω : ℝ) ^ h) := by exact_mod_cast hv
  have hl := Real.log_le_log (by positivity) hv'
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  linarith only [hl]

/-- Volume bound for permutations acting on a given source tuple. -/
theorem route_volume (inc : U ↪ Ω) (x : Fin k → Ω) (W : Finset (Equiv.Perm Ω))
    (hcover : ∀ y : Fin k ↪ U, ∃ w ∈ W,
      (univ.filter fun i => w (x i) ≠ inc (y i)).card ≤ h) :
    (Fintype.card U).descFactorial k ≤ W.card * (2 ^ k * Fintype.card Ω ^ h) :=
  (cover_volume inc W (fun w i => w (x i)) hcover).trans
    (Nat.mul_le_mul_left _ (error_budget_le k h _ Fintype.card_pos))

/-- An explicit sufficient large-alphabet range for the last inference in line 2460. -/
theorem three_pow_le_of_volume {u n m : ℕ} (hn : 144 ≤ n)
    (hu : n ≤ 2 * (u + 1 - k)) (hh : 2 * h ≤ k)
    (hc : u.descFactorial k ≤ m * (2 ^ k * n ^ h)) : 3 ^ k ≤ m := by
  have hn' : 0 < n := by omega
  have hs : 36 * n ≤ (u + 1 - k) ^ 2 := by
    nlinarith only [Nat.mul_le_mul_right n hn, Nat.pow_le_pow_left hu 2]
  have hb : 6 ^ k * n ^ h ≤ (u + 1 - k) ^ k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      (6 ^ k * n ^ h) ^ 2 = 36 ^ k * n ^ (2 * h) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, ← pow_mul n, Nat.mul_comm h 2]
        rfl
      _ ≤ 36 ^ k * n ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' hh)
      _ = (36 * n) ^ k := (mul_pow ..).symm
      _ ≤ ((u + 1 - k) ^ 2) ^ k := Nat.pow_le_pow_left hs k
      _ = ((u + 1 - k) ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ k * n ^ h)
  rw [← Nat.mul_assoc, ← mul_pow]
  exact hb.trans ((Nat.pow_sub_le_descFactorial u k).trans hc)

/-- A finite version of the exponential supply conclusion. One may use
`k = ⌈n^u⌉`, so the resulting bound also exceeds `exp (n^u)`. -/
theorem exp_lt_cover_volume (inc : U ↪ Ω) (W : Finset α) (act : α → Fin k → Ω)
    (hcover : ∀ y : Fin k ↪ U, ∃ w ∈ W,
      (univ.filter fun i => act w i ≠ inc (y i)).card ≤ h)
    (hk : 0 < k) (hh : 2 * h ≤ k) (hn : 144 ≤ Fintype.card Ω)
    (hu : Fintype.card Ω ≤ 2 * (Fintype.card U + 1 - k)) :
    Real.exp k < (W.card : ℝ) := by
  have hv := three_pow_le_of_volume hn hu hh
    ((cover_volume inc W act hcover).trans
      (Nat.mul_le_mul_left _ (error_budget_le k h _ Fintype.card_pos)))
  calc
    Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ < (3 : ℝ) ^ k := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le hk.ne'
    _ ≤ _ := by exact_mod_cast hv

/-- The supply conclusion for a set of permutations. -/
theorem exp_lt_route_volume (inc : U ↪ Ω) (x : Fin k → Ω) (W : Finset (Equiv.Perm Ω))
    (hcover : ∀ y : Fin k ↪ U, ∃ w ∈ W,
      (univ.filter fun i => w (x i) ≠ inc (y i)).card ≤ h)
    (hk : 0 < k) (hh : 2 * h ≤ k) (hn : 144 ≤ Fintype.card Ω)
    (hu : Fintype.card Ω ≤ 2 * (Fintype.card U + 1 - k)) :
    Real.exp k < (W.card : ℝ) :=
  exp_lt_cover_volume inc W (fun w i => w (x i)) hcover hk hh hn hu

end Six.RouteCapacity
