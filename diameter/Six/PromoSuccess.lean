import Six.PromoHistories

/-! Retaining the narrow training lists after the wide tests, paper.tex
3019–3028 and 3050–3076. The number excluded by either concentration
estimate and by the normaliser test is bounded over the entire shift space. -/

noncomputable section
namespace Six.PromoSuccess
open Finset Real PromoAverage PromoHistories PromoRetention PromoCross PromoKernel
open PromoCriterion CyclePredict
open scoped Classical

set_option maxHeartbeats 230000

variable {β X : Type*} {d t m w D a s h k : ℕ}

lemma avg_mono {f g : Shifts t D → Fin D → Fin D → ℝ} (h : ∀ v i j, f v i j ≤ g v i j) :
    avg f ≤ avg g := by
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h v i j) (by positivity)) (by positivity)

lemma avg_affine (hn : 0 < D) (f : Shifts t D → Fin D → Fin D → ℝ) (b C : ℝ) :
    avg (fun v i j => C + f v i j / b) = C + avg f / b := by
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr hn
  have hc : avg (fun (_v : Shifts t D) _ _ => C) = C := by
    simp only [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Shifts, Fintype.card_fun, Nat.cast_pow, inv_pow]
    field_simp
  calc
    _ = avg (fun (_v : Shifts t D) _ _ => C) + avg f / b := by
      simp only [avg, mul_add, sum_add_distrib, sum_div, mul_div_assoc]
    _ = _ := by rw [hc]

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}
  [Nonempty (colour u d)] [Fintype X] [DecidableEq X] [Nonempty X]
variable (P : Setup u d X D s t w h m) (Z : Original u d t w)

/-- Fixed wide test histories, including all shifts. The narrow shift
indices in this expression are arbitrary placeholders. -/
def eligible (hn : 0 < D) (V : ℝ) (v : Shifts t D) : Prop :=
  ∑ x, -log (∏ i, wideProb P (fixed P Z v ⟨0,hn⟩ ⟨0,hn⟩) x i) ≤
    Fintype.card X * (t * V)

def bad (len : h+k=m) (a : ℕ) (b V K J : ℝ) (v : Shifts t D) (i j : Fin D) :=
  (univ : Finset (TwoLists m X)).filter fun x =>
    ¬ (actual P).Good len a (colour u d).card b V K J (Equiv.refl β) (draw (fixed P Z v i j) x)

def error (N Δ b ε : ℝ) (u : Equiv.Perm β) (d k a : ℕ) :=
  4 * k * (2 * log N)^2 / ε^2 + k * (2 * (a * (2 * log N)))^2 / ε^2 +
    limit u d a Δ / exp (log (colour u d).card + b)

/-- The three exceptional counts in a common space. The two narrow words
are fixed. The wide shifts in S have already passed the
wide-data tests. Their contributions can be bounded without dividing by the
chance of that selection. -/
theorem bad_average
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U V ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → β,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (S : Finset (Shifts t D)) (hS : ∀ v ∈ S, eligible P Z hn V v) :
    avg (fun v i j => if v ∈ S then
      ((bad P Z len a b V (allowance U P.N ε m h k) ε v i j).card:ℝ) else 0)
      ≤ Fintype.card (TwoLists m X) * error P.N Δ b ε u d k a := by
  let L := (Fintype.card (TwoLists m X) : ℝ)
  let B := exp (log (colour u d).card + b)
  let C := 4 * L * (k * (2 * log P.N)^2) / ε^2 + L * (k * (2 * (a * (2 * log P.N)))^2) / ε^2
  let f (v : Shifts t D) (i j : Fin D) := ∑ x, normalCost P (fixed P Z v i j) len a x
  have hbp : 0 < B := exp_pos _
  have hkp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have him : (Fintype.card (colour u d):ℝ) ≤ P.N := by rw [Fintype.card_coe]; exact hc
  calc
    _ ≤ avg (fun v i j => C + f v i j / (k*B)) := by
      refine avg_mono fun v i j => ?_
      by_cases hv : v ∈ S
      · simp only [hv, ite_true]
        exact failed_count P (fixed P Z v i j) len hh hk ha hN him hB hg hg'
          (colour u d).card b hε hU himages (hS v hv)
      · simp only [hv, ite_false]
        have hf : 0 ≤ f v i j := sum_nonneg fun x _ =>
          normal_nonneg P (fixed P Z v i j) len ha hN x
        dsimp only [C, L]
        positivity
    _ = C + avg f / (k*B) := avg_affine hn f _ _
    _ ≤ C + L * (k * limit u d a Δ) / (k*B) := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right
        (history_mean P Z hσ peak hn hcut hΔ hN hτ stable len ha) (mul_pos hkp hbp).le
    _ = _ := by
      rw [show L * (k * limit u d a Δ) / (k*B) = L * (limit u d a Δ / B) by field_simp]
      dsimp only [C, L, error, B]
      ring

omit [Fintype β] [DecidableEq β] in
lemma avg_indicator (hn : 0 < D) (S : Finset (Shifts t D)) (L : ℝ) :
    avg (fun v (_i _j : Fin D) => if v ∈ S then L else 0) = (S.card:ℝ) / (D:ℝ)^t * L := by
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr hn
  unfold avg
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    filter_mem_eq_inter, univ_inter, inv_pow]
  field_simp

/-- When the eligible fraction exceeds the explicit error, at least one
choice of all shifts and lists is retained for every mask. -/
theorem simultaneous
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U V ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → β,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (S : Finset (Shifts t D)) (hS : ∀ v ∈ S, eligible P Z hn V v)
    (hs : error P.N Δ b ε u d k a < S.card / (D:ℝ)^t) :
    ∃ v ∈ S, ∃ (i j : Fin D) (x : TwoLists m X), ∀ M,
      (actual P).Good len a (colour u d).card b V (allowance U P.N ε m h k) ε M
        (draw (fixed P Z v i j) x) := by
  have hu := bad_average P Z hσ hτ peak hn hcut hΔ stable len hh hk ha hN hc hB hg hg'
    b hε hU himages S hS
  by_contra! hfail
  let L := (Fintype.card (TwoLists m X):ℝ)
  have hl : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have he (v) (i j : Fin D) :
      (if v ∈ S then ((bad P Z len a b V (allowance U P.N ε m h k) ε v i j).card:ℝ) else 0) =
        if v ∈ S then L else 0 := by
    by_cases hv : v ∈ S
    · have hall : bad P Z len a b V (allowance U P.N ε m h k) ε v i j = univ := by
        apply filter_true_of_mem
        intro x _ hx
        obtain ⟨M,hM⟩ := hfail v hv i j x
        exact hM ((good_iff P len _ _ _ _ _ _ M _).mpr hx)
      simp only [hall, card_univ, L]
    · simp [hv]
  simp only [he] at hu
  rw [avg_indicator hn, mul_comm] at hu
  exact (not_le.mpr (mul_lt_mul_of_pos_left hs hl)) hu

#print axioms bad_average
#print axioms simultaneous

end Six.PromoSuccess
