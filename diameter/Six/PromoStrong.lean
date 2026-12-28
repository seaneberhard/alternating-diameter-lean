import Six.PromoTrials

/-!
Carrying the true-answer bound through rank selection, paper.tex 3023–3028.
The same ranks work for every narrow test law. They depend only on the
wide data and are fixed before the narrow shifts are drawn.
-/

noncomputable section

namespace Six.PromoStrong

open Finset Real PromoDecoder PromoInsert PromoRecovery PromoSplit PromoHistories
open PromoSuccess CyclePredict PromoSelector PromoTrials PromoAverage

set_option maxHeartbeats 300000

variable {β X : Type*} {d t m w D s h : ℕ}
variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}
variable [Fintype X]

/-- Coverage expressed before replacing the rank field in the setup. -/
def RankCover (D : ℕ) (f : X ↪ colour u d) (Z : colour u d → ℝ) (b : ℝ) : Prop :=
  ∀ p : β → ℝ, (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) →
    0.00009 * Fintype.card X ≤ ∑ x : X, p (f x) →
    (10:ℝ)^(-24:ℤ) * (colour u d).card ≤
      ∑ x : colour u d, if Z x ≤ b then (PromoCycles.shifted u D p x)^2 else (0:ℝ)

/-- Enumerate the selected H by an embedding into the full alphabet. -/
theorem choose_ranks (hd : 0 < d) (hD : 4 * d ≤ D)
    (τ : Fin D → Equiv.Perm (colour u d))
    (hτ : ∀ i x, (τ i x).val = (u ^ i.val) x)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    (Z : colour u d → ℝ) (hZ : ∀ x, 0 ≤ Z x) {b : ℝ} (hb : 0 < b)
    (h : ∑ x, Z x ≤ 0.99993 * b * (colour u d).card) :
    ∃ f : X ↪ (colour u d), (∀ i x, ∃ y, f y = τ i (f x)) ∧
      (∑ x, Z (f x)) ≤ Fintype.card X * b ∧ RankCover D f Z b := by
  let F := colour u d
  let z (i : β) : ℝ := if hi : i ∈ F then Z ⟨i,hi⟩ else 0
  have iz (x : F) : z x.val = Z x := by simp only [z, x.property, dite_true]; rfl
  have hz (i) (hi : i ∈ F) : 0 ≤ z i := (hZ ⟨i,hi⟩).trans_eq (iz ⟨i,hi⟩).symm
  have he : (∑ i ∈ F, z i) = ∑ x, Z x := by
    rw [← sum_coe_sort]
    exact sum_congr rfl fun x _ => iz x
  obtain ⟨H, sub, hs, _, inv, cost, cover⟩ :=
    PromoCycles.choose_for_wide (u := u) hd hD F (fun _ => mem_colour) z hz hb (he.trans_le h)
  let r : X ≃ H := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hsize]; exact hs.symm)
  let f : X ↪ F := ⟨fun x => ⟨(r x).val, sub (r x).property⟩,
    fun _ _ he => r.injective (Subtype.ext (congrArg (@Subtype.val β (· ∈ F)) he))⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i x
    have hi : (τ i (f x)).val ∈ H := by
      rw [hτ, Equiv.Perm.coe_pow]
      exact inv _ (r x).property _
    obtain ⟨y, hy⟩ := r.surjective ⟨_,hi⟩
    exact ⟨y, Subtype.ext (congrArg (@Subtype.val β (· ∈ H)) hy)⟩
  · have hc : Fintype.card X = H.card := hsize.trans hs.symm
    calc
      _ = ∑ x, z (r x).val := sum_congr rfl fun x _ => (iz (f x)).symm
      _ = ∑ i ∈ H, z i := by rw [← sum_coe_sort H z]; exact Equiv.sum_comp r (fun y => z y.val)
      _ ≤ _ := by rw [hc]; linarith only [cost, mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) H.card)]
  · intro p hp hp' hmean
    have hsum : (∑ x : X, p (f x)) = ∑ i ∈ H, p i := by
      rw [← sum_coe_sort H p]
      exact Equiv.sum_comp r (fun y => p y.val)
    have hn : Fintype.card X = H.card := hsize.trans hs.symm
    rw [hn, hsum] at hmean
    have hcover := cover p hp hp' hmean
    rw [← sum_coe_sort] at hcover
    refine le_trans ?_ (hcover.trans_eq ?_)
    · exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    · refine sum_congr rfl fun x _ => ?_
      rw [PromoCycles.joint, iz]

variable [Nonempty (colour u d)] (P : Setup u d X D s t w h m)

/-- Conditioned on the given wide data, the shifted narrow tests pass
together with the wide cutoff on a positive fraction of true letters. -/
def Cover (A : Wide (colour u d) β (Fin D) t w) (V : ℝ) : Prop :=
  ∀ p : β → ℝ, (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) →
    0.00009 * Fintype.card X ≤ ∑ x : X, p (P.select A x) →
    (10:ℝ)^(-24:ℤ) * (colour u d).card ≤
      ∑ x : colour u d, if loss P A x ≤ t * V then (PromoCycles.shifted u D p x)^2 else (0:ℝ)

/-- Rank sets are chosen uniformly in size even on an abandoned wide draw.
The fallback selection uses a zero score. -/
theorem selector (hd : 0 < d) (hD : 4 * d ≤ D)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    {V : ℝ} (hV : 0 < t * V) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      (∀ A i x, ∃ y, sel A y = P.τ i (sel A x)) ∧
      ∀ A, (∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card →
        (∑ x, loss P A (sel A x)) ≤ Fintype.card X * (t * V) ∧
        Cover ({P with select:=sel}) A V := by
  have give (A : Wide (colour u d) β (Fin D) t w) :
      ∃ f : X ↪ (colour u d), (∀ i x, ∃ y, f y = P.τ i (f x)) ∧
        ((∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card →
        (∑ x, loss P A (f x)) ≤ Fintype.card X * (t * V) ∧
          RankCover D f (loss P A) (t * V)) := by
    by_cases he : (∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card
    · obtain ⟨f,hf,hc⟩ := choose_ranks hd hD P.τ hτ hsize (loss P A) (nonneg P hN A) hV he
      exact ⟨f,hf,fun _ => hc⟩
    · obtain ⟨f,hf,_⟩ := choose_ranks hd hD P.τ hτ hsize (fun _ => 0) (fun _ => le_rfl)
        hV (by rw [sum_const_zero]; positivity)
      exact ⟨f,hf, fun h => False.elim (he h)⟩
  choose f hf hc using give
  exact ⟨f,hf,hc⟩

/-- A single selector works for every admissible wide dataset and every
shift. In particular the selector is independent of all narrow samples. -/
theorem eligible_all (hd : 0 < d) (hD : 4 * d ≤ D)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    {V : ℝ} (hV : 0 < t * V) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      (∀ A i x, ∃ y, sel A y = P.τ i (sel A x)) ∧
      ∀ Z : Original u d t w, (∑ i, ∑ x, -log (unshifted P Z i x)) ≤
        0.99993 * (t * V) * (colour u d).card →
      ∀ v, eligible ({P with select:=sel}) Z (by omega) V v ∧
        Cover ({P with select:=sel}) (broad P Z v) V := by
  obtain ⟨f,hf,he⟩ := selector P hd hD hτ hN hsize hV
  refine ⟨f,hf,fun Z hz v => ?_⟩
  exact he (broad P Z v) ((loss_shift P Z hσ hN v).trans_le hz)

/-- The rank selector is fixed independently of the words. For every tuple
of wide words and any two narrow words, all shifts are eligible on a
proportion at least 0.00002 of the wide draws. -/
theorem wide_trials (hd : 0 < d) (hD : 4 * d ≤ D)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hc : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    (ht : 0 < t) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    {K U : ℝ} (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log K)
    (hU : ∀ y : Fin (w+1) → β, log (imagesIn P.e P.B y).card ≤ U) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      (∀ A i x, ∃ y, sel A y = P.τ i (sel A x)) ∧
      ∀ g : Fin t → Equiv.Perm β, (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w), 0.00002 * Fintype.card (Lists u d t w) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible ({P with select:=sel}) ⟨g,x,g₁,g₂⟩ (by omega) (log K) v ∧
        Cover ({P with select:=sel}) (broad P ⟨g,x,g₁,g₂⟩ v) (log K) := by
  have hp : 0 < t * log K := mul_pos (by positivity) (log_pos hK)
  have hc' : (0:ℝ) < (colour u d).card := by
    rw [← Fintype.card_coe]
    positivity
  obtain ⟨sel,hs,he⟩ := eligible_all P hd hD hσ hτ hN hc hp
  refine ⟨sel,hs,fun g hg => ?_⟩
  have hpos : ∀ x, 0 ≤ total P g x := by
    intro x
    refine sum_nonneg fun i _ => sum_nonneg fun z _ => neg_nonneg.mpr (log_nonpos ?_ ?_)
    · exact (query_pos _ _ hN _ _ _ _ _).le
    · exact predict_le_one _ _ _ _ (one_div_nonneg.mpr (zero_le_one.trans hN.le))
        ((div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le))
  have hf := fraction _ (mul_pos hp hc') hpos (by
    rw [← mul_assoc (0.99991:ℝ)]
    exact mean P hB hg hN hK hlength hsize hU)
  refine ⟨_, hf, fun x hx g₁ g₂ => he ⟨g,x,g₁,g₂⟩ ?_⟩
  rw [mul_assoc (0.99993:ℝ)]
  exact (mem_filter.mp hx).2

#print axioms wide_trials

end Six.PromoStrong
