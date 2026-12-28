import Six.PromoSuccess

/-! A choice of the whole-cycle selector, paper.tex 3023–3028 and 3076.
The ranks have fixed cardinality. The choices are made for all outcomes
before the narrow shifts are drawn, including the abandoned wide draws. -/
noncomputable section

namespace Six.PromoSelector

open Finset Real PromoDecoder PromoInsert PromoRecovery PromoCross PromoSplit PromoHistories
open PromoRetention PromoSuccess CyclePredict

set_option maxHeartbeats 220000
variable {β X : Type*} {d t m w D s h : ℕ}
variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}
variable [Fintype X]

/-- Enumerate the selected H by an embedding into the full alphabet. -/
theorem choose_ranks (hd : 0 < d) (hD : 4 * d ≤ D)
    (τ : Fin D → Equiv.Perm (colour u d))
    (hτ : ∀ i x, (τ i x).val = (u ^ i.val) x)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    (Z : colour u d → ℝ) (hZ : ∀ x, 0 ≤ Z x) {b : ℝ} (hb : 0 < b)
    (h : ∑ x, Z x ≤ 0.99993 * b * (colour u d).card) :
    ∃ f : X ↪ (colour u d), (∀ i x, ∃ y, f y = τ i (f x)) ∧
      (∑ x, Z (f x)) ≤ Fintype.card X * b := by
  let F := colour u d
  let z (i : β) : ℝ := if hi : i ∈ F then Z ⟨i,hi⟩ else 0
  have iz (x : F) : z x.val = Z x := by simp only [z, x.property, dite_true]; rfl
  have hz (i) (hi : i ∈ F) : 0 ≤ z i := (hZ ⟨i,hi⟩).trans_eq (iz ⟨i,hi⟩).symm
  have he : (∑ i ∈ F, z i) = ∑ x, Z x := by
    rw [← sum_coe_sort]
    exact sum_congr rfl fun x _ => iz x
  obtain ⟨H, sub, hs, _, inv, cost, _⟩ :=
    PromoCycles.choose_for_wide (u := u) hd hD F (fun _ => mem_colour) z hz hb (he.trans_le h)
  let r : X ≃ H := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hsize]; exact hs.symm)
  let f : X ↪ F := ⟨fun x => ⟨(r x).val, sub (r x).property⟩,
    fun _ _ he => r.injective (Subtype.ext (congrArg (@Subtype.val β (· ∈ F)) he))⟩
  refine ⟨f, ?_, ?_⟩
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

variable [Nonempty (colour u d)] (P : Setup u d X D s t w h m)

/-- All wide scores on the full alphabet. Neither the selected set nor
either narrow shift is used. -/
def before (A : Wide (colour u d) β (Fin D) t w) (x : colour u d) (i : Fin t) : ℝ :=
  let a := A i
  let y (j : Fin w) := record id P.e (a.2.2 j)
  query P.e P.B P.N Prod.fst (P.τ a.1) (a.2.1 ∘ P.σ a.1)
    (w, fun j => (y j, y j)) (x,P.e x)

def loss (A : Wide (colour u d) β (Fin D) t w) (x : colour u d) :=
  -log (∏ i, before P A x i)

omit [Fintype X] in
theorem nonneg (hN : 1 < P.N) (A : Wide (colour u d) β (Fin D) t w) (x) :
    0 ≤ loss P A x := by
  have hp (i) : 0 < before P A x i := query_pos _ _ hN _ _ _ _ _
  have hc (i) : before P A x i ≤ 1 :=
    predict_le_one _ _ _ _ (one_div_nonneg.mpr (zero_le_one.trans hN.le))
      ((div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le))
  exact neg_nonneg.mpr (log_nonpos (prod_nonneg fun i _ => (hp i).le)
    (prod_le_one₀ (fun i _ => (hp i).le) fun i _ => hc i))

/-- Rank sets are chosen uniformly in size even on an abandoned wide draw.
The fallback selection uses a zero score. -/
theorem selector (hd : 0 < d) (hD : 4 * d ≤ D)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    {V : ℝ} (hV : 0 < t * V) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      (∀ A i x, ∃ y, sel A y = P.τ i (sel A x)) ∧
      ∀ A, (∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card →
        (∑ x, loss P A (sel A x)) ≤ Fintype.card X * (t * V) := by
  have give (A : Wide (colour u d) β (Fin D) t w) :
      ∃ f : X ↪ (colour u d), (∀ i x, ∃ y, f y = P.τ i (f x)) ∧
        ((∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card →
        (∑ x, loss P A (f x)) ≤ Fintype.card X * (t * V)) := by
    by_cases he : (∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card
    · obtain ⟨f,hf,hc⟩ := choose_ranks hd hD P.τ hτ hsize (loss P A) (nonneg P hN A) hV he
      exact ⟨f,hf,fun _ => hc⟩
    · obtain ⟨f,hf,_⟩ := choose_ranks hd hD P.τ hτ hsize (fun _ => 0) (fun _ => le_rfl)
        hV (by rw [sum_const_zero]; positivity)
      exact ⟨f,hf, fun h => False.elim (he h)⟩
  choose f hf hc using give
  exact ⟨f,hf,hc⟩

open PromoAverage PromoDistribution

variable (Z : Original u d t w)

/-- Wide losses at unshifted letters. -/
def unshifted (i : Fin t) (x : colour u d) : ℝ :=
  query P.e P.B P.N Prod.fst id (Z.g i) (wideRule P Z i).hist (x, P.e x)

omit [Fintype X] [Nonempty (colour u d)] in
theorem before_shift (hσ : ∀ i, P.σ i = u ^ i.val)
    (v : Shifts t D) (x : colour u d) (l : Fin t) :
    before P (broad P Z v) x l = unshifted P Z l (P.τ (v l) x) := by
  let rows := fun j : Fin w =>
    let y := record id P.e ((P.τ (v l)).symm (Z.x l j))
    (y, y)
  change query P.e P.B P.N Prod.fst (P.τ (v l)) (Z.g l ∘ P.σ (v l))
    (w,rows) (x,P.e x) = _
  rw [hσ, previous_eq P.e P.B P.N P.τ (restrict P hσ) (Z.g l) (Z.x l) le_rfl
    Prod.fst rows (v l) (fun _ _ => rfl), shifted, query_back]
  have eq : shiftLetter (P.τ (v l)) (u ^ (v l).val) (x,P.e x) =
      (P.τ (v l) x,P.e (P.τ (v l) x)) := by rw [← restrict P hσ]; rfl
  rw [eq]
  rfl

omit [Fintype X] in
theorem loss_shift (hσ : ∀ i, P.σ i = u ^ i.val) (hN : 1 < P.N) (v : Shifts t D) :
    (∑ x, loss P (broad P Z v) x) = ∑ i, ∑ x, -log (unshifted P Z i x) := by
  have hp (x) (i) : before P (broad P Z v) x i ≠ 0 := (query_pos _ _ hN _ _ _ _ _).ne'
  unfold loss
  simp only [Real.log_prod (fun i _ => hp _ i), ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_congr rfl fun x _ => by rw [before_shift P Z hσ v x i]).trans
    (Equiv.sum_comp (P.τ (v i)) (fun x => -log (unshifted P Z i x)))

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
      ∀ v, eligible ({P with select:=sel}) Z (by omega) V v := by
  obtain ⟨f,hf,he⟩ := selector P hd hD hτ hN hsize hV
  refine ⟨f,hf,fun Z hz v => ?_⟩
  exact he (broad P Z v) ((loss_shift P Z hσ hN v).trans_le hz)

#print axioms eligible_all

end Six.PromoSelector
