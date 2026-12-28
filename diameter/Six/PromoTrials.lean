import Six.PromoSelector

/-! Abandoning large average losses on wide training data, paper.tex
3019–3028. The estimate is uniform in all test words from the ball. -/

noncomputable section

namespace Six.PromoTrials
open Finset Real PromoInsert PromoHistories PromoSelector PromoDecoder PromoAverage
open CyclePredict

set_option maxHeartbeats 190000
variable {β X α : Type*} {d t m w D s h : ℕ}

lemma coordinate [Fintype α] [Nonempty α] (i : Fin t) (f : α → ℝ)
    {b : ℝ} (hb : ∑ x, f x ≤ Fintype.card α * b) :
    ∑ x : Fin t → α, f (x i) ≤ Fintype.card (Fin t → α) * b := by
  let e : Equiv.Perm ((Fin t → α) × α) :=
    let z : (Fin t → α) × α → (Fin t → α) × α :=
      fun x => (Function.update x.1 i x.2,x.1 i)
    have inv : Function.Involutive z := by intro x; simp [z]
    ⟨z,z,inv,inv⟩
  have hs := Equiv.sum_comp e (fun x => f x.2)
  change (∑ x : (Fin t → α) × α, f (x.1 i)) = ∑ x : (Fin t → α) × α, f x.2 at hs
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card α by positivity)
  rw [hs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)


section
variable [Fintype α] [DecidableEq α] [Nonempty α] [DecidableEq β]

def lastScore (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (g : Equiv.Perm β) (x : Fin w → α) (z : α) : ℝ :=
  query e B N Prod.fst id g
    (w,fun i => ((x i,e (x i)),(x i,e (x i)))) (z,e z)

omit [Nonempty α] in
lemma snoc_eq (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (g : Equiv.Perm β) (x : Fin w → α) (z : α) :
    let a := Fin.snocEquiv (fun _ : Fin (w+1) => α) (z,x)
    lastScore e B N g x z =
      predict (candidates (restrictions e B) ((g ∘ e) ∘ a)) a (1/N) (Fin.last w) (a (Fin.last w)) := by
  let a := Fin.snoc (α:=fun _ : Fin (w+1) => α) x z
  let H : History w α β := (w,fun i => ((x i,e (x i)),(x i,e (x i))))
  have hw : window Prod.fst H (z,e z) = fun i => (a i,e (a i)) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [a, window, H]
    · simp [a, window, H, i.isLt]
  change query e B N Prod.fst id g H (z,e z) = predict _ a _ _ (a (Fin.last w))
  rw [query, hw]
  rw [show a (Fin.last w) = z from Fin.snoc_last _ _]
  rfl

lemma last_mean (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) {g : Equiv.Perm β} (hg : g ∈ B)
    {N K U : ℝ} (hn : 1 < N) (hK : 1 < K) (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (N-1) ≤ log K)
    (hU : ∀ y : Fin (w+1) → β, log (imagesIn e B y).card ≤ U) :
    (∑ x : Fin w → α, ∑ z, -log (lastScore e B N g x z)) ≤
      Fintype.card (Fin w → α) * (0.99991 * log K * Fintype.card α) := by
  have hpos : (0:ℝ) < Fintype.card α := by positivity
  have hn' := zero_lt_one.trans hn
  have hi := ball_iid_insert_loss e B hB hg (Fin.last w) (p:=fun _ => (Fintype.card α:ℝ)⁻¹)
    (fun _ => by positivity) (by simp [hpos.ne']) (show 0 ≤ 1/N by positivity)
    ((div_lt_iff₀ hn').mpr (by simpa)) hU
  have hu := hi.trans (rate_bound hn hK (Nat.succ_pos _) hlength hsize)
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (w+1) => α)),
    Fintype.sum_prod_type, sum_comm] at hu
  simp only [prod_const, card_univ, Fintype.card_fin, ← mul_sum, inv_pow] at hu
  rw [inv_mul_le_iff₀ (by positivity)] at hu
  simp only [snoc_eq]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hu.trans_eq (by ring)
end

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β} [Nonempty (colour u d)]
variable (P : Setup u d X D s t w h m)

abbrev Lists (u : Equiv.Perm β) (d t w : ℕ) := Fin t → Fin w → colour u d

def total (g : Fin t → Equiv.Perm β) (x : Lists u d t w) :=
  ∑ i, ∑ z, -log (lastScore P.e P.B P.N (g i) (x i) z)

lemma mean (hB : ∀ g ∈ P.B, g.symm ∈ P.B) {g : Fin t → Equiv.Perm β}
    (hg : ∀ i, g i ∈ P.B)
    {K U : ℝ} (hn : 1 < P.N) (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log K)
    (hU : ∀ y : Fin (w+1) → β, log (imagesIn P.e P.B y).card ≤ U) :
    (∑ x, total P g x) ≤
      Fintype.card (Lists u d t w) * (0.99991 * (t * log K) * (colour u d).card) := by
  unfold total
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) (fun i _ => coordinate i
    (fun x => ∑ z, -log (lastScore P.e P.B P.N (g i) x z))
    (last_mean _ _ hB (hg i) hn hK hlength hsize hU))).trans_eq
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_coe]
  unfold Lists
  ring

lemma fraction {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {b : ℝ} (hb : 0 < b) (hf : ∀ x, 0 ≤ f x)
    (hu : ∑ x, f x ≤ Fintype.card Ω * (0.99991 * b)) :
    0.00002 * Fintype.card Ω ≤ ((univ.filter fun x => f x ≤ 0.99993 * b).card:ℝ) := by
  let S := univ.filter fun x => f x ≤ 0.99993 * b
  have ha : (0.99993 * b) * Fintype.card Ω ≤
      (∑ x, f x) + S.card * (0.99993 * b) := by
    rw [mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    simp only [S, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    · linarith only [hf x]
    · linarith
  change _ ≤ (S.card : ℝ)
  apply le_of_mul_le_mul_right _ hb
  linarith only [ha, hu, mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) hb.le]

variable [Fintype X]
open PromoSplit PromoRecovery PromoSuccess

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
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible ({P with select:=sel}) ⟨g,x,g₁,g₂⟩ (by omega) (log K) v := by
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

end Six.PromoTrials
