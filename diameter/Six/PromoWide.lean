import Six.PromoMeans
import Six.PromoRecords
import Six.PromoCycles

/-!
Finite wide-first paired continuation bound, paper.tex 3006–3076.
The two narrow tests are functions of the current history. All wide data are
fixed at the start of the tail, so their weights have no history argument.
-/
noncomputable section

namespace Six.PromoWide
open Finset Real PromoRecords PromoMeans

variable {H A : Type*} {t a m : ℕ}

/-- Weight in paper.tex 3044–3048. -/
def weight (a : ℕ) (p : A → Fin t → ℝ) (q q' : H → A → ℝ) (s : H) (x : A) : ℝ :=
  q s x * q' s x * factor a (p x)

/-- The exact cost on the actual pairs includes the subset-averaged wide loss. -/
def price (a : ℕ) (p : A → Fin t → ℝ) (q q' : H → A → ℝ) (s : H) (x : A) : ℝ :=
  -log (q s x) + -log (q' s x) + -log (factor a (p x))

theorem price_bound (ha : a ≤ t) (p : A → Fin t → ℝ) (q q' : H → A → ℝ)
    (hp : ∀ x i, 0 < p x i) (hq : ∀ s x, 0 < q s x) (hq' : ∀ s x, 0 < q' s x)
    (s : H) (x : A) : exp (-price a p q q' s x) ≤ weight a p q q' s x := by
  have hw := mul_pos (mul_pos (hq s x) (hq' s x)) (factor_pos ha (p x) (hp x))
  rw [weight, ← log_le_log_iff (exp_pos _) hw, log_exp,
    log_mul (mul_pos (hq s x) (hq' s x)).ne' (factor_pos ha (p x) (hp x)).ne',
    log_mul (hq s x).ne' (hq' s x).ne']
  unfold price
  linarith only

def leftLoss (q : H → A → ℝ) (s : H) (r : A × A) : ℝ := -log (q s r.1)
def rightLoss (q : H → A → ℝ) (s : H) (r : A × A) : ℝ := -log (q s r.2)
def wideLoss (a : ℕ) (p : A → Fin t → ℝ) (_s : H) (r : A × A) : ℝ :=
  -log (factor a (p r.1)) + -log (factor a (p r.2))

theorem price_sum (next : H → A × A → H) (a : ℕ) (p : A → Fin t → ℝ)
    (q q' : H → A → ℝ) (h : H) (r : Fin m → A × A) :
    along next (fun s z => price a p q q' s z.1 + price a p q q' s z.2) h r =
      along next (leftLoss q) h r + along next (rightLoss q) h r +
      along next (leftLoss q') h r + along next (rightLoss q') h r +
      along next (wideLoss a p) h r := by
  induction m generalizing h with
  | zero => simp [along]
  | succ m ih =>
    simp only [along, ih]
    unfold price leftLoss rightLoss wideLoss
    ring

/-- In the paper m = ℓ - h₀, b is the normalisation exponent times log n with
the Markov allowance included, v = β log n, K = ξ U log(ℓ/h₀) plus a deviation.
The initial term 2m log F counts the new independent draws. The bound includes
the cases a = 0 and t = 0. -/
theorem tail_count [Fintype A] [Nonempty A] (next : H → A × A → H)
    (ha : a ≤ t) (p : A → Fin t → ℝ) (q q' : H → A → ℝ)
    (hp : ∀ x i, 0 < p x i) (hq : ∀ s x, 0 < q s x) (hq' : ∀ s x, 0 < q' s x)
    (h : H) (S : Finset (Fin m → A × A)) {F b v K J : ℝ}
    (hN : ∀ r ∈ S, along next (fun s _ => normalizer (weight a p q q') s) h r ≤
        m * exp (log F + b))
    (h₁ : ∀ r ∈ S, along next (leftLoss q) h r ≤ K)
    (h₂ : ∀ r ∈ S, along next (rightLoss q) h r ≤ K)
    (h₃ : ∀ r ∈ S, along next (leftLoss q') h r ≤ K)
    (h₄ : ∀ r ∈ S, along next (rightLoss q') h r ≤ K)
    (hW : ∀ r ∈ S, along next (wideLoss a p) h r ≤ 2 * m * (a * v) + J) :
    (S.card : ℝ) ≤ exp (2 * m * log F + 2 * m * (b + a * v) + 4 * K + J) := by
  have bound : ∀ r ∈ S,
      along next (fun s z => price a p q q' s z.1 + price a p q q' s z.2) h r ≤
        4 * K + 2 * m * (a * v) + J := by
    intro r hr
    rw [price_sum]
    linarith only [h₁ r hr, h₂ r hr, h₃ r hr, h₄ r hr, hW r hr]
  apply le_trans (paired_count next _ _ (price_bound ha p q q' hp hq hq') h S hN bound)
  exact le_of_eq (congrArg exp (by ring))

/-- Selecting whole cycles provides both the true-answer threshold and the
mean bound for the charge used in the continuation estimate. -/
theorem select_for_tail [DecidableEq A] {C : Finset (Finset A)} {d : ℕ}
    (dis : (C : Set (Finset A)).PairwiseDisjoint id) (len : ∀ c ∈ C, c.card = d)
    (hd : 0 < d) (ha : a ≤ t) (p : A → Fin t → ℝ)
    (hp : ∀ x i, 0 < p x i) (hp' : ∀ x i, p x i ≤ 1)
    {v : ℝ} (hv : 0 < t * v)
    (h : ∑ x ∈ C.biUnion id, -log (∏ i, p x i) ≤ 0.99993 * (t * v) * (C.biUnion id).card) :
    ∃ G ⊆ C, G.card = ⌈0.00001 * (C.biUnion id).card / (d : ℝ)⌉₊ ∧
      0.00001 * (C.biUnion id).card ≤ ((G.biUnion id).card : ℝ) ∧
      (∑ x ∈ G.biUnion id, -log (factor a (p x))) ≤ (G.biUnion id).card * (a * v) ∧
      (∑ x ∈ G.biUnion id, -log (∏ i, p x i)) ≤ (G.biUnion id).card * (t * v) ∧
      ∀ c ∈ G, 0.00004 * d ≤ ((c.filter fun x => exp (-(t * v)) ≤ ∏ i, p x i).card : ℝ) := by
  have pos (x : A) : 0 < ∏ i, p x i := prod_pos fun i _ => hp x i
  have hz (x : A) (_ : x ∈ C.biUnion id) : 0 ≤ -log (∏ i, p x i) :=
    neg_nonneg.mpr (log_nonpos (pos x).le
      (prod_le_one₀ (fun i _ => (hp x i).le) fun i _ => hp' x i))
  obtain ⟨G, hG, ng, cg, hg, hc⟩ :=
    PromoCycles.selectCycles dis len hd (fun x => -log (∏ i, p x i)) hz hv h
  have gbound : ∑ x ∈ G.biUnion id, -log (∏ i, p x i) ≤ (G.biUnion id).card * (t * v) := by
    linarith only [hg, mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) (G.biUnion id).card)]
  refine ⟨G, hG, ng, cg, sum_neg_log_factor_le _ ha p (fun x _ => hp x) v gbound,
    gbound, ?_⟩
  intro c hcg
  refine (hc c hcg).2.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hx', hx''⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx', (le_log_iff_exp_le (pos x)).mp (by linarith only [hx''])⟩

end Six.PromoWide
