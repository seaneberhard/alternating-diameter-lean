import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
The insertion prediction rule in paper.tex, lines 1966–1972 and 3028.
The candidate list consists of tuples, so repeated letters give distinct
positions. A permutation assigns each position its rank of revelation.
-/

noncomputable section
namespace Six.PromoInsert

open Finset Real
variable {h : ℕ} {α : Type*} [DecidableEq α]

/-- Candidate tuples agreeing at all positions of rank less than `k`. -/
def fibre (s : Finset (Fin h → α)) (a : Fin h → α) (σ : Equiv.Perm (Fin h)) (k : ℕ) :=
  s.filter fun u => ∀ j, (σ j).val < k → u j = a j

variable {s : Finset (Fin h → α)} {a : Fin h → α} {σ : Equiv.Perm (Fin h)}

theorem fibre_pos (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) (k : ℕ) :
    0 < ((fibre s a σ k).card : ℝ) := by
  have hm : a ∈ fibre s a σ k := mem_filter.mpr ⟨ha, fun _ _ => rfl⟩
  exact_mod_cast card_pos.mpr ⟨a, hm⟩

theorem fibre_zero (s : Finset (Fin h → α)) (a : Fin h → α) (σ : Equiv.Perm (Fin h)) :
    fibre s a σ 0 = s := by
  ext u
  simp [fibre]

theorem fibre_end (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) :
    fibre s a σ h = {a} := by
  ext u
  rw [mem_singleton, fibre, mem_filter]
  exact ⟨fun hu => funext fun j => hu.2 j (σ j).isLt,
    by rintro rfl; exact ⟨ha, fun _ _ => rfl⟩⟩

theorem fibre_step (s : Finset (Fin h → α)) (a : Fin h → α)
    (σ : Equiv.Perm (Fin h)) (i : Fin h) :
    (fibre s a σ (σ i).val).filter (fun u => u i = a i) =
      fibre s a σ ((σ i).val + 1) := by
  ext u
  simp only [fibre, mem_filter]
  constructor
  · rintro ⟨⟨hu, hbefore⟩, hi⟩
    refine ⟨hu, fun j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with heq | hlt
    · have hji := σ.injective (Fin.ext heq)
      exact hji.symm ▸ hi
    · exact hbefore j hlt
  · rintro ⟨hu, hbefore⟩
    exact ⟨⟨hu, fun j hj => hbefore j (Nat.lt_succ_of_lt hj)⟩,
      hbefore i (Nat.lt_succ_self _)⟩

variable [Fintype α]

/-- An empty conditional list uses the uniform distribution. -/
def conditional (s : Finset (Fin h → α)) (a : Fin h → α) (σ : Equiv.Perm (Fin h))
    (i : Fin h) (b : α) : ℝ :=
  let t := fibre s a σ (σ i).val
  if t.card = 0 then 1 / (Fintype.card α : ℝ)
  else ((t.filter fun u => u i = b).card : ℝ) / t.card

theorem conditional_true (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) (i : Fin h) :
    conditional s a σ i (a i) =
      ((fibre s a σ ((σ i).val + 1)).card : ℝ) / (fibre s a σ (σ i).val).card := by
  have hn : (fibre s a σ (σ i).val).card ≠ 0 := by
    exact_mod_cast (fibre_pos ha σ (σ i).val).ne'
  simp only [conditional, hn, ite_false, fibre_step]

theorem conditional_true_pos (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) (i : Fin h) :
    0 < conditional s a σ i (a i) := by
  rw [conditional_true ha]
  exact div_pos (fibre_pos ha σ _) (fibre_pos ha σ _)

/-- The conditional negative log probabilities telescope for every order. -/
theorem chain_loss (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) :
    (∑ i, -log (conditional s a σ i (a i))) = log s.card := by
  let g : ℕ → ℝ := fun k => log (fibre s a σ k).card
  calc
    _ = ∑ r : Fin h, (g r.val - g (r.val + 1)) := by
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      rw [conditional_true ha, log_div (fibre_pos ha σ _).ne' (fibre_pos ha σ _).ne', neg_sub]
    _ = ∑ k ∈ range h, (g k - g (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k => g k - g (k + 1)) h
    _ = g 0 - g h := sum_range_sub' g h
    _ = _ := by simp [g, fibre_zero, fibre_end ha]

private def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

private theorem avg_const {ι : Type*} [Fintype ι] [Nonempty ι] (x : ℝ) :
    avg (fun _ : ι => x) = x := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']

private theorem sum_avg {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (∑ i, avg (f i)) = avg (fun j => ∑ i, f i j) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm]

private theorem avg_pos {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : 0 < avg f := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hc) (sum_pos (fun i _ => hf i) univ_nonempty)

private theorem neg_log_avg {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : -log (avg f) ≤ avg (fun i => -log (f i)) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _ : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := f)
    (fun _ _ => (inv_pos.mpr hc).le) hw (fun i _ => hf i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  simpa only [avg, sum_neg_distrib, mul_neg] using neg_le_neg hj

/-- Average over all revelation orders, then mix in `ε` of the uniform law. -/
def predict (s : Finset (Fin h → α)) (a : Fin h → α) (ε : ℝ) (i : Fin h) (b : α) : ℝ :=
  (1 - ε) * avg (fun σ => conditional s a σ i b) + ε / Fintype.card α

/-- The unobserved coordinate can be filled with any placeholder. -/
theorem predict_congr {a' : Fin h → α} {i : Fin h} (hprev : ∀ j, j ≠ i → a j = a' j)
    (s : Finset (Fin h → α)) (ε : ℝ) (b : α) :
    predict s a ε i b = predict s a' ε i b := by
  have heq (σ : Equiv.Perm (Fin h)) : fibre s a σ (σ i).val = fibre s a' σ (σ i).val := by
    apply filter_congr
    intro u _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [hprev j (by intro hji; subst j; exact lt_irrefl _ hj)]
  simp only [predict, conditional, heq]

theorem predict_floor (s : Finset (Fin h → α)) (a : Fin h → α) {ε : ℝ}
    (i : Fin h) (b : α) (hε : ε ≤ 1) : ε / Fintype.card α ≤ predict s a ε i b := by
  refine le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hε) ?_)
  unfold avg
  refine mul_nonneg (by positivity) (sum_nonneg fun σ _ => ?_)
  dsimp [conditional]
  split <;> positivity

/-- The log loss charged at one true position after smoothing and averaging. -/
private theorem loss_at (ha : a ∈ s) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (i : Fin h) :
    -log (predict s a ε i (a i)) ≤
      avg (fun σ => -log (conditional s a σ i (a i))) - log (1-ε) := by
  let f := fun σ => conditional s a σ i (a i)
  have hf : ∀ σ, 0 < f σ := fun σ => conditional_true_pos ha σ i
  have havg := avg_pos hf
  have hm := sub_pos.mpr hε₁
  have hle : (1 - ε) * avg f ≤ predict s a ε i (a i) :=
    le_add_of_nonneg_right (div_nonneg hε₀ (by positivity))
  have hl := neg_le_neg (log_le_log (mul_pos hm havg) hle)
  rw [log_mul hm.ne' havg.ne'] at hl
  exact hl.trans (by
    change -(log (1 - ε) + log (avg f)) ≤ avg (fun σ => -log (f σ)) - log (1-ε)
    linarith only [neg_log_avg hf])

/-- Equation (insertloss), paper.tex 1966–1972. The finite alphabet can be
the selected family of letters. Take `ε = 1 / n` and `U = ξ * E(r)`. -/
theorem insert_loss (hh : 0 < h) (ha : a ∈ s) {ε U : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hU : log s.card ≤ U) :
    (∑ i, -log (predict s a ε i (a i))) / h ≤ U / h - log (1-ε) := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hs := sum_le_sum (s := univ) (fun i _ => loss_at ha hε₀ hε₁ i)
  rw [sum_sub_distrib, sum_avg (fun i σ => -log (conditional s a σ i (a i))),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp_rw [chain_loss ha, avg_const] at hs
  rw [div_le_iff₀ hh', sub_mul, div_mul_cancel₀ _ hh'.ne']
  linarith only [hs, hU]

section
variable [Nonempty α]

theorem sum_conditional (s : Finset (Fin h → α)) (a : Fin h → α)
    (σ : Equiv.Perm (Fin h)) (i : Fin h) : (∑ b, conditional s a σ i b) = 1 := by
  let t := fibre s a σ (σ i).val
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases ht : t.card = 0
  · simp only [conditional, show (fibre s a σ (σ i).val).card = 0 from ht, ite_true,
      sum_const, card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hc.ne']
  · have heq : (∑ b : α, ((t.filter fun u => u i = b).card : ℝ)) = t.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s := t) (t := univ)
        (f := fun u => u i) (fun _ _ => mem_univ _)).symm
    have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht
    simp only [conditional, show (fibre s a σ (σ i).val).card ≠ 0 from ht, ite_false]
    rw [← sum_div, heq, div_self ht']

theorem sum_predict (s : Finset (Fin h → α)) (a : Fin h → α) (ε : ℝ) (i : Fin h) :
    (∑ b, predict s a ε i b) = 1 := by
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [predict, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_avg (fun b σ => conditional s a σ i b)]
  simp_rw [sum_conditional, avg_const]
  rw [mul_div_cancel₀ _ hc.ne', mul_one, sub_add_cancel]

end
/-- Reindex all tuples by the same permutation of their positions. -/
def reorder {γ : Type*} (τ : Equiv.Perm (Fin h)) : Equiv.Perm (Fin h → γ) where
  toFun x j := x (τ j)
  invFun x j := x (τ.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

private def reorderRank (τ : Equiv.Perm (Fin h)) : Equiv.Perm (Equiv.Perm (Fin h)) where
  toFun σ := τ.trans σ
  invFun σ := τ.symm.trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

omit [Fintype α] in
theorem fibre_reorder (s : Finset (Fin h → α)) (a : Fin h → α)
    (τ σ : Equiv.Perm (Fin h)) (k : ℕ) :
    fibre (s.map (reorder τ).toEmbedding) (reorder τ a) (τ.trans σ) k =
      (fibre s a σ k).map (reorder τ).toEmbedding := by
  rw [fibre, filter_map, fibre]
  congr 1
  apply filter_congr
  intro u _
  change (∀ j, (σ (τ j)).val < k → u (τ j) = a (τ j)) ↔ _
  constructor
  · intro he j
    obtain ⟨j, rfl⟩ := τ.surjective j
    exact he j
  · intro he j
    exact he (τ j)

theorem conditional_reorder (s : Finset (Fin h → α)) (a : Fin h → α)
    (τ σ : Equiv.Perm (Fin h)) (i : Fin h) (b : α) :
    conditional (s.map (reorder τ).toEmbedding) (reorder τ a) (τ.trans σ) i b =
    conditional s a σ (τ i) b := by
  simp only [conditional, fibre_reorder, filter_map, card_map]
  rfl

/-- Symmetry in the training examples, including ties among letters.
This allows the backwards exposure of the diagonal losses at line 1999. -/
theorem predict_reorder (s : Finset (Fin h → α)) (a : Fin h → α)
    (τ : Equiv.Perm (Fin h)) (ε : ℝ) (i : Fin h) (b : α) :
    predict (s.map (reorder τ).toEmbedding) (reorder τ a) ε i b =
    predict s a ε (τ i) b := by
  unfold predict avg
  rw [← Equiv.sum_comp (reorderRank τ)
    (fun σ => conditional (s.map (reorder τ).toEmbedding) (reorder τ a) σ i b)]
  simp only [show ∀ σ, reorderRank τ σ = τ.trans σ from fun _ => rfl, conditional_reorder]

section
variable {β : Type*} [DecidableEq β]

/-- All preimages of the output tuple by a single common candidate map.
Use the restrictions to the alphabet of the words in the ball. -/
def candidates (B : Finset (α → β)) (y : Fin h → β) : Finset (Fin h → α) :=
  univ.filter fun u => ∃ g ∈ B, ∀ i, g (u i) = y i

omit [DecidableEq α] in
theorem mem_candidates {B : Finset (α → β)} {g : α → β} (hg : g ∈ B)
    (a : Fin h → α) : a ∈ candidates B (g ∘ a) :=
  mem_filter.mpr ⟨mem_univ _, g, hg, fun _ => rfl⟩

omit [DecidableEq α] in
theorem candidates_reorder (B : Finset (α → β)) (y : Fin h → β) (τ : Equiv.Perm (Fin h)) :
    candidates B (reorder τ y) = (candidates B y).map (reorder τ).toEmbedding := by
  ext u
  rw [mem_map_equiv]
  simp only [candidates, mem_filter, mem_univ, true_and]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  constructor
  · intro hy j
    change g (u (τ.symm j)) = y j
    simpa only [reorder, Equiv.coe_fn_mk, Equiv.apply_symm_apply] using hy (τ.symm j)
  · intro hy j
    change g (u j) = y (τ j)
    simpa only [reorder, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply] using hy (τ j)

/-- The fixed-coordinate iid version at lines 3019–3028, with arbitrary
training law, including the uniform law of a chosen subset of the alphabet. -/
theorem iid_insert_loss {B : Finset (α → β)} {g : α → β} (hg : g ∈ B)
    (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {ε U : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hU : ∀ y : Fin h → β, log (candidates B y).card ≤ U) :
    (∑ a : Fin h → α, (∏ j, p (a j)) *
      -log (predict (candidates B (g ∘ a)) a ε i (a i))) ≤ U / h - log (1-ε) := by
  have hh := Nat.zero_lt_of_lt i.isLt
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  let w := fun a : Fin h → α => ∏ j, p (a j)
  let z := fun (a : Fin h → α) (j : Fin h) =>
    -log (predict (candidates B (g ∘ a)) a ε j (a j))
  have hw : ∑ a, w a = 1 := by
    unfold w
    rw [← Fintype.sum_pow, hpsum, one_pow]
  have hsame (j : Fin h) :
      (∑ a, w a * z a i) = ∑ a, w a * z a j := by
    let τ := Equiv.swap i j
    rw [← Equiv.sum_comp (reorder τ) (fun a => w a * z a i)]
    refine sum_congr rfl fun a _ => ?_
    have hw' : w (reorder τ a) = w a := Equiv.prod_comp τ (fun k => p (a k))
    rw [hw']
    have heq : g ∘ reorder τ a = reorder τ (g ∘ a) := rfl
    have hτ : τ i = j := Equiv.swap_apply_left _ _
    dsimp only [z]
    rw [heq, candidates_reorder, predict_reorder]
    change w a * -log (predict (candidates B (g ∘ a)) a ε (τ i) (a (τ i))) = _
    rw [hτ]
  calc
    _ = (∑ j, ∑ a, w a * z a j) / h := by
      simp_rw [← hsame]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hh'.ne']
    _ = ∑ a, w a * ((∑ j, z a j) / h) := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun a _ => by rw [← mul_sum, mul_div_assoc]
    _ ≤ ∑ a, w a * (U / h - log (1-ε)) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hp (a j))
      exact insert_loss hh (mem_candidates hg a) hε₀ hε₁ (hU _)
    _ = _ := by rw [← sum_mul, hw, one_mul]

end

section
variable [Nonempty α]

omit [Nonempty α] in
theorem predict_nonneg (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : 0 ≤ predict s a ε i b :=
  le_trans (div_nonneg hε₀ (by positivity)) (predict_floor s a i b hε₁)

theorem predict_pos (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) : 0 < predict s a ε i b :=
  lt_of_lt_of_le (div_pos hε₀ (by exact_mod_cast Fintype.card_pos)) (predict_floor s a i b hε₁)

theorem predict_le_one (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : predict s a ε i b ≤ 1 := by
  exact le_trans (single_le_sum (s := univ) (f := predict s a ε i)
    (fun x _ => predict_nonneg s a i x hε₀ hε₁) (mem_univ b)) (sum_predict s a ε i).le

/-- The smoothing guarantees a bounded loss even off the true tuple. -/
theorem bounded_loss (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {n : ℝ} (hn : 1 ≤ n) (hc : (Fintype.card α : ℝ) ≤ n) :
    0 ≤ -log (predict s a (1/n) i b) ∧ -log (predict s a (1/n) i b) ≤ 2 * log n := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hc' : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hε₀ : 0 ≤ 1 / n := by positivity
  have hε₁ : 1 / n ≤ 1 := (div_le_iff₀ hn').mpr (by simpa)
  refine ⟨neg_nonneg.mpr (log_nonpos (predict_nonneg s a i b hε₀ hε₁)
    (predict_le_one s a i b hε₀ hε₁)), ?_⟩
  have hlog := neg_le_neg (log_le_log (div_pos (div_pos zero_lt_one hn') hc')
    (predict_floor s a i b hε₁))
  rw [log_div (by positivity) hc'.ne', one_div, log_inv] at hlog
  rw [one_div]
  linarith only [hlog, log_le_log hc' hc]

/-- A threshold `1 / K` on a probability vector permits at most `K` answers. -/
def accepted (s : Finset (Fin h → α)) (a : Fin h → α) (ε : ℝ) (i : Fin h) (K : ℝ) :=
  univ.filter fun b => 1 / K ≤ predict s a ε i b

theorem accepted_card (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h)
    {ε K : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hK : 0 < K) :
    ((accepted s a ε i K).card : ℝ) ≤ K := by
  let T := accepted s a ε i K
  have h : (T.card : ℝ) * (1/K) ≤ 1 := calc
    _ = ∑ _ ∈ T, (1/K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ T, predict s a ε i b := sum_le_sum fun _ hb => (mem_filter.mp hb).2
    _ ≤ ∑ b, predict s a ε i b := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun b _ _ => predict_nonneg s a i b hε₀ hε₁)
    _ = 1 := sum_predict s a ε i
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hK, one_mul] at h
  exact h

/-- Finite success estimate for the narrow list in paper.tex 3028. -/
theorem iid_success {β : Type*} [DecidableEq β] {B : Finset (α → β)} {g : α → β}
    (hg : g ∈ B) (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {ε U K : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hU : ∀ y : Fin h → β, log (candidates B y).card ≤ U)
    (hK : 1 < K) (hrate : U / h - log (1-ε) ≤ 0.99991 * log K) :
    0.00009 ≤ ∑ a : Fin h → α,
      if a i ∈ accepted (candidates B (g ∘ a)) a ε i K then (∏ j, p (a j)) else 0 := by
  let w := fun a : Fin h → α => ∏ j, p (a j)
  let q := fun a : Fin h → α => predict (candidates B (g ∘ a)) a ε i (a i)
  let z := fun a : Fin h → α =>
    if a i ∈ accepted (candidates B (g ∘ a)) a ε i K then w a else 0
  have hw : ∑ a, w a = 1 := by
    unfold w
    rw [← Fintype.sum_pow, hpsum, one_pow]
  have hK' := zero_lt_one.trans hK
  have hbound (a : Fin h → α) : (w a - z a) * log K ≤ w a * -log (q a) := by
    have hw' : 0 ≤ w a := prod_nonneg fun _ _ => hp _
    have hq : 0 < q a := predict_pos _ _ _ _ hε₀ hε₁.le
    unfold z
    split
    · rw [sub_self, zero_mul]
      exact mul_nonneg hw' (neg_nonneg.mpr (log_nonpos hq.le
        (predict_le_one _ _ _ _ hε₀.le hε₁.le)))
    · next hfail =>
        have hf : q a ≤ 1 / K := le_of_not_ge (fun hle =>
          hfail (mem_filter.mpr ⟨mem_univ _, hle⟩))
        have hl := log_le_log hq hf
        rw [one_div, log_inv] at hl
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith only [hl]) hw'
  have hs := (sum_le_sum (s := univ) (fun a _ => hbound a)).trans
    ((iid_insert_loss hg i hp hpsum hε₀.le hε₁ hU).trans hrate)
  rw [← sum_mul, sum_sub_distrib, hw] at hs
  change 0.00009 ≤ ∑ a, z a
  linarith only [le_of_mul_le_mul_right hs (log_pos hK)]

end

section
variable {β : Type*} [DecidableEq β]

/-- Candidate maps are restrictions of ball elements to the training alphabet. -/
def restrictions (e : α ↪ β) (B : Finset (Equiv.Perm β)) : Finset (α → β) :=
  B.image fun g : Equiv.Perm β => g ∘ e

/-- Images of the output tuple under the ball that lie entirely in the alphabet. -/
def imagesIn (e : α ↪ β) (B : Finset (Equiv.Perm β)) (y : Fin h → β) :=
  (B.image fun g : Equiv.Perm β => g ∘ y).filter fun x => ∀ j, ∃ b, e b = x j

omit [DecidableEq α] in
/-- The input-list size bound is precisely the hypothesis on ball images
at lines 1948 and 1972, including when the tuple has repeated entries. -/
theorem candidates_card (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) (y : Fin h → β) :
    (candidates (restrictions e B) y).card = (imagesIn e B y).card := by
  let emb : (Fin h → α) ↪ (Fin h → β) :=
    ⟨fun a => e ∘ a, fun _ _ heq => funext fun j => e.injective (congrFun heq j)⟩
  suffices (candidates (restrictions e B) y).map emb = imagesIn e B y by
    rw [← this, card_map]
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨f, hf, hfy⟩ := (mem_filter.mp hu).2
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    refine mem_filter.mpr ⟨mem_image.mpr ⟨g.symm, hB g hg, ?_⟩, fun j => ⟨u j, rfl⟩⟩
    funext j
    exact g.symm_apply_eq.mpr (hfy j).symm
  · intro hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    choose u hu using he
    refine mem_map.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, g.symm ∘ e,
      mem_image.mpr ⟨g.symm, hB g hg, rfl⟩, ?_⟩, funext hu⟩
    intro j
    exact g.symm_apply_eq.mpr (hu j)

theorem ball_iid_insert_loss (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) {g : Equiv.Perm β} (hg : g ∈ B)
    (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {ε U : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hU : ∀ y : Fin h → β, log (imagesIn e B y).card ≤ U) :
    (∑ a : Fin h → α, (∏ j, p (a j)) *
      -log (predict (candidates (restrictions e B) ((g ∘ e) ∘ a)) a ε i (a i))) ≤
    U / h - log (1-ε) := by
  have hg' : g ∘ e ∈ restrictions e B := mem_image.mpr ⟨g, hg, rfl⟩
  exact iid_insert_loss hg' i hp hpsum hε₀ hε₁ (fun y => by
    rw [candidates_card e B hB]
    exact hU y)

/-- A sufficient finite size condition for the smoothing error to fit
the slack between 0.9999 and 0.99991, as in lines 3019–3028. -/
theorem rate_bound {n K U : ℝ} (hn : 1 < n) (hK : 1 < K) (hh : 0 < h)
    (hlength : U / (0.9999 * log K) ≤ (h : ℝ))
    (hsize : 100000 / (n-1) ≤ log K) :
    U / h - log (1 - 1/n) ≤ 0.99991 * log K := by
  have hn' := zero_lt_one.trans hn
  have hn₁ := sub_pos.mpr hn
  have hlog := log_pos hK
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hU : U / h ≤ 0.9999 * log K := by
    rw [div_le_iff₀ hh', mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 0.9999 * log K)).mp hlength
  have he : 0 < 1 - 1/n := sub_pos.mpr ((div_lt_iff₀ hn').mpr (by simpa))
  have hb := log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv, show (1-1/n)⁻¹ - 1 = 1/(n-1) by field_simp; ring] at hb
  rw [show (100000 : ℝ) / (n-1) = 100000 * (1/(n-1)) by ring] at hsize
  linarith only [hb, hsize, hU]

/-- A true narrow answer is accepted with probability at least 0.00009
for the law on the selected letters, using the original full decoder. -/
theorem narrow_success [Nonempty α] (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) {g : Equiv.Perm β} (hg : g ∈ B)
    (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {n K U : ℝ} (hn : 1 < n) (hK : 1 < K) (hlength : U / (0.9999 * log K) ≤ (h : ℝ))
    (hsize : 100000 / (n-1) ≤ log K)
    (hU : ∀ y : Fin h → β, log (imagesIn e B y).card ≤ U) :
    0.00009 ≤ ∑ a : Fin h → α,
      if a i ∈ accepted (candidates (restrictions e B) ((g ∘ e) ∘ a)) a (1/n) i K
      then (∏ j, p (a j)) else 0 := by
  have hn' := zero_lt_one.trans hn
  have hg' : g ∘ e ∈ restrictions e B := mem_image.mpr ⟨g, hg, rfl⟩
  apply iid_success hg' i hp hpsum (by positivity) ((div_lt_iff₀ hn').mpr (by simpa))
    _ hK (rate_bound hn hK (Nat.zero_lt_of_lt i.isLt) hlength hsize)
  intro y
  rw [candidates_card e B hB]
  exact hU y

end

end Six.PromoInsert
