import Six.PromoCriterion

/-! Finite exclusion of bad training lists, paper.tex 1995–2011 and 3056.
We condition on all wide data and shifts. Their remaining contribution is
the explicit sum of the normalisers, which can be averaged subsequently. -/

noncomputable section

namespace Six.PromoRetention
set_option maxHeartbeats 160000
open Finset Real PromoInsert PromoDecoder PromoRecovery PromoSplit PromoTraining
open PromoRecords PromoWide PromoMeans PromoDiagonal PromoExposure PromoCross PromoKernel
open PromoCriterion

variable {α β θ X : Type*} {s t w h k m a : ℕ}
variable [Fintype X] [Nonempty X]

/-- Concentration on any fixed set of rounds of the two independent lists. -/
theorem two_sample_tail (R : Finset (Fin m)) (f : X → ℝ) {M v ε : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hb : ∑ x, f x ≤ Fintype.card X * v) (hε : 0 ≤ ε) :
    (((univ : Finset (TwoLists m X)).filter fun x =>
       2 * R.card * v + ε ≤ ∑ i ∈ R, (f (x.1 i) + f (x.2 i))).card : ℝ) * ε^2 ≤
      Fintype.card (TwoLists m X) * (R.card * (2*M)^2) := by
  let μ := (∑ x, f x) / Fintype.card X
  have hpos : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 ≤ μ := div_nonneg (sum_nonneg fun x _ => (hf x).1) hpos.le
  have hv : μ ≤ v := (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hb)
  have hM : μ ≤ M := by
    apply (div_le_iff₀ hpos).mpr
    simpa [mul_comm] using sum_le_sum (s := univ) (fun x _ => (hf x).2)
  let V (x : X × X) := f x.1 + f x.2 - 2 * μ
  have hzero : ∑ x, V x = 0 := by
    simp only [V, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, ← mul_sum, μ, Fintype.card_prod, Nat.cast_mul]
    field_simp
    ring
  let D (i : Fin m) (x : TwoLists m X) := V (x.1 i, x.2 i)
  have orth (i j : Fin m) (hij : i < j) : ∑ x, D i x * D j x = 0 := by
    let e : (Fin m → X × X) ≃ TwoLists m X :=
      Equiv.arrowProdEquivProdArrow _ (fun _ => X) (fun _ => X)
    rw [← Equiv.sum_comp e]
    have hs : samples (univ : Finset (X × X)) (Fin m) = univ := by
      ext y; simp [samples]
    have hz := sum_cross_zero univ V hzero i j hij.ne
    rw [hs] at hz
    exact hz
  apply count_deviations R D _ (fun i _ j _ hij => orth i j hij) hε
  · intro x hx
    have hn := (mem_filter.mp hx).2
    simp only [D, V, sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [hn, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) R.card)]
  · intro i _ x
    dsimp only [D, V]
    exact sq_le_sq' (by linarith only [hf (x.1 i), hf (x.2 i), hM])
      (by linarith only [hf (x.1 i), hf (x.2 i), hm])

/-- Fix all auxiliary information except the two narrow lists. -/
structure Fixed (α β θ : Type*) (t w : ℕ) where
  wide : Wide α β θ t w
  s₁ : θ
  s₂ : θ
  g₁ : Equiv.Perm β
  g₂ : Equiv.Perm β

variable [DecidableEq α] [Fintype α] [DecidableEq β]
variable (P : Plan α β θ X s t w h m) (Z : Fixed α β θ t w)

def draw (x : TwoLists m X) : Draw α β θ X t w m :=
  (Z.wide, (Z.s₁,Z.g₁,x.1), (Z.s₂,Z.g₂,x.2))

/-- One wide probability at a true sampled letter, computed before any
of the narrow data are drawn. -/
def wideProb (u : X) (i : Fin t) : ℝ :=
  let a := Z.wide i
  let rows (j : Fin w) := record id P.e (a.2.2 j)
  query P.e P.B P.N Prod.fst (P.τ a.1) (a.2.1 ∘ P.σ a.1)
    (w, fun j => (rows j, rows j)) (record (P.select Z.wide) P.e u)

omit [Nonempty X] [Fintype X] in
theorem wideProb_eq (len : h+k=m) (x : TwoLists m X) (u : X) :
    (decode P len (Equiv.refl β) (draw Z x)).p (record (P.select Z.wide) P.e u) =
      wideProb P Z u := by
  funext i
  let y := (splitAt len P.π (P.code (Equiv.refl β) (draw Z x))).1
  let a := Z.wide i
  let rows (j : Fin w) := record id P.e (a.2.2 j)
  have hs : wideState P.π y i = (w, fun j => (rows j, rows j)) := by
    refine Prod.ext rfl ?_
    funext j
    simp only [wideState, y, splitAt, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  dsimp only [decode, Plan.decoder, actual, score]
  rw [hs]
  rfl

omit [Nonempty X] [Fintype X] in
theorem wideProb_bounds [Nonempty α] (hN : 1 < P.N) (hc : (Fintype.card α:ℝ) ≤ P.N)
    (u : X) (i : Fin t) :
    0 < wideProb P Z u i ∧ wideProb P Z u i ≤ 1 ∧ -log (wideProb P Z u i) ≤ 2 * log P.N := by
  have he : 1/P.N ≤ 1 := (div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le)
  have hp : 0 < P.N := zero_lt_one.trans hN
  exact ⟨query_pos _ _ hN _ _ _ _ _, predict_le_one _ _ _ _ (by positivity) he,
    (bounded_loss _ _ _ _ hN.le hc).2⟩

lemma rounds_size (len : h+k=m) : (rounds h m).card = k := by
  have eq : rounds h m = univ.image (fun i : Fin k => (⟨h+i.val, by omega⟩ : Fin m)) := by
    ext i
    simp only [rounds, mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
    constructor
    · intro hi
      exact ⟨⟨i.val-h, by omega⟩, Nat.add_sub_of_le hi⟩
    · rintro ⟨j,hj⟩
      omega
  rw [eq, card_image_of_injective _ (fun _ _ he =>
    Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val m) he))), card_univ, Fintype.card_fin]

def cost (a : ℕ) (x : TwoLists m X) : ℝ :=
  let f (u : X) := -log (factor a (wideProb P Z u))
  ∑ i ∈ rounds h m, (f (x.1 i) + f (x.2 i))

variable [Nonempty α] [Fintype β]

omit [Fintype β] in
theorem cost_tail (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N)
    (hc : (Fintype.card α:ℝ) ≤ P.N) {v ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∑ u, -log (∏ i, wideProb P Z u i) ≤ Fintype.card X * (t * v)) :
    (((univ : Finset (TwoLists m X)).filter fun x => 2 * k * (a * v) + ε ≤ cost P Z a x).card : ℝ)
      * ε^2 ≤ Fintype.card (TwoLists m X) * (k * (2 * (a * (2 * log P.N)))^2) := by
  let f (u : X) := -log (factor a (wideProb P Z u))
  have he := wideProb_bounds P Z hN hc
  have hf (u) : 0 ≤ f u ∧ f u ≤ a * (2 * log P.N) :=
    neg_log_factor_bounds ha _ (fun i => (he u i).1)
      (fun i => (he u i).2.1) _ (fun i => (he u i).2.2)
  have hb := sum_neg_log_factor_le univ ha (wideProb P Z) (fun u _ i => (he u i).1) v
    (by rw [card_univ]; exact hv)
  rw [card_univ] at hb
  have ht := two_sample_tail (rounds h m) f hf hb hε
  rw [rounds_size len] at ht
  exact ht

def normalCost (len : h+k=m) (a : ℕ) (x : TwoLists m X) : ℝ :=
  let D := decode P len (Equiv.refl β) (draw Z x)
  let r := both (P.code (Equiv.refl β) (draw Z x))
  ∑ i ∈ rounds h m, normalizer (weight a D.p D.q₁ D.q₂) (view D.pad i.val r)

omit [Fintype X] [Nonempty X] [Nonempty α] in
lemma passes_unmasked (len : h+k=m) (a : ℕ) (F b v J : ℝ) (x : TwoLists m X) :
    (decode P len (Equiv.refl β) (draw Z x)).passes h k a F b v J
        (both (P.code (Equiv.refl β) (draw Z x))) ↔
      normalCost P Z len a x ≤ k * exp (log F + b) ∧ cost P Z a x ≤ 2 * k * (a * v) + J := by
  let D := decode P len (Equiv.refl β) (draw Z x)
  let r := both (P.code (Equiv.refl β) (draw Z x))
  have eq : (∑ i ∈ rounds h m, wideLoss a D.p (view D.pad i.val r) (r i)) = cost P Z a x := by
    unfold cost
    refine sum_congr rfl fun i _ => ?_
    let A := record (P.select Z.wide) P.e
    change -log (factor a (D.p (A (x.1 i)))) + -log (factor a (D.p (A (x.2 i)))) = _
    dsimp only [D,A]
    rw [wideProb_eq, wideProb_eq]
  unfold Decoder.passes
  rw [eq]
  rfl

private theorem exc_count {A : Type*} [Fintype A] [DecidableEq A]
    (S D C : Finset A) (z : A → ℝ) {b : ℝ}
    (hb : 0 < b) (hz : ∀ x, 0 ≤ z x)
    (h : ∀ x ∈ S, x ∉ D → x ∉ C → b ≤ z x) :
    (S.card:ℝ) ≤ D.card + (C.card:ℝ) + (∑ x, z x) / b := by
  let N := univ.filter fun x => b ≤ z x
  have sub : S ⊆ D ∪ C ∪ N := by
    intro x hx
    by_cases hd : x ∈ D
    · exact mem_union_left _ (mem_union_left _ hd)
    by_cases hc : x ∈ C
    · exact mem_union_left _ (mem_union_right _ hc)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h x hx hd hc⟩)
  have ub := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le D C) le_rfl))
  have hN : (N.card : ℝ) ≤ (∑ x, z x) / b := by
    rw [le_div_iff₀ hb, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hz x)
  have ue := Nat.cast_le (α := ℝ) |>.mpr ub
  rw [Nat.cast_add, Nat.cast_add] at ue
  exact ue.trans (add_le_add le_rfl hN)

omit [Fintype X] [Nonempty X] in
theorem normal_nonneg (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N) (x : TwoLists m X) :
    0 ≤ normalCost P Z len a x := by
  let D := decode P len (Equiv.refl β) (draw Z x)
  have hp (u i) : 0 < D.p u i := score_pos P hN _ _ u i
  have h₁ (s y) : 0 < D.q₁ s y :=
    query_pos D.e D.B (show 1 < D.N from hN) _ _ _ _ _
  have h₂ (s y) : 0 < D.q₂ s y :=
    query_pos D.e D.B (show 1 < D.N from hN) _ _ _ _ _
  have hw (s y) : 0 ≤ weight a D.p D.q₁ D.q₂ s y :=
    (mul_pos (mul_pos (h₁ s y) (h₂ s y)) (factor_pos ha _ (hp y))).le
  unfold normalCost
  exact sum_nonneg fun _ _ => sum_nonneg fun y _ => hw _ y

def allowance (U N ε : ℝ) (m h k : ℕ) := U * log ((m:ℝ)/h) - k * log (1-1/N) + 2*ε

open scoped Classical in
/-- Explicit failure count for the mask-independent test. All non-normaliser
terms are bounded conditionally on fixed wide data, shifts and narrow words.
The final term is linear in the sum of normalisers for subsequent averaging. -/
theorem failed_count [DecidableEq X] (len : h+k=m) (hh : 0 < h) (hk : 0 < k)
    (ha : a ≤ t) (hN : 1 < P.N) (hc : (Fintype.card α:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U v ε : ℝ} (F b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn P.e P.B y).card ≤ U)
    (hv : ∑ u, -log (∏ i, wideProb P Z u i) ≤ Fintype.card X * (t * v)) :
    (((univ : Finset (TwoLists m X)).filter fun x =>
      ¬ (actual P).Good len a F b v (allowance U P.N ε m h k) ε
        (Equiv.refl β) (draw Z x)).card : ℝ) ≤
      4 * Fintype.card (TwoLists m X) * (k * (2 * log P.N)^2) / ε^2 +
      Fintype.card (TwoLists m X) * (k * (2 * (a * (2 * log P.N)))^2) / ε^2 +
      (∑ x, normalCost P Z len a x) / (k * exp (log F+b)) := by

  let K := allowance U P.N ε m h k
  let L₁ : Loss X := trainingLoss (P.τ Z.s₁ ∘ P.select Z.wide) P.e P.B Z.g₁ P.N
  let L₂ : Loss X := trainingLoss (P.τ Z.s₂ ∘ P.select Z.wide) P.e P.B Z.g₂ P.N
  let D := (univ : Finset (TwoLists m X)).filter fun x =>
    x ∈ failed (rounds h m) L₁ K ∨ x.swap ∈ failed (rounds h m) L₂ K
  let C := (univ : Finset (TwoLists m X)).filter fun x =>
    2 * k * (a * v) + ε ≤ cost P Z a x
  have ht := four_losses (P.τ Z.s₁ ∘ P.select Z.wide) (P.τ Z.s₂ ∘ P.select Z.wide)
    P.e P.B hB hg hg' hc hN hε.le hh (show h ≤ m by omega) hU himages
  rw [rounds_size len] at ht
  have hd : (D.card:ℝ) ≤ 4 * Fintype.card (TwoLists m X) * (k * (2 * log P.N)^2) / ε^2 :=
    (le_div_iff₀ (sq_pos_of_pos hε)).mpr ht
  have hw := (le_div_iff₀ (sq_pos_of_pos hε)).mpr (cost_tail P Z len ha hN hc hε.le hv)
  refine le_trans (exc_count _ D C (normalCost P Z len a) (by positivity)
     (normal_nonneg P Z len ha hN) ?_) (add_le_add (add_le_add hd hw) le_rfl)
  intro x hx hD hC
  have hx' := (mem_filter.mp hx).2
  have hl := not_or.mp (show ¬(x ∈ failed (rounds h m) L₁ K ∨ x.swap ∈ failed (rounds h m) L₂ K)
    from fun h => hD (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hcost : cost P Z a x ≤ 2 * k * (a*v) + ε :=
    (not_le.mp (fun h => hC (mem_filter.mpr ⟨mem_univ _,h⟩))).le
  exact le_of_not_ge (fun h => hx' ⟨hg,hg',hl.1,hl.2,
    (passes_unmasked P Z len a F b v ε x).mpr ⟨h,hcost⟩⟩)

open scoped Classical in
/-- A nonempty simultaneous retained set as soon as the explicit finite error
bound is smaller than the number of samples. The same lists then work against
every hidden mask. -/
theorem exists_good [DecidableEq X] (len : h+k=m) (hh : 0 < h) (hk : 0 < k)
    (ha : a ≤ t) (hN : 1 < P.N) (hc : (Fintype.card α:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U v ε : ℝ} (F b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn P.e P.B y).card ≤ U)
    (hv : ∑ u, -log (∏ i, wideProb P Z u i) ≤ Fintype.card X * (t * v))
    (hbudget :
      4 * Fintype.card (TwoLists m X) * (k * (2 * log P.N)^2) / ε^2 +
      Fintype.card (TwoLists m X) * (k * (2 * (a * (2 * log P.N)))^2) / ε^2 +
      (∑ x, normalCost P Z len a x) / (k * exp (log F+b)) < Fintype.card (TwoLists m X)) :
    ∃ x : TwoLists m X, ∀ M, (actual P).Good len a F b v (allowance U P.N ε m h k)
      ε M (draw Z x) := by
  have ht := (failed_count P Z len hh hk ha hN hc hB hg hg' F b hε hU himages hv).trans_lt hbudget
  let ok : TwoLists m X → Prop := fun x =>
    (actual P).Good len a F b v (allowance U P.N ε m h k) ε (Equiv.refl β) (draw Z x)
  have ex : ∃ x, ok x := by
    by_contra! he
    have hall : (univ.filter fun x => ¬ ok x) = univ := filter_true_of_mem fun x _ => he x
    change (((univ : Finset (TwoLists m X)).filter fun x => ¬ ok x).card : ℝ) <
      Fintype.card (TwoLists m X) at ht
    rw [hall, card_univ] at ht
    exact lt_irrefl _ ht
  obtain ⟨x,hx⟩ := ex
  exact ⟨x, fun M => (good_iff P len a F b v _ ε M (draw Z x)).mpr hx⟩

#print axioms failed_count
#print axioms exists_good

end Six.PromoRetention
