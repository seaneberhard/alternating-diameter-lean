import Six.PromoSplit

/-! Initial lists and total training-record counts, paper.tex 1312–1316,
1950–1958 and 3058–3076. The fixed header includes the shifts and all Q.
The concatenated initial entries comprise both narrow beginnings and all
the wide lists. Only one ball-image bound is used. -/

noncomputable section

namespace Six.PromoPrefix
open Finset Real PromoInsert PromoDecoder PromoTraining

variable {s h k m t a : ℕ} {α β X : Type*}

/-- A uniform bound on the cardinalities of the fibres of f. -/
theorem count_fibres {A C : Type*} [DecidableEq C] (S : Finset A) (T : Finset C)
    (f : A → C) (hf : ∀ x ∈ S, f x ∈ T) {K : ℝ}
    (hk : ∀ c ∈ T, ((S.filter fun x => f x = c).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ T.card * K := by
  rw [card_eq_sum_card_fiberwise (s := S) (t := T) (f := f) hf, Nat.cast_sum,
    ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hk

variable [DecidableEq β] [Fintype α]

/-- A bound for injective tuples extends to all tuples by dropping repeated
positions. Range membership ensures every kept entry was actually observed. -/
theorem repeated (e : α ↪ β) (B : Finset (Equiv.Perm β)) {U : ℝ} (y : Fin s → β)
    (hU : ∀ l ≤ s, ∀ z : Fin l ↪ β, log (imagesIn e B z).card ≤ U) :
    ((imagesIn e B y).card : ℝ) ≤ exp U := by
  let T := univ.image y
  let E := Fintype.equivFin T
  let z : Fin (Fintype.card T) ↪ β := E.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hs : Fintype.card T ≤ s := by
    rw [Fintype.card_coe]
    simpa using (card_image_le (s := (univ : Finset (Fin s))) (f := y))
  let r (i : Fin s) := E ⟨y i, mem_image_of_mem _ (mem_univ _)⟩
  have hz (i : Fin s) : z (r i) = y i := by simp [z, r]
  have sub : imagesIn e B y ⊆ (imagesIn e B z).image (fun v => v ∘ r) := by
    intro x hx
    obtain ⟨hx, hm⟩ := mem_filter.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨g ∘ z, mem_filter.mpr ⟨mem_image.mpr ⟨g,hg,rfl⟩, ?_⟩, ?_⟩
    · intro j
      have hj : z j ∈ T := (E.symm j).property
      obtain ⟨i,_,hi⟩ := mem_image.mp hj
      simpa only [Function.comp_apply, hi] using hm i
    · funext i
      simp only [Function.comp_apply, hz]
  exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans
    ((le_exp_log _).trans (exp_le_exp.mpr (hU _ hs z)))

variable [Fintype β]

/-- Conditional on Q and the coordinate shifts, one common g serves the whole
concatenation. In paper.tex 1314 g is Y₁ and σ i is the shift difference. -/
theorem initial_count (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B)
    (Q : β → β) (σ : Fin s → Equiv.Perm α)
    (S : Finset (Fin s → Letter α β))
    (hS : ∀ x ∈ S, ∃ g ∈ B, ∀ i, g (e (σ i (x i).1)) = Q (x i).2)
    {U : ℝ} (hU : ∀ l ≤ s, ∀ z : Fin l ↪ β, log (imagesIn e B z).card ≤ U) :
    (S.card : ℝ) ≤ (Fintype.card β : ℝ)^s * exp U := by
  have hpow : ((univ : Finset (Fin s → β)).card : ℝ) = (Fintype.card β : ℝ)^s := by simp
  rw [← hpow]
  apply count_fibres S univ (fun x i => (x i).2) (fun _ _ => mem_univ _)
  intro y _
  refine le_trans (Nat.cast_le.mpr ?_) (repeated e B (Q ∘ y) hU)
  rw [← candidates_card e B hB]
  apply card_le_card_of_injOn (fun x i => σ i (x i).1)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨g,hg,hxg⟩ := hS x hx
    refine mem_filter.mpr ⟨mem_univ _, g ∘ e, mem_image.mpr ⟨g,hg,rfl⟩, ?_⟩
    intro i
    exact (hxg i).trans (congrArg Q (congrFun he i))
  · intro x hx x' hx' he
    funext i
    exact Prod.ext ((σ i).injective (congrFun he i))
      (congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm) i)

abbrev Training (α β : Type*) (s k : ℕ) :=
  (Fin s → Letter α β) × (Fin k → Round α β)

variable [DecidableEq α] [Nonempty α] [Nonempty β]

/-- Complete count for a fixed header of shifts and recorded words, with
s = 2h₀ + tℓβ and k = ℓ - h₀. The decoder of the narrow tail may depend
on the entire beginning, including the known wide pairs. -/
theorem training_count (X : Type*) [Fintype X] (len : h+k=m) (ha : a ≤ t)
    (e : α ↪ β) (B : Finset (Equiv.Perm β)) (hB : ∀ g ∈ B, g.symm ∈ B)
    (Q : β → β) (σ : Fin s → Equiv.Perm α) (D : (Fin s → Letter α β) → Decoder α β m t)
    (S : Finset (Training α β s k)) {U F b v K J : ℝ}
    (hN : ∀ x ∈ S.image Prod.fst, 1 < (D x).N)
    (hp : ∀ x ∈ S.image Prod.fst, ∀ y i, 0 < (D x).p y i)
    (hhead : ∀ x ∈ S, ∃ g ∈ B, ∀ i, g (e (σ i (x.1 i).1)) = Q (x.1 i).2)
    (hretain : ∀ x ∈ S, (D x.1).retained X len a F b v K J x.2)
    (hU : ∀ l ≤ s, ∀ z : Fin l ↪ β, log (imagesIn e B z).card ≤ U) :
    (S.card : ℝ) ≤ (Fintype.card β : ℝ)^s * exp U *
      exp (2 * k * log F + 2 * k * (b + a * v) + 4 * K + J) := by
  have hi : ((S.image Prod.fst).card : ℝ) ≤ (Fintype.card β : ℝ)^s * exp U := by
    apply initial_count e B hB Q σ _ _ hU
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact hhead r hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (exp_pos _).le)
  apply count_fibres S _ Prod.fst (fun _ hx => mem_image_of_mem _ hx)
  intro x hx
  let R := S.filter fun r => r.1 = x
  have hinj : Set.InjOn Prod.snd (R : Set (Training α β s k)) := by
    intro l hl r hr he
    exact Prod.ext ((mem_filter.mp hl).2.trans (mem_filter.mp hr).2.symm) he
  change (R.card : ℝ) ≤ _
  rw [← card_image_of_injOn hinj]
  apply (D x).retained_count X (hN x hx) (hp x hx) ha len
  intro tail ht
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,he⟩ := mem_filter.mp hr
  rw [← he]
  exact hretain r hr

/-- Dividing out the training draws gives the initial-letter charge and the
tail charge, with the exact finite overhead from sampling on H. -/
theorem training_fee {T n F H U b v K J : ℝ} {w : ℕ} (a : ℕ)
    (hn : 0 < n) (hF : 0 < F) (hH : 0.00001 * F ≤ H)
    (hs : s = 2*h + w) (hm : h+k=m)
    (hc : T ≤ n^s * exp U * exp (2 * k * log F + 2 * k * (b + a * v) + 4 * K + J)) :
    T / (H^(2*m) * F^w) ≤ exp (U + s * (log n - log F) +
      2 * k * (b + a * v) + 4 * K + J + 2 * m * log 100000) := by
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  rw [div_le_iff₀ (by positivity : 0 < H^(2*m) * F^w)]
  apply hc.trans
  have hf : log F - log 100000 ≤ log H := by
    rw [← log_div hF.ne' (by norm_num : (100000:ℝ) ≠ 0)]
    exact log_le_log (by positivity) (by linarith only [hH])
  rw [← log_le_log_iff (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  simp only [log_exp, log_pow]
  rw [hs, ← hm]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hf (show (0:ℝ) ≤ 2*((h:ℝ)+k) by positivity)]

open PromoSplit PromoRecovery
variable {θ : Type*} [DecidableEq θ] {w : ℕ}

/-- Occupied training records, including all headers. The condition Good concerns
the individual draws, not the size of the set S. All retained masks can be
counted simultaneously, without charging for the number of possible masks. -/
theorem occupied_count [Fintype X] (P : Plan α β θ X s t w h m)
    (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (hp : ∀ c x y i, 0 < P.wide c x y i)
    (S : Finset (Recorded α β θ t w m)) {U F b v K J : ℝ}
    (hS : ∀ r ∈ S, ∃ M z, P.Good len a F b v K J M z ∧ P.code M z = r)
    (hU : ∀ l ≤ s, ∀ z : Fin l ↪ β, log (imagesIn P.e P.B z).card ≤ U) :
    (S.card : ℝ) ≤ (S.image header).card * ((Fintype.card β : ℝ)^s * exp U *
      exp (2 * k * log F + 2 * k * (b + a * v) + 4 * K + J)) := by
  apply count_fibres S _ header (fun _ hx => mem_image_of_mem _ hx)
  intro c _
  let R := S.filter fun r => header r = c
  have hi : Set.InjOn (splitAt len P.π) (R : Set (Recorded α β θ t w m)) := by
    intro x hx y hy he
    exact split_injective len P.π ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  change (R.card : ℝ) ≤ _
  rw [← card_image_of_injOn hi]
  refine training_count X len ha P.e P.B hB c.2.1.2 (fun _ => P.τ c.2.1.1)
    (P.decoder c) _ (fun _ _ => hN) (fun x _ => hp c x) ?_ ?_ hU
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    obtain ⟨M,z,hz,rfl⟩ := hS r hr
    rw [← hc]
    exact ⟨z.2.1.2.1, hz.1, shared_header len P.π P.e P.σ P.τ P.restrict M P.select z⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    obtain ⟨M,z,hz,rfl⟩ := hS r hr
    rw [← hc]
    exact P.retained hz

/-- Every header contains t wide and two narrow shift-word pairs. -/
def pool (A : Finset (θ × Equiv.Perm β)) (t : ℕ) : Finset (Header β θ t) :=
  (Fintype.piFinset fun _ : Fin t => A) ×ˢ (A ×ˢ A)

omit [DecidableEq β] [Fintype β] [Nonempty β] [DecidableEq θ] in
theorem pool_size (A : Finset (θ × Equiv.Perm β)) (t : ℕ) :
    (pool A t).card = A.card^(t+2) := by
  simp [pool, Fintype.card_piFinset, pow_add, sq]

variable {ι R : Type*}

/-- The second tuple entry only depends on the hidden word after fixing
both masks. In the application it is the inverse image of the second mask. -/
def batch (P : Plan α β θ X s t w h m) (M : ι → Equiv.Perm β) (extra : ι → R)
    (z : ι × Draw α β θ X t w m) : Recorded α β θ t w m × R :=
  (P.code (M z.1) z.2, extra z.1)

omit [DecidableEq β] [Fintype β] [Nonempty β] [DecidableEq θ]
    [DecidableEq α] [Fintype α] [Nonempty α] in
theorem batch_recovers (P : Plan α β θ X s t w h m) (M : ι → Equiv.Perm β) (extra : ι → R)
    (W : Finset ι) (G : Finset (Draw α β θ X t w m)) :
    PromoFibre.Recovers W G (batch P M extra) := by
  intro u _ x _ x' _ he
  exact encode_injective P.e P.σ (M u) P.select (congrArg Prod.fst he)

open scoped Classical in
/-- For one fixed pair of masks, derive precisely the occupied-record and
recovery hypotheses for the mean reciprocal estimate. The spare term |D|
covers all abandoned draws, including a mask abandoned in its entirety. -/
theorem batch_bound [DecidableEq R] [Fintype R] [Fintype X]
    (P : Plan α β θ X s t w h m)
    (M : ι → Equiv.Perm β) (extra : ι → R) (W : Finset ι)
    (D G : Finset (Draw α β θ X t w m))
    (A : Finset (θ × Equiv.Perm β))
    (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (hp : ∀ c x y i, 0 < P.wide c x y i)
    {U F b v K J rate : ℝ}
    (hG : ∀ u ∈ W, ∀ z ∈ G, P.Good len a F b v K J (M u) z)
    (hpool : ∀ u ∈ W, ∀ z ∈ G, header (P.code (M u) z) ∈ pool A t)
    (hU : ∀ l ≤ s, ∀ z : Fin l ↪ β, log (imagesIn P.e P.B z).card ≤ U)
    (hroom :
      (A.card:ℝ)^(t+2) * ((Fintype.card β : ℝ)^s * exp U *
        exp (2 * k * log F + 2 * k * (b + a * v) + 4 * K + J)) * Fintype.card R +
        D.card ≤ rate * (W.card * (D.card : ℝ))) :
    PromoFibre.Recovers W G (batch P M extra) ∧
    (((W ×ˢ G).image (batch P M extra)).card : ℝ) + (D \ G).card ≤
      rate * (W.card * (D.card : ℝ)) := by
  refine ⟨batch_recovers P M extra W G, ?_⟩
  let C := fun z : ι × Draw α β θ X t w m => P.code (M z.1) z.2
  let S := (W ×ˢ G).image C
  have hs : ∀ r ∈ S, ∃ L z, P.Good len a F b v K J L z ∧ P.code L z = r := by
    intro r hr
    obtain ⟨⟨u,z⟩, hz, rfl⟩ := mem_image.mp hr
    obtain ⟨hu,hz⟩ := mem_product.mp hz
    exact ⟨M u,z,hG u hu z hz,rfl⟩
  have hh : S.image header ⊆ pool A t := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    obtain ⟨⟨u,z⟩,hz,rfl⟩ := mem_image.mp hr
    exact hpool u (mem_product.mp hz).1 z (mem_product.mp hz).2
  have hb := occupied_count P len ha hN hB hp S hs hU
  have he : (((S.image header).card):ℝ) ≤ (A.card:ℝ)^(t+2) := by
    have hz := card_le_card hh
    rw [pool_size] at hz
    exact_mod_cast hz
  have hs' := hb.trans (mul_le_mul_of_nonneg_right he (by positivity))
  have sub : (W ×ˢ G).image (batch P M extra) ⊆ S ×ˢ (univ : Finset R) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_image_of_mem C hz, mem_univ _⟩
  have bound := Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
  rw [card_product, card_univ, Nat.cast_mul] at bound
  exact (add_le_add (bound.trans (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)))
    (Nat.cast_le.mpr (card_le_card sdiff_subset))).trans hroom

#print axioms batch_bound
#print axioms Six.PromoCross.four_losses
#print axioms Six.PromoFibre.reciprocal
#print axioms Six.PromoShift.shifted_normalizer
#print axioms Six.PromoShift.shifted_list
#print axioms Six.PromoCycles.choose_for_wide
#print axioms Six.PromoMeans.count_shifted_factor_tail
#print axioms Six.PromoInsert.narrow_success
#print axioms Six.PromoMask.retained_mask

end Six.PromoPrefix
