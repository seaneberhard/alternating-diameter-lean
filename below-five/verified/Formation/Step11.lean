import Formation.Relative
import Formation.Step10
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/PromoPrefix.lean -/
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
end
end

section
/- Six/PromoMoment.lean -/
/-! Inserting the retained training records into the tuple correlation bound,
paper.tex 781–798, 840–865, 1950–2011 and 3042–3076. -/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentGram Six.MomentTrace Six.MomentFinish Six.PromoFibre
open Six.PromoCriterion Six.PromoKernel Six.PromoSplit Six.PromoRecovery Six.PromoPrefix
open scoped Classical
namespace Six.PromoMoment
set_option maxHeartbeats 300000

variable {n i j k q h : ℕ} {s t w r m l a : ℕ} {X θ : Type}
    [Fintype X] [DecidableEq θ] {B E : Finset (A n)}

abbrev Aux (F : Finset (Fin n)) (θ X : Type) (t w m : ℕ) :=
  Draw F (Fin n) θ X t w m

abbrev Record (n : ℕ) (F : Finset (Fin n)) (θ : Type) (t w m j : ℕ) :=
  Recorded F (Fin n) θ t w m × Tuples n j

def hidden (v x : A n) : Equiv.Perm (Fin n) := x.val⁻¹ * v.val

def code (F : Finset (Fin n)) (P : Plan F (Fin n) θ X s t w r m)
    (y : Tuples n j) (v : A n) :
    A n × Aux F θ X t w m → Record n F θ t w m j :=
  batch (actual P) (hidden v) (fun x => x⁻¹ • y)

def keep (F : Finset (Fin n)) (P : Plan F (Fin n) θ X s t w r m)
    (D : Finset (Aux F θ X t w m)) (len : r+l=m) (a : ℕ) (b v K J : ℝ) :
    Finset (Aux F θ X t w m) :=
  D.filter fun z => (actual P).Good len a F.card b v K J (Equiv.refl (Fin n)) z

/-- Conditional correlation estimate with an explicit record map, independent
initial and second masks, and a mask-independent retained set. The caller
supplies the group, mixing, image, header, and numerical scale estimates. -/
theorem joint_training
    (F : Finset (Fin n)) [Nonempty F] [NeZero n]
    (sc : MomentMarkers.Scale n F.card i k h q) (hj : h+j=k)
    (Y : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids Y u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hlow : 11112 ≤ (q:ℝ)) (hhigh : (q:ℝ) ≤ 0.097 * (k:ℝ))
    (μ : Babai.Law B) (ν : Babai.Law E) (W : Finset (A n)) (D : Finset (Aux F θ X t w m))
    (hW : W.Nonempty) (hD : D.Nonempty)
    (P : Plan F (Fin n) θ X s t w r m) (len : r+l=m) (ha : a ≤ t)
    (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (θ × Equiv.Perm (Fin n))) {U : ℝ} (b v K J : ℝ)
    (hpool : ∀ y ∈ E, ∀ x ∈ W, ∀ z ∈ keep F P D len a b v K J,
       header (P.code (hidden y x) z) ∈ PromoPrefix.pool C t)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : (C.card:ℝ)^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * l * log F.card + 2 * l * (b + a * v) + 4 * K + J)) * (n.descFactorial j) +
        D.card ≤ (n:ℝ)^(-0.094*(k:ℝ)) * (W.card * (D.card:ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n:ℝ)^(0.677:ℝ))
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k))
    (hm : ν.Mixes (Tuples n (2*i)) (MomentMarkers.precision n k)) :
    meanSquare F Y u μ ν W D (fun _ _ => keep F P D len a b v K J) (code F P) ≤
      base n F.card i j * (n:ℝ)^(-0.3229*(q:ℝ)) := by
  refine joint_estimate F sc hj Y hu norm off hpref hlow hhigh μ ν W D hW hD
    _ _ (fun _ _ _ => filter_subset _ _) ?_ ?_ hsep mix hm
  · intro y z _
    exact batch_recovers (actual P) (hidden z) (fun x => x⁻¹ • y) W _
  · intro y z hz
    have good : ∀ x ∈ W, ∀ d ∈ keep F P D len a b v K J,
        (actual P).Good len a F.card b v K J (hidden z x) d := by
      intro x _ d hd
      exact (good_iff P len a F.card b v K J _ _).mpr (mem_filter.mp hd).2
    convert (batch_bound (actual P) (hidden z) (fun x => x⁻¹ • y) W D
      (keep F P D len a b v K J) C len ha hN hB (score_pos P hN) good
      (hpool z hz) hU (by simpa only [Fintype.card_fin, tuple_card] using hroom)).2 using 1
    congr 4
    exact Subsingleton.elim _ _

#print axioms joint_training

end Six.PromoMoment
end
end

section
/- Six/PromoLate.lean -/
/-! Late marker comparison for the actual masked training records, paper.tex
1584–1592, 2502–2505 and 3230. -/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentGram Six.MomentTrace Six.MomentFinish Six.PromoFibre
open Six.PromoCriterion Six.PromoKernel Six.PromoSplit Six.PromoRecovery Six.PromoPrefix
open Six.PromoMoment
open scoped Classical
namespace Six.PromoLate
set_option maxHeartbeats 300000

variable {n i j k q h : ℕ} {s t w r m l a : ℕ} {X θ : Type}
    [Fintype X] [DecidableEq θ] {B E : Finset (A n)}

theorem joint_late
    (F : Finset (Fin n)) [Nonempty F] [NeZero n]
    (Y : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids Y u)
    (hn : 10 ≤ (n:ℝ)) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hlow : 10000 ≤ (q:ℝ))
    (μ : Babai.Law B) (ν : Babai.Law E) (W : Finset (A n)) (D : Finset (Aux F θ X t w m))
    (hW : W.Nonempty) (hD : D.Nonempty)
    (P : Plan F (Fin n) θ X s t w r m) (len : r+l=m) (ha : a ≤ t)
    (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (θ × Equiv.Perm (Fin n))) {U : ℝ} (b v K J : ℝ)
    (hpool : ∀ y ∈ E, ∀ x ∈ W, ∀ z ∈ keep F P D len a b v K J,
       header (P.code (hidden y x) z) ∈ PromoPrefix.pool C t)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : (C.card:ℝ)^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * l * log F.card + 2 * l * (b + a * v) + 4 * K + J)) * (n.descFactorial j) +
        D.card ≤ (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card:ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n:ℝ)^(0.545:ℝ))
    (cheap : MomentWideTrace.Cheap k F Y u μ ν) :
    meanSquare F Y u μ ν W D (fun _ _ => keep F P D len a b v K J) (code F P) ≤
      base n F.card i j * (n:ℝ)^(-0.4544*(q:ℝ)) := by
  have hj : j ≤ n := by
    have one : (1:ℝ) ≤ n := by linarith only [hn]
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.cast_le.mpr (Nat.le_add_left j i)).trans
      (hpref.trans (rpow_le_self_of_one_le one (by norm_num))))
  have : Nonempty (Tuples n j) := ⟨Fin.castLEEmb hj⟩
  let G := fun (_ : Tuples n j) (_ : A n) => keep F P D len a b v K J
  have hkeep : ∀ y z, z ∈ E → G y z ⊆ D := fun _ _ _ => filter_subset _ _
  have hrec : ∀ y z, z ∈ E → Recovers W (G y z) (code F P y z) :=
    fun y z _ => batch_recovers (actual P) (hidden z) (fun x => x⁻¹ • y) W _
  have hc : ∀ y z, z ∈ E →
      (((W ×ˢ G y z).image (code F P y z)).card : ℝ) + (D \ G y z).card ≤
        (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card : ℝ)) := by
    intro y z hz
    have good : ∀ x ∈ W, ∀ d ∈ keep F P D len a b v K J,
        (actual P).Good len a F.card b v K J (hidden z x) d := by
      intro x _ d hd
      exact (good_iff P len a F.card b v K J _ _).mpr (mem_filter.mp hd).2
    convert (batch_bound (actual P) (hidden z) (fun x => x⁻¹ • y) W D
      (keep F P D len a b v K J) C len ha hN hB (score_pos P hN) good
      (hpool z hz) hU (by simpa only [Fintype.card_fin, tuple_card] using hroom)).2 using 1
    congr 4
    exact Subsingleton.elim _ _


  have hr := PromoFibre.reciprocal W D E ν.weight (fun v _ => ν.weight_nonneg v)
    ν.sum_weight hW hD G (code F P) hkeep hrec hc
  refine MomentWideTrace.compare F Y hu norm off hn large hpref hq hlow μ ν cheap
    (trials (Tuples n j) E W D) (mass ν.weight W D) (fun t => t.2.1) Prod.fst
    ?_ (projection W D ν hW hD) (PromoFibre.J W G (code F P)) (fun t => t.2.2.1) ?_ ?_ hr
  · intro t _
    exact div_nonneg (div_nonneg (ν.weight_nonneg _) (by positivity)) (by positivity)
  · intro t ht
    exact mem_fibre W (G t.1 t.2.1) (code F P t.1 t.2.1) t.2.2
      (mem_product.mp (mem_product.mp (mem_product.mp ht).2).2).1
  · intro t _ y hy y' hy' diff
    have sub : PromoFibre.J W G (code F P) t ⊆ W :=
      fibre_sub W (G t.1 t.2.1) (code F P t.1 t.2.1) t.2.2
    exact hsep y (sub hy) y' (sub hy') diff

#print axioms joint_late

/-- At the final scales the weak input and mask mixing estimates suffice
for the late comparison with actual masked training records. -/
theorem joint_mixed
    (F : Finset (Fin n)) [Nonempty F] [NeZero n]
    (Y : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids Y u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (μ : Babai.Law B) (ν : Babai.Law E) (W : Finset (A n)) (D : Finset (Aux F θ X t w m))
    (hW : W.Nonempty) (hD : D.Nonempty)
    (P : Plan F (Fin n) θ X s t w r m) (len : r+l=m) (ha : a ≤ t)
    (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (θ × Equiv.Perm (Fin n))) {U : ℝ} (b v K J : ℝ)
    (hpool : ∀ y ∈ E, ∀ x ∈ W, ∀ z ∈ keep F P D len a b v K J,
       header (P.code (hidden y x) z) ∈ PromoPrefix.pool C t)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : (C.card:ℝ)^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * l * log F.card + 2 * l * (b + a * v) + 4 * K + J)) * (n.descFactorial j) +
        D.card ≤ (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card:ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n:ℝ)^(0.545:ℝ))
    (sc : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (mix : Relative.Input μ k)
    (hm : ν.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n k)) :
    meanSquare F Y u μ ν W D (fun _ _ => keep F P D len a b v K J) (code F P) ≤
      base n F.card i j * (n:ℝ)^(-0.4544*(q:ℝ)) := by
  have hn : 10 ≤ (n:ℝ) := by
    exact_mod_cast (show 10 ≤ n by have := sc.big; have := sc.room; omega)
  exact joint_late F Y hu norm off hn sc.huge hpref sc.squareScale.length sc.q_bounds.1
    μ ν W D hW hD P len ha hN hB C b v K J hpool hU hroom hsep
    (Relative.cheap F sc hj μ ν mix hm Y hu norm off)

#print axioms joint_mixed

end Six.PromoLate
end
end

section
/- Six/PromoBatch.lean -/
/-! Passing the new prediction and record bounds to the harmonic layer,
paper.tex lines 781–798, 1506–1515 and 3076. The second mask images
are reported exactly. A mask outside the allowed ball reveals only the
auxiliary draw. This keeps the full fibre and leaves every list empty. -/

noncomputable section

namespace Six.PromoBatch
open Real Finset Babai Babai.Alt
open Six.PromoPins Six.MomentTraining
open scoped Classical

set_option maxHeartbeats 240000

variable {n i j k h q : ℕ} {F : Finset (Fin n)} {E W : Finset (A n)}
  {usable : A n → Prop} {w c : ℝ}

structure Forecast (W E : Finset (A n)) (F : Finset (Fin n)) (usable : A n → Prop)
    (c w : ℝ) where
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  good : Aux → Finset (Fin n)
  code : A n → A n × Aux → Symbol
  choices : A n → Symbol → Fin n → Finset (Fin n)
  sub : ∀ d ∈ pool, good d ⊆ F
  often : 1000 / C₁ ≤ (Babai.Law.uniform ready).prob
    (fun d => (F.card:ℝ) ≤ (good d).card * C₁)
  recover : ∀ V ∈ E, usable V → Report.Recovers (W ×ˢ pool) (code V)
  price : ∀ V ∈ E, usable V → (((W ×ˢ pool).image (code V)).card:ℝ) ≤ pool.card * c
  width : ∀ V ∈ E, usable V → ∀ r ∈ (W ×ˢ pool).image (code V), ∀ i, ((choices V r i).card:ℝ) ≤ w
  correct : ∀ V ∈ E, usable V → ∀ x ∈ W, ∀ d ∈ pool, ∀ i ∈ good d,
    (x⁻¹).val (V.val i) ∈ choices V (code V (x,d)) i

namespace Forecast
variable (r : Forecast W E F usable c w)

def report (z : Mask n j) (x : A n × r.Aux) :
    (r.Symbol × Tuples n j) ⊕ r.Aux :=
  if usable z.1 then .inl (r.code z.1 x, x.1⁻¹ • z.2) else .inr x.2

def ok (P : Tuples n (i+j)) (z : Mask n j) (v : A n) (d : r.Aux) :=
  pass (r.good d) P z v ∧ usable z.1

theorem reverse (z : Mask n j) (hv : z.1 ∈ E) :
    Report.Recovers (W ×ˢ r.pool) (r.report z) := by
  intro x hx y hy eq hw
  unfold report at eq
  split at eq
  · next hu => exact r.recover _ hv hu x hx y hy (Prod.mk.inj (Sum.inl.inj eq)).1 hw
  · exact Prod.ext hw (Sum.inr.inj eq)

theorem count (z : Mask n j) (hv : z.1 ∈ E) (hc : 0 ≤ c) :
    (((W ×ˢ r.pool).image (r.report z)).card:ℝ) * W.card ≤
      ((W ×ˢ r.pool).card : ℝ) * (c * n.descFactorial j + 1) := by
  suffices (((W ×ˢ r.pool).image (r.report z)).card:ℝ) ≤ r.pool.card * (c * n.descFactorial j + 1) by
    rw [card_product,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)
  by_cases hu : usable z.1
  · let s := ((W ×ˢ r.pool).image (r.code z.1)) ×ˢ (univ : Finset (Tuples n j))
    have sub : (W ×ˢ r.pool).image (r.report z) ⊆
        s.image (@Sum.inl (r.Symbol × Tuples n j) r.Aux) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(_, _), mem_product.mpr ⟨mem_image_of_mem (r.code z.1) hx,
        mem_univ (x.1⁻¹ • z.2)⟩, by simp [report,hu]⟩
    have hb := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_image_le)
    rw [card_product,card_univ,tuple_card,Nat.cast_mul] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_right (r.price z.1 hv hu) (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  · have sub : (W ×ˢ r.pool).image (r.report z) ⊆
        r.pool.image (@Sum.inr (r.Symbol × Tuples n j) r.Aux) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x.2,(mem_product.mp hx).2,by simp [report,hu]⟩
    exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

theorem lists (z : Mask n j) (hv : z.1 ∈ E) (P : Tuples n (i+j)) (hc : 0 ≤ c)
    (hw : 0 ≤ w) :
    Report.Lists (W ×ˢ r.pool) (r.report z) (c * n.descFactorial j + 1) (W.card : ℝ)
      (r.ok P z) (observing P) (w^i) := by
  refine ⟨r.reverse z hv, ?_, ?_⟩
  · convert r.count z hv hc using 1
    congr 4
    exact Subsingleton.elim _ _
  intro a ha v
  let : DecidableEq ((r.Symbol × Tuples n j) ⊕ r.Aux) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  let : DecidableEq (Tuples n (i+j)) := Classical.typeDecidableEq _
  let : DecidableEq (Tuples n i) := Classical.typeDecidableEq _
  obtain ⟨z₀,h₀,rfl⟩ := mem_image.mp ha
  let T := (Report.keep (W ×ˢ r.pool) (r.report z) (r.report z z₀)
    (r.ok P z v)).image (observing P v)
  by_cases hu : usable z.1
  · let Q := (cut i j P).1
    let Y := z.1⁻¹ • (v⁻¹ • Q)
    let opts := r.choices z.1 (r.code z.1 z₀)
    have ms {y} (hy : y ∈ T) :
        (cut i j y).2 = z₀.1⁻¹ • z.2 ∧ ∀ a, (cut i j y).1 a ∈ opts (Y a) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp hx
      obtain ⟨hcell,hgood⟩ := mem_filter.mp h
      obtain ⟨mem,e⟩ := mem_filter.mp hcell
      obtain ⟨hx,hd⟩ := mem_product.mp mem
      simp only [report,hu,ite_true,Sum.inl.injEq,Prod.mk.injEq] at e
      constructor
      · change (v*x)⁻¹ • (cut i j P).2 = _
        rw [mul_inv_rev]
        change x⁻¹ • (v⁻¹ • (cut i j P).2) = _
        rw [hgood.1.2]
        exact e.2
      · intro a
        change observing Q v x a ∈ _
        unfold opts
        rw [observed Q z.1, ← e.1]
        exact r.correct z.1 hv hu x hx d hd (Y a) (hgood.1.1 a)
    let f := fun y : Tuples n (i+j) => (cut i j y).1
    have inj : Set.InjOn f T :=
      fun _ hy _ hy' e => cut_inj i j (Prod.ext e ((ms hy).1.trans (ms hy').1.symm))
    change (T.card:ℝ) ≤ w^i
    rw [← card_image_of_injOn inj]
    refine tuple_choices _ (fun a => opts (Y a)) ?_
      (fun _ => r.width _ hv hu _ (mem_image_of_mem _ h₀) _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (ms hx).2
  · rw [Report.keep_none (fun _ _ ok => hu ok.2), image_empty, card_empty, Nat.cast_zero]
    positivity

end Forecast

def data (s : MomentRates.Scale n F.card i k h q) (ν : Babai.Law E)
    (hm : ν.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n k))
    (cond : Condition ν i usable) (hj : j ≤ n)
    (r : Forecast W E F usable c w) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (P : Tuples n (i+j)) :
    MomentLayer.Data W P F ν (lower n F.card i j) (upper n F.card i j)
      1 (c * n.descFactorial j + 1) (w^i) where
  b := {
    Index := Mask n j
    D := E ×ˢ univ
    law := masks ν hj
    E := pass F P
    Aux := r.Aux
    Symbol := (r.Symbol × Tuples n j) ⊕ r.Aux
    pool := r.pool
    ready := r.ready
    ok := r.ok P
    code := r.report
    lower := lower_short ν hj s hm P cond r.ready r.good r.often
    upper := upper_masks ν hj s hm P
    joint := by
      intro v y
      apply le_trans ((masks ν hj).prob_le_one _)
      rw [one_mul]
      exact one_le_rpow s.one (by positivity)
    valid := fun _ _ _ d hd hk => ⟨fun i => r.sub d hd (hk.1.1 i), hk.1.2⟩
    reports := fun z hz => r.lists z (mem_product.mp hz).1 P hc hw
    pos := by
      unfold lower upper MomentTrace.base C₁
      exact ⟨by positivity,by positivity,zero_le_one,by positivity,by positivity⟩ }
  V := Prod.fst
  ρ := Prod.snd
  events := fun z _ v => pass_iff F P z v
  project := project ν hj

#print axioms data

end Six.PromoBatch
end
end

section
/- Six/MomentPayment.lean -/
/-!
# Pricing the training batch

Paper lines 783–795, 1584–1592, 3030–3040 and 3148–3151. The unused
0.00002 in the identity pays for the loss in the probability of a
certified input. The dummy record uses the volume of the original ball.
-/

noncomputable section
open Finset Real Babai Babai.Alt Diameter250 Vtlean.NonVN
open Six.MomentTraining Six.CostTrainRow
open scoped Classical
namespace Six.MomentPayment

variable {n k i j q f m' N : ℕ} {b c s p out : ℝ}
  {W B C E : Finset (A n)}

theorem big (hn : Room n) (hk : start n ≤ k) : 200000 ≤ k := by
  have lg : 200000 ≤ log (n:ℝ) := by linarith only [hn.long]
  have h : 200000 ≤ (k:ℝ) :=
    lg.trans ((le_self_pow₀ (by linarith only [lg]) (by decide : (2:ℕ) ≠ 0)).trans
      ((start_sq n).trans (Nat.cast_le.mpr hk)))
  exact_mod_cast h

theorem log_big (hn : Room n) : C₁ ≤ log (n:ℝ)^10 :=
  (by norm_num [C₁] : C₁ ≤ ((10:ℝ)^60)^10).trans
    (pow_le_pow_left₀ (by norm_num) hn.long 10)

theorem room (hn : Room n) (hk : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ)) :
    4*k ≤ n ∧ 2*(k:ℝ) ≤ (n:ℝ)^(244/10000:ℝ) ∧ 10 ≤ (n:ℝ)^(1/100000:ℝ) := by
  have hl : 10 ≤ log (n:ℝ)^10 :=
    (by norm_num [C₁] : 10 ≤ C₁).trans (log_big hn)
  have a : 10*(k:ℝ) ≤ (n:ℝ)^(244/10000:ℝ) :=
    (mul_le_mul hl hk (by positivity) (by positivity)).trans (hn.power (by norm_num))
  refine ⟨?_,by linarith only [a,Nat.cast_nonneg (α:=ℝ) k],?_⟩
  · have e := a.trans (rpow_le_self_of_one_le hn.one.le (by norm_num))
    exact_mod_cast (show 4*(k:ℝ) ≤ n by linarith only [e,Nat.cast_nonneg (α:=ℝ) k])
  exact (hl.trans hn.spare).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

theorem expandedRoom (hn : Room n) (hk : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ)) :
    8*k ≤ n ∧ 2*(k:ℝ) ≤ (n:ℝ)^(244/10000:ℝ) ∧ 10 ≤ (n:ℝ)^(1/100000:ℝ) := by
  have hl : 10 ≤ log (n:ℝ)^10 :=
    (by norm_num [C₁] : 10 ≤ C₁).trans (log_big hn)
  have a : 10*(k:ℝ) ≤ (n:ℝ)^(244/10000:ℝ) :=
    (mul_le_mul hl hk (by positivity) (by positivity)).trans (hn.power (by norm_num))
  refine ⟨?_,by linarith only [a,Nat.cast_nonneg (α:=ℝ) k],?_⟩
  · have e := a.trans (rpow_le_self_of_one_le hn.one.le (by norm_num))
    exact_mod_cast (show 8*(k:ℝ) ≤ n by linarith only [e,Nat.cast_nonneg (α:=ℝ) k])
  exact (hl.trans hn.spare).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

theorem identity (row : Valid b c s p out N) :
    (2*alpha c p out + 0.000005)*p =
      0.4544*z c p - 2*gamma c out - 0.00002 := by
  have pp : 0 < p := by linarith only [row.p_low]
  unfold alpha
  field_simp
  ring

private theorem constant (hn : Room n) (hk : 1 ≤ k) (hi : i ≤ k) :
    2 * (2 * C₁ * C₁^i)^2 ≤ (n:ℝ)^(0.00002*(k:ℝ)) := by
  let x := (n:ℝ)^(1/10^12:ℝ)
  have hc : C₁ ≤ x := (log_big hn).trans hn.spare
  have ha : 2 ≤ x := (by norm_num [C₁] : 2 ≤ C₁).trans hc
  have hp : 0 ≤ C₁ := by norm_num [C₁]
  have hx : 0 ≤ x := hp.trans hc
  refine (mul_le_mul ha (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (mul_le_mul ha hc hp hx) (pow_le_pow_left₀ hp hc i)
      (by positivity) (by positivity)) 2) (sq_nonneg _) hx).trans ?_
  rw [← sq,← pow_add,← pow_mul,← pow_succ']
  unfold x
  rw [← rpow_mul_natCast hn.pos.le]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  push_cast
  linarith only [Nat.one_le_cast (α:=ℝ) |>.mpr hk,Nat.cast_le (α:=ℝ) |>.mpr hi]

theorem price (hn : Room n) (hk : 1 ≤ k) (row : Valid b c s p out N)
    (ip : i = ⌊p*k⌋₊) (qz : q = ⌈z c p*k⌉₊) (j f : ℕ) :
    width n c p out ^ i * (upper n f i j *
        (MomentTrace.base n f i j * (n:ℝ)^(-0.4544*(q:ℝ)))) ≤
      (lower n f i j * (n:ℝ)^(-gamma c out*(k:ℝ)))^2 := by
  have pp : 0 < p := by linarith only [row.p_low]
  have ii : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have ik : i ≤ k := Nat.cast_le (α:=ℝ) |>.mp (ii.trans
    (mul_le_of_le_one_left (by positivity)
      (by linarith only [row.p_high])))
  have qq : z c p * k ≤ q := by rw [qz]; exact Nat.le_ceil _
  have h : 2 * (2 * C₁ * C₁^i)^2 *
      (width n c p out ^ i * (n:ℝ)^(-0.4544*(q:ℝ))) ≤
      ((n:ℝ)^(-gamma c out*(k:ℝ)))^2 := by
    rw [width_pow]
    refine (mul_le_mul_of_nonneg_right (constant hn hk ik) (by positivity)).trans ?_
    rw [← rpow_add hn.pos, ← rpow_add hn.pos,← rpow_mul_natCast hn.pos.le,Nat.cast_ofNat]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have h := mul_le_mul_of_nonneg_left ii
      (by linarith only [row.alpha_low] : 0 ≤ 2*alpha c p out + 0.000005)
    rw [← mul_assoc,identity row] at h
    linarith only [h,qq]
  have hp : 0 < C₁ := by norm_num [C₁]
  unfold upper lower
  rw [div_mul_eq_mul_div,div_pow,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (MomentTrace.base n f i j))]


theorem cost_bound (hn : Room n)
    (card : (n:ℝ)^((k:ℝ)/2) ≤ (m':ℝ)) (ip : i = ⌊p*k⌋₊)
    (len : (i:ℝ)+j+q ≤ c*k) (ql : 10000 ≤ (q:ℝ)) (qh : (q:ℝ) ≤ 0.0975*k) :
    cost n k j m' c p / (m':ℝ) ≤ (n:ℝ)^(-0.99*(q:ℝ)) := by
  have nn := hn.pos
  have mp : 0 < (m':ℝ) := (rpow_pos_of_pos nn _).trans_le card
  have hl : 2 ≤ log (n:ℝ)^10 := (by norm_num [C₁] : 2 ≤ C₁).trans (log_big hn)
  have halves (x : ℝ) (h : x+1/10^12 ≤ -0.99*(q:ℝ)) :
      (n:ℝ)^x ≤ (n:ℝ)^(-0.99*(q:ℝ)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (hn.power h)
  have f : p*k < (i:ℝ)+1 := by rw [ip]; exact Nat.lt_floor_add_one _
  have a : (n:ℝ)^(-(c-p)*(k:ℝ)) * (n.descFactorial j:ℝ) ≤
      (n:ℝ)^(-0.99*(q:ℝ)) / 2 := by
    refine (mul_le_mul_of_nonneg_left (slots_le n j) (by positivity)).trans ?_
    rw [← Real.rpow_natCast (n:ℝ) j,← rpow_add nn]
    exact halves _ (by linarith only [f,len,ql])
  have b : 1 / (m':ℝ) ≤ (n:ℝ)^(-0.99*(q:ℝ)) / 2 := by
    refine (one_div_le_one_div_of_le (by positivity) card).trans ?_
    rw [one_div,← rpow_neg nn.le]
    exact halves _ (by linarith only [qh,ql])
  rw [cost,add_div,mul_assoc,mul_div_cancel_left₀ _ mp.ne']
  linarith only [a,b]

theorem split (hn : Room n) (hk : start n ≤ k) (row : Valid b c s p out N)
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊) (ip : i = ⌊p*k⌋₊)
    (qz : q = ⌈z c p*k⌉₊) (jp : j = l-i-q) :
    i+j+q=l ∧ 0 < j ∧ j ≤ k ∧ (i:ℝ)+j+q ≤ c*k := by
  have kp : 200000 ≤ (k:ℝ) := by exact_mod_cast big hn hk
  have pp : 0 < p := by linarith only [row.p_low]
  have cp : 0 < c := by linarith only [row.prev_high,row.prev_low]
  have pmax : p < 0.90 := by linarith only [row.p_high]
  have p1 : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have p2 : p*k < (i:ℝ)+1 := by rw [ip]; exact Nat.lt_floor_add_one _
  have sp : 0 < z c p := by linarith only [row.z_low]
  have q2 : (q:ℝ) < z c p*k + 1 := by rw [qz]; exact Nat.ceil_lt_add_one (by positivity)
  have low : (i:ℝ)+q < k := by
    linarith only [kp,p1,q2,mul_le_mul_of_nonneg_right pmax.le (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right row.z_high.le (Nat.cast_nonneg (α:=ℝ) k)]
  have a : i+q < k := by exact_mod_cast low
  have eq : i+j+q=l := by omega
  have len : (i:ℝ)+j+q ≤ c*k := by
    rw [← Nat.cast_add,← Nat.cast_add,eq]
    exact (Nat.cast_le.mpr up).trans (Nat.floor_le (by positivity))
  have t : (j:ℝ) ≤ k := by
    linarith only [kp,p2,len,Nat.cast_nonneg (α:=ℝ) q,
      mul_le_mul_of_nonneg_right row.c_sub_p.le (Nat.cast_nonneg (α:=ℝ) k)]
  exact ⟨eq,by omega,Nat.cast_le.mp t,len⟩



/-- Only the actual masked reports for these lengths. -/
def tests (W : Finset (A n)) (F : Finset (Fin n)) (mask : Babai.Law E)
    (i j k : ℕ) (c p out : ℝ) : Prop :=
  ∀ P : Tuples n (i+j), Nonempty (MomentLayer.Data W P F mask
    (lower n F.card i j) (upper n F.card i j) 1 (cost n k j W.card c p)
    (width n c p out ^ i))

theorem layer (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (row : Valid b c s p out N) (F : Finset (Fin n))
    (many : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (μ : Babai.Law B) (mask : Babai.Law E)
    (mix : Relative.Input μ (input c k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n (input c k)))
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (sep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val):ℝ) ≤ (n:ℝ)^(0.545:ℝ))
    (card : (n:ℝ)^((k:ℝ)/2) ≤ (W.card:ℝ))
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊)
    (ip : i = ⌊p*k⌋₊) (qz : q = ⌈z c p*k⌉₊) (jp : j = l-i-q)
    (data : tests W F mask i j k c p out) :
    OnLayer (μ.product (Babai.Law.uniform hw) len) l ((n:ℝ)^(-gamma c out*(k:ℝ))) := by
  obtain ⟨eq,_,jk,test⟩ := split hn hk row lo up ip qz jp
  obtain ⟨space,cap,large⟩ := expandedRoom hn small
  have bk := big hn hk
  have kp : 1 ≤ k := by omega
  have fit : F.card ≤ n := by simpa using F.card_le_univ
  have hj := Nat.sub_add_cancel (jk.trans (row.input_bounds k).1)
  have sc := MomentRates.of_row row bk space cap large fit many ip qz test hj
  have ik : (i:ℝ) ≤ k := by
    have upi : (i:ℝ) ≤ p*k := by
      rw [ip]
      exact Nat.floor_le (mul_nonneg (by linarith only [row.p_low]) (Nat.cast_nonneg k))
    exact upi.trans (mul_le_of_le_one_left (Nat.cast_nonneg k) (by linarith only [row.p_high]))
  have qtop : (q:ℝ) ≤ 0.0975*k := by
    have bk' : 200000 ≤ (k:ℝ) := by exact_mod_cast bk
    have zt : (q:ℝ) < z c p*k + 1 := by
      rw [qz]
      exact Nat.ceil_lt_add_one (mul_nonneg (by linarith only [row.z_low]) (Nat.cast_nonneg k))
    linarith only [bk',zt,mul_le_mul_of_nonneg_right row.z_high.le (Nat.cast_nonneg (α:=ℝ) k)]
  have pref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ) := by
    refine le_trans ?_ cap
    rw [Nat.cast_add]
    linarith only [ik,Nat.cast_le (α:=ℝ) |>.mpr jk]
  have low : 0 < lower n F.card i j := by
    have fp := sc.fpos
    have np := hn.pos
    have jp := slots_pos (show j ≤ n by omega)
    unfold slots at jp
    unfold lower C₁ MomentTrace.base
    positivity
  rw [← eq]
  exact MomentWideTrace.random_layer F (by exact_mod_cast
    (show 10 ≤ n by have := sc.big; have := sc.room; omega)) sc.huge pref sc.squareScale.length
    sc.q_bounds.1 μ mask (fun P _ hu off unit => Relative.cheap F sc hj μ mask mix hm P hu unit off)
    hw len sep data
    (cost_bound hn card ip test sc.q_bounds.1 qtop)
    low (by unfold width; positivity) (by positivity) (price hn kp row ip qz j F.card)

#print axioms layer
end Six.MomentPayment
end
end

section
/- Six/PromoPayment.lean -/
/-! A single predictor and report budget suffice for all the layers of a
training row. Paper.tex lines 1506–1515, 3076 and 3148–3151. -/

noncomputable section
open Real Finset Babai Babai.Alt Diameter250 Vtlean.NonVN
open Six.MomentTraining Six.CostTrainRow
namespace Six.PromoPayment

variable {n k i j q N : ℕ} {b c s p out : ℝ} {usable : A n → Prop}
  {W E B C : Finset (A n)}

theorem tests (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (row : Valid b c s p out N) (F : Finset (Fin n))
    (many : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (mask : Babai.Law E)
    (hm : mask.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n (input c k)))
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊)
    (ip : i = ⌊p*k⌋₊) (qz : q = ⌈z c p*k⌉₊) (jp : j = l-i-q)
    (cond : PromoPins.Condition mask i usable)
    (r : PromoBatch.Forecast W E F usable (W.card*(n:ℝ)^(-(c-p)*(k:ℝ))) (width n c p out)) :
    MomentPayment.tests W F mask i j k c p out := by
  obtain ⟨_,_,jk,test⟩ := MomentPayment.split hn hk row lo up ip qz jp
  obtain ⟨space,cap,large⟩ := MomentPayment.expandedRoom hn small
  have fit : F.card ≤ n := by simpa using F.card_le_univ
  have sc := MomentRates.of_row row (MomentPayment.big hn hk) space cap large fit many
    ip qz test (Nat.sub_add_cancel (jk.trans (row.input_bounds k).1))
  exact fun P => ⟨PromoBatch.data sc mask hm cond (by omega : j ≤ n) r
    (by positivity) (by unfold width; positivity) P⟩

theorem layer (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (row : Valid b c s p out N) (F : Finset (Fin n))
    (many : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (μ : Babai.Law B) (mask : Babai.Law E)
    (mix : Relative.Input μ (input c k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n (input c k)))
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (sep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val):ℝ) ≤ (n:ℝ)^(0.545:ℝ))
    (card : (n:ℝ)^((k:ℝ)/2) ≤ (W.card:ℝ))
    (ip : i = ⌊p*k⌋₊) (cond : PromoPins.Condition mask i usable)
    (r : PromoBatch.Forecast W E F usable (W.card*(n:ℝ)^(-(c-p)*(k:ℝ))) (width n c p out))
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊) :
    OnLayer (μ.product (Babai.Law.uniform hw) len) l ((n:ℝ)^(-gamma c out*(k:ℝ))) :=
  MomentPayment.layer hn hk small row F many μ mask mix hm hw len sep card lo up ip rfl rfl
    (tests hn hk small row F many mask hm lo up ip rfl rfl cond r)

#print axioms layer

end Six.PromoPayment
end
end

section
/- Six/PromoCert.lean -/
/-! Decoding an actual recorded answer list, paper.tex 3028–3048 and
3076. Retention and certification are both checked before the mask. -/

noncomputable section

namespace Six.PromoCert
open Real Finset Babai Babai.Alt
open PromoDecoder PromoMask PromoRecovery PromoSplit PromoTraining PromoKernel
open PromoCriterion PromoPrefix PromoMoment MomentTraining
open scoped Classical

set_option maxHeartbeats 260000
variable {n s t w h m k a : ℕ} {θ X : Type} {F : Finset (Fin n)}
variable (P : Plan F (Fin n) θ X s t w h m)

abbrev Symbol (F : Finset (Fin n)) (θ : Type) (t w m : ℕ) :=
  Recorded F (Fin n) θ t w m

def checkTest {l : ℕ} (r : PromoRecovery.Data F (Fin n) θ l) (x : F) (y : Fin n) : ℝ :=
  query P.e P.B P.N Prod.fst (P.τ r.1) r.2.1
    (l,fun i => (r.2.2 i,r.2.2 i)) (x,y)

theorem masked {l : ℕ} {R : Type} (f : R ↪ F)
    (M : Equiv.Perm (Fin n)) (z : Test R (Fin n) θ l) (x : F) (y : Fin n) :
    checkTest P (encodeTest P.e P.σ M f z) x (M y) =
      checkTest P (encodeTest P.e P.σ (Equiv.refl _) f z) x y := by
  let r := encodeTest P.e P.σ (Equiv.refl _) f z
  let H : History l F (Fin n) := (l,fun i => (r.2.2 i,r.2.2 i))
  exact query_mask M P.e P.B P.N Prod.fst (fun _ => rfl) (P.τ z.1)
    r.2.1 H (x,y)

def permitted (A B : ℝ) (r : Symbol F θ t w m) (x : F) (y : Fin n) :=
  A ≤ checkTest P r.2.1 x y ∧ A ≤ checkTest P r.2.2 x y ∧
    B ≤ ∏ l, checkTest P (r.1 l) x y

def answers (A B : ℝ) (r : Symbol F θ t w m) (x : F) :=
  univ.filter fun y => permitted P A B r x y

def choices (A B L : ℝ) (r : Symbol F θ t w m) (x : Fin n) : Finset (Fin n) :=
  if hx : x ∈ F then
    let a := answers P A B r ⟨x,hx⟩
    if (a.card:ℝ) ≤ L then a else ∅
  else ∅

def certified (A B L : ℝ) (z : Aux F θ X t w m) : Finset (Fin n) :=
  F.filter fun x => x ∈ choices P A B L (P.code (Equiv.refl _) z) x

theorem answers_map (A B : ℝ) (M : Equiv.Perm (Fin n))
    (z : Aux F θ X t w m) (x : F) :
    answers P A B (P.code M z) x =
      (answers P A B (P.code (Equiv.refl _) z) x).map M.toEmbedding := by
  ext y
  obtain ⟨b,rfl⟩ := M.surjective y
  have hw (l : Fin t) : checkTest P ((P.code M z).1 l) x (M b) =
      checkTest P ((P.code (Equiv.refl _) z).1 l) x b :=
    masked P (Function.Embedding.refl F) M (z.1 l) x b
  have h₁ : checkTest P (P.code M z).2.1 x (M b) =
      checkTest P (P.code (Equiv.refl _) z).2.1 x b := masked P (P.select z.1) M z.2.1 x b
  have h₂ : checkTest P (P.code M z).2.2 x (M b) =
      checkTest P (P.code (Equiv.refl _) z).2.2 x b := masked P (P.select z.1) M z.2.2 x b
  simp only [answers,mem_filter,mem_univ,true_and,mem_map, Equiv.toEmbedding_apply,
    M.injective.eq_iff,exists_eq_right]
  simp only [permitted,h₁,h₂,hw]

theorem correct (A B L : ℝ) (M : Equiv.Perm (Fin n))
    (z : Aux F θ X t w m) (x : Fin n) (hx : x ∈ certified P A B L z) :
    M x ∈ choices P A B L (P.code M z) x := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  simp only [choices,hx,dite_true] at h ⊢
  rw [answers_map, card_map]
  split at h
  · next he =>
    simp only [he, ite_true]
    exact mem_map.mpr ⟨x,h,rfl⟩
  · exact False.elim (notMem_empty _ h)

theorem width (A B : ℝ) {L : ℝ} (hL : 0 ≤ L) (r : Symbol F θ t w m) (x : Fin n) :
    ((choices P A B L r x).card:ℝ) ≤ L := by
  unfold choices
  split
  · dsimp
    split
    · assumption
    · simpa using hL
  · simpa using hL

variable [Fintype X] [Nonempty F] [NeZero n]
variable [DecidableEq θ]

def recordCode (V : A n) (z : A n × Aux F θ X t w m) := P.code (hidden V z.1) z.2

omit [Fintype X] [Nonempty F] [NeZero n] [DecidableEq θ] in
theorem recover (V : A n) (W : Finset (A n)) (G : Finset (Aux F θ X t w m)) :
    Report.Recovers (W ×ˢ G) (recordCode P V) := by
  rintro ⟨x,d⟩ _ ⟨y,e⟩ _ h (eq : x=y)
  subst y
  exact Prod.ext rfl (encode_injective P.e P.σ (hidden V x) P.select h)

theorem price {W : Finset (A n)} (G : Finset (Aux F θ X t w m))
    (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (θ × Equiv.Perm (Fin n))) {U c : ℝ} (b v K J : ℝ) (V : A n)
    (hkeep : ∀ z ∈ G, (actual P).Good len a F.card b v K J (Equiv.refl _) z)
    (hpool : ∀ x ∈ W, ∀ z ∈ G, header (P.code (hidden V x) z) ∈ PromoPrefix.pool C t)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : (C.card:ℝ)^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * k * log F.card + 2 * k * (b + a * v) + 4 * K + J)) ≤ G.card * c) :
    (((W ×ˢ G).image (recordCode P V)).card : ℝ) ≤ G.card * c := by
  let S := (W ×ˢ G).image (recordCode P V)
  have hs : ∀ r ∈ S, ∃ M z, (actual P).Good len a F.card b v K J M z ∧
      (actual P).code M z = r := by
    intro r hr
    obtain ⟨⟨x,z⟩, hx, rfl⟩ := mem_image.mp hr
    exact ⟨hidden V x,z,(good_iff P len a F.card b v K J _ _).mpr
      (hkeep z (mem_product.mp hx).2),rfl⟩
  have sub : S.image header ⊆ PromoPrefix.pool C t := by
    intro r hr
    obtain ⟨_,hr₁,rfl⟩ := mem_image.mp hr
    obtain ⟨⟨x,z⟩, h, rfl⟩ := mem_image.mp hr₁
    exact hpool x (mem_product.mp h).1 z (mem_product.mp h).2
  have he : (((S.image header).card):ℝ) ≤ (C.card:ℝ)^(t+2) := by
    have hz := card_le_card sub
    rw [pool_size] at hz
    exact_mod_cast hz
  have hb := occupied_count (actual P) len ha hN hB (score_pos P hN) S hs hU
  rw [Fintype.card_fin] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans hroom)

/-- The remaining success hypothesis concerns only the actual unmasked
threshold tests on retained draws. -/
def forecast {W E : Finset (A n)} {usable : A n → Prop} (G : Finset (Aux F θ X t w m))
    (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (θ × Equiv.Perm (Fin n))) {U c : ℝ} (b v K J : ℝ)
    (hkeep : ∀ z ∈ G, (actual P).Good len a F.card b v K J (Equiv.refl _) z)
    (hpool : ∀ V ∈ E, usable V → ∀ x ∈ W, ∀ z ∈ G, header (P.code (hidden V x) z) ∈ PromoPrefix.pool C t)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : (C.card:ℝ)^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * k * log F.card + 2 * k * (b + a * v) + 4 * K + J)) ≤ G.card * c)
    (α β : ℝ) {L : ℝ} (hL : 0 ≤ L) (ready : G.Nonempty)
    (often : 1000 / C₁ ≤ (Babai.Law.uniform ready).prob
      (fun d => (F.card:ℝ) ≤ (certified P α β L d).card * C₁)) :
    PromoBatch.Forecast W E F usable c L where
  Aux := Aux F θ X t w m
  Symbol := Symbol F θ t w m
  pool := G
  ready := ready
  good := certified P α β L
  code := recordCode P
  choices := fun _ => choices P α β L
  sub := fun _ _ => filter_subset _ _
  often := often
  recover := fun V _ _ => recover P V W G
  price := by
    intro V hv hu
    convert price P G len ha hN hB C b v K J V hkeep (hpool V hv hu) hU hroom using 1
    congr 3
    exact Subsingleton.elim _ _
  width := fun _ _ _ r _ => width P α β hL r
  correct := fun V _ _ x _ z _ i hi => correct P α β L (hidden V x) z i hi

#print axioms forecast

end Six.PromoCert
end
end

section
/- Six/PromoBudget.lean -/
/-! Certificate density after rejecting oversized answer lists, paper.tex
3030–3040. The pair estimate may count all draws including abandonments. -/
noncomputable section
open Real Finset Babai Babai.Alt Six.PromoCert Six.PromoMoment Six.PromoSplit
open Six.MomentTraining
open scoped Classical

namespace Six.PromoBudget

variable {n s t w h m : ℕ} {θ X : Type} {F : Finset (Fin n)}
variable (P : Plan F (Fin n) θ X s t w h m)

def lists (A B : ℝ) (z : Aux F θ X t w m) :=
  answers P A B (P.code (Equiv.refl _) z)

def pairs (A B : ℝ) (z : Aux F θ X t w m) : ℝ :=
  ∑ x, ((lists P A B z x).card:ℝ)

def truth (A B : ℝ) (z : Aux F θ X t w m) : ℝ :=
  (PromoFalse.certified Subtype.val (lists P A B z)).card

lemma waste (A B L : ℝ) (z : Aux F θ X t w m) :
    L * (truth P A B z - (certified P A B L z).card) ≤ pairs P A B z := by
  have eq : (PromoFalse.certified Subtype.val
      (PromoFalse.trim L (lists P A B z))).map (Function.Embedding.subtype _) =
      certified P A B L z := by
    ext i
    by_cases hi : i ∈ F
    · rw [mem_map]
      simp only [certified,mem_filter,hi,true_and,choices,dite_true,
        PromoFalse.certified,mem_univ,Function.Embedding.coe_subtype]
      simp only [PromoFalse.trim,lists]
      exact ⟨fun ⟨x,hx,he⟩ => by subst i; exact hx, fun h => ⟨⟨i,hi⟩, h,rfl⟩⟩
    · simp [certified,hi]
  rw [← eq,card_map]
  exact PromoFalse.trim_loss Subtype.val _

lemma tail {D : Type} (S : Finset D) (ready : S.Nonempty)
    (g : D → Finset (Fin n)) (sub : ∀ d ∈ S, g d ⊆ F)
    (hf : 0 < F.card)
    (h : 10^4 / C₁ * S.card * F.card ≤ ∑ d ∈ S, ((g d).card:ℝ)) :
    1000 / C₁ ≤ (Babai.Law.uniform ready).prob (fun d => (F.card:ℝ) ≤ (g d).card * C₁) := by
  let ok (d) := (F.card:ℝ) ≤ (g d).card * C₁
  have cp : 0 < C₁ := by norm_num [C₁]
  have hp : (0:ℝ) < F.card := by positivity
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ready)
  have hu (d) (hd : d ∈ S) :
      ((g d).card:ℝ) ≤ (F.card:ℝ)/C₁ + F.card * bit (ok d) := by
    by_cases he : ok d
    · rw [bit_yes he,mul_one]
      exact le_add_of_nonneg_of_le (by positivity) (Nat.cast_le.mpr (card_le_card (sub d hd)))
    · rw [bit_no he,mul_zero,add_zero,le_div_iff₀ cp]
      exact (not_le.mp he).le
  have he := h.trans (sum_le_sum hu)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at he
  change _ ≤ (S.card:ℝ)⁻¹ * ∑ d ∈ S, bit (ok d)
  rw [inv_mul_eq_div,le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ hp
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,show 0 ≤ F.card * (S.card:ℝ) * C₁⁻¹ by positivity]

/-- Success is measured on retained draws. The upper estimate may charge
all untrimmed lists, including rejected draws. -/
theorem often (A B : ℝ) {L : ℝ} (hl : 0 < L)
    {D G : Finset (Aux F θ X t w m)} (ready : G.Nonempty) (sub : G ⊆ D)
    (hf : 0 < F.card) {p q : ℝ}
    (ht : p * D.card ≤ ∑ z ∈ G, truth P A B z)
    (hp : ∑ z ∈ D, pairs P A B z ≤ q * D.card)
    (room : q ≤ L * (p - 10^4 / C₁ * F.card)) :
    1000 / C₁ ≤ (Babai.Law.uniform ready).prob
      (fun d => (F.card:ℝ) ≤ (certified P A B L d).card * C₁) := by
  apply tail G ready (certified P A B L) (fun _ _ => filter_subset _ _) hf
  have ub := (sum_le_sum (s:=G) (fun z _ => waste P A B L z)).trans
    ((sum_le_sum_of_subset_of_nonneg sub
      (fun z _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans hp)
  rw [← mul_sum,sum_sub_distrib] at ub
  have hg := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)
  apply le_of_mul_le_mul_left _ hl
  linarith only [ub,mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) D.card),
    mul_le_mul_of_nonneg_right hg (show 0 ≤ L * (10^4 / C₁) * F.card by unfold C₁; positivity)]

#print axioms often

end Six.PromoBudget
end
end

section
/- Six/PromoNoWide.lean -/
/-!
# Counting narrow answers with no wide tests

In the case t = 0 of paper.tex 3030–3040, the narrow width estimate works
on the full period range. Each output contributes a gcd term and a term
for the last partial shift block.
-/

noncomputable section
namespace Six.PromoNoWide

open Finset Six.CyclePredict Six.PromoShift Six.PromoFalse

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {u : Equiv.Perm α} {d N : ℕ}

/-- The first list supplies the total mass, the second the pointwise
estimate. The allowed pairs may be restricted arbitrarily before applying
the two tests. -/
theorem shifted_list (peak : Peak u d) {Δ R : ℝ}
    (hn : 0 < N) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * N)
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R)
    (T T' : (Fin 0 → Fin N) → α → Finset α)
    (hT : ∀ w y, ((T w y).card : ℝ) ≤ R)
    (hT' : ∀ w y, ((T' w y).card : ℝ) ≤ R)
    (allowed : α → (Fin 0 → Fin N) → Finset (colour u d)) :
    (narrow u d hn T).joint (narrow u d hn T') (fun _ => (N : ℝ)⁻¹ ^ (0 : ℕ))
      (fun w s s' => ∑ x, (((narrow u d hn T).answers (narrow u d hn T')
        allowed w s s' x).card : ℝ)) ≤
      3 * R ^ 2 * ((colour u d).card * (1 + Real.log (Fintype.card α)) * d.divisors.card) +
      3 * (Fintype.card α : ℝ) * R ^ 2 * Δ := by
  let ρ (z : α) := (d.gcd (period u z) : ℝ) / d
  let P : Fin 0 → Kernel u d := Fin.elim0
  let A := narrow u d hn T
  let B := narrow u d hn T'
  have hm (z : α) (w : Fin 0 → Fin N) : (panel hn P z).mass w = (N : ℝ)⁻¹ ^ (0 : ℕ) := by
    simp [TestLaw.mass]
  rw [Narrow.expected_size (panel hn P) A B _ allowed hm]
  calc
    _ ≤ ∑ z : α, (3 * R ^ 2 * ρ z + 3 * R ^ 2 * Δ) := by
      refine sum_le_sum fun z _ => ?_
      have hr : 0 ≤ ρ z := by unfold ρ; positivity
      have hb (w : Fin 0 → Fin N) (x : colour u d) :
          0 ≤ B.prob z w x ∧ B.prob z w x ≤ R * (3 * max (ρ z) Δ) := by
        refine ⟨B.prob_nonneg z w x, ?_⟩
        rw [show B = narrow u d hn T' from rfl, narrow_prob]
        exact peak_narrow peak hn hcut (T' w) (hT' w) x.property z
      have hd : 0 ≤ R * (3 * max (ρ z) Δ) :=
        mul_nonneg hR (mul_nonneg (by norm_num) (hr.trans (le_max_left _ _)))
      have bound := (panel hn P z).large_bound hd (A.prob_nonneg z)
        (fun w => A.prob_sum z w (narrow_width hn T hT z w)) hb
        (fun w x => if x ∈ allowed z w then 1 else 0) (by intro w x; split <;> norm_num)
      simp only [mul_ite, mul_one, mul_zero] at bound
      refine bound.trans ?_
      have hmax : max (ρ z) Δ ≤ ρ z + Δ :=
        max_le (le_add_of_nonneg_right hΔ) (le_add_of_nonneg_left hr)
      calc
        _ = 3 * R ^ 2 * max (ρ z) Δ := by ring
        _ ≤ 3 * R ^ 2 * (ρ z + Δ) := mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = _ := mul_add _ _ _
    _ = 3 * R ^ 2 * (∑ z, ρ z) + 3 * (Fintype.card α : ℝ) * R ^ 2 * Δ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left peak.gcd_sum (by positivity)) _

end Six.PromoNoWide
end
end

section
/- Six/PromoPairs.lean -/
/-! False answer bound on the entire training sample space,
paper.tex 3030–3040. -/

noncomputable section
open Finset Real
open Six.PromoMass Six.PromoBudget Six.PromoHistories Six.PromoDecoder
open Six.PromoAverage Six.PromoShift Six.PromoDistribution Six.PromoRecovery
open Six.CyclePredict Six.PromoCert Six.PromoCross Six.PromoRetention
open scoped Classical

namespace Six.PromoPairs

set_option maxHeartbeats 260000

variable {n s t w h m d D : ℕ} {X : Type}
  {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)]
  (P : Setup u d X D s t w h m) (Z : Original u d t w)

def accept (R : ℝ) (K : Kernel u d) (y : Fin n) :=
  univ.filter fun x => 1/R ≤ K.p y x

omit [Nonempty (colour u d)] in
theorem size {R : ℝ} (hr : 0 < R) (K : Kernel u d) (y : Fin n) :
    ((accept R K y).card:ℝ) ≤ R := by
  have he := (sum_le_sum (s:=accept R K y) (f:=fun _ => 1/R) (g:= K.p y)
    (fun _ h => (mem_filter.mp h).2)).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => K.nonneg _ x)).trans_eq (K.mass y))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hr,one_mul] at he
  exact he

variable (hσ : ∀ i, P.σ i = u ^ i.val)
  (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
  (hN : 1 < P.N)
  (L : Ranks P Z)

include hσ hτ in
theorem score {b : ℕ} {T : Type} (f : T ↪ colour u d) (g : Equiv.Perm (Fin n))
    (a : Fin b → colour u d) (l : Fin b → T) (i : Fin D)
    (hl : ∀ c, f (l c) = (P.τ i).symm (a c)) (x : colour u d) (y : Fin n) :
    checkTest P (encodeTest P.e P.σ (Equiv.refl _) f (i,g,l)) x y =
      (kernel P.e P.B hN (previous P.e g a b le_rfl)).p ((u ^ i.val) y) ((u ^ i.val) x) := by
  let rows := fun j : Fin b =>
    let z := record f P.e (l j)
    (z,z)
  change query P.e P.B P.N Prod.fst (P.τ i) (g ∘ P.σ i) (b,rows) (x,y) = _
  rw [hσ]
  refine (previous_eq P.e P.B P.N P.τ (restrict P hσ) g a le_rfl Prod.fst rows i ?_
    (x,y)).trans (shifted_kernel _ _ hN _ hτ _ _ _ _)
  intro j _
  simp only [rows,record,hl]

def bound (u : Equiv.Perm (Fin n)) (d t : ℕ) (Δ R K : ℝ) :=
  3 * R ^ 2 * ((colour u d).card * (1 + Real.log n) * d.divisors.card) +
    (n:ℝ) * (K * R ^ 2 * (3 * Δ) ^ (t + 1))

include hσ hτ hN in
theorem one_list (peak : Peak u d) {Δ R K : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (hR : 0 < R) (hK : 0 < K) (ht : t=0 → K=1)
    (b : TwoLists m X) :
    avg (fun v i j => pairs P (1/R) (1/K) (shiftedDraw P Z L v i j b)) ≤
      bound u d t Δ R K := by
  let A := fun l => kernel P.e P.B hN (wideRule P Z l)
  let B (v) (g) (x : Fin m → X) :=
    kernel P.e P.B hN (previous P.e g (P.select (broad P Z v) ∘ x) m le_rfl)
  let T := fun v => accept R (B v Z.g₁ b.1)
  let T' := fun v => accept R (B v Z.g₂ b.2)
  let allow := fun z v => univ.filter fun x => 1/K ≤ (panel hn A z).wide univ v x
  have hgate : ∀ z v x, x ∈ allow z v → 1 ≤ K * (panel hn A z).wide univ v x := by
    intro z v x hx
    rw [mul_comm]
    exact (div_le_iff₀ hK).mp (mem_filter.mp hx).2
  have ub : (narrow u d hn T).joint (narrow u d hn T') (fun _ => (D : ℝ)⁻¹ ^ t)
      (fun v i j => ∑ x, (((narrow u d hn T).answers (narrow u d hn T')
        allow v i j x).card : ℝ)) ≤ bound u d t Δ R K := by
    by_cases hp : 0 < t
    · simpa only [Fintype.card_fin, bound] using shifted_list peak hn hcut hΔ hR.le hK.le hp A T T'
        (fun _ _ => size hR _ _) (fun _ _ => size hR _ _) allow hgate
    · have eq : t=0 := Nat.eq_zero_of_not_pos hp
      subst t
      refine (PromoNoWide.shifted_list peak hn hcut hΔ hR.le T T'
        (fun _ _ => size hR _ _) (fun _ _ => size hR _ _) allow).trans_eq ?_
      rw [bound, ht rfl, Fintype.card_fin]
      ring
  refine le_trans ?_ ub
  change _ ≤ avg (fun v i j => ∑ x, (((narrow u d hn T).answers (narrow u d hn T')
    allow v i j x).card : ℝ))
  refine PromoSuccess.avg_mono fun v i j => ?_
  unfold PromoBudget.pairs
  refine sum_le_sum fun x _ => Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  let z := shiftedDraw P Z L v i j b
  obtain ⟨hz,hz',hw⟩ := (mem_filter.mp hy).2
  have tw (l) : checkTest P ((P.code (Equiv.refl _) z).1 l) x y =
      (panel hn A y).p l (v l) x :=
    score P hσ hτ hN (Function.Embedding.refl _) (Z.g l) (Z.x l)
      ((P.τ (v l)).symm ∘ Z.x l) (v l) (fun _ => rfl) x y
  have eq : (∏ l, checkTest P ((P.code (Equiv.refl _) z).1 l) x y) =
      (panel hn A y).wide univ v x := prod_congr rfl fun l _ => tw l
  let f := P.select (broad P Z v)
  have e₁ := score P hσ hτ hN f Z.g₁ (f ∘ b.1) (backLists P Z L v i j b).1 i
    (fun c => L.spec v i (b.1 c)) x y
  have e₂ := score P hσ hτ hN f Z.g₂ (f ∘ b.2) (backLists P Z L v i j b).2 j
    (fun c => L.spec v j (b.2 c)) x y
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hw.trans_eq eq⟩,
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hz.trans_eq e₁⟩⟩,
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hz'.trans_eq e₂⟩⟩⟩

variable [Fintype X]

theorem average_eq (hn : 0 < D) (f : Short t D m X → ℝ) :
    avg (fun v i j => ∑ b, f (v,i,j,b)) =
      (∑ z, f z) / ((D:ℝ)^t * D * D) := by
  have hd : (0:ℝ) < D := by positivity
  simp only [avg,Fintype.sum_prod_type, ← mul_sum,inv_pow,Short]
  field_simp

include hσ hτ hN in
theorem block (peak : Peak u d) {Δ R K : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (hR : 0 < R) (hK : 0 < K) (ht : t=0 → K=1)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x)) :
    (∑ z : Short t D m X, PromoBudget.pairs P (1/R) (1/K)
      (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)) ≤
      bound u d t Δ R K * Fintype.card (Short t D m X) := by
  obtain ⟨L⟩ := ranks_exist P Z (fun v => stable (broad P Z v))
  let f := fun z : Short t D m X => PromoBudget.pairs P (1/R) (1/K)
    (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)
  have he (v i j) : (∑ b, f (v,i,j,b)) =
      ∑ b, PromoBudget.pairs P (1/R) (1/K) (shiftedDraw P Z L v i j b) :=
    (Equiv.sum_comp (backLists P Z L v i j) (fun b => f (v,i,j,b))).symm
  have hb := sum_le_sum (s:=univ) fun b _ =>
    one_list P Z hσ hτ hN L peak hn hcut hΔ hR hK ht b
  rw [← avg_sum, sum_const,card_univ,nsmul_eq_mul] at hb
  simp only [← he] at hb
  rw [average_eq hn,div_le_iff₀ (by positivity)] at hb
  refine hb.trans_eq ?_
  simp only [Short,Shifts,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  ring

include hσ hτ hN in
theorem all_pairs (peak : Peak u d) {Δ R K : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (hR : 0 < R) (hK : 0 < K) (ht : t=0 → K=1)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x)) :
    (∑ z ∈ draws P, PromoBudget.pairs P (1/R) (1/K) z) ≤
      bound u d t Δ R K * (draws P).card := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const,draws,
    sum_image (PromoMass.injective P).injOn,sum_image (PromoMass.injective P).injOn,
    sum_product,sum_product]
  refine sum_le_sum fun g _ => ?_
  rw [Fintype.sum_prod_type (α₁:=PromoTrials.Lists u d t w) (α₂:=Short t D m X),
    Fintype.sum_prod_type (α₁:=PromoTrials.Lists u d t w) (α₂:=Short t D m X)]
  refine sum_le_sum fun x _ => ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact block P ⟨g.1,x,g.2.1,g.2.2⟩ hσ hτ hN peak hn hcut hΔ hR hK ht stable

#print axioms all_pairs

end Six.PromoPairs
end
end

section
/- Six/PromoStrong.lean -/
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
end
end

section
/- Six/CostLog.lean -/
/-!
Integer enclosures for the logarithms in the diameter calculation
(short-conjugates.tex, lines 3211–3308). Extract the binary exponent, then
use the odd-power series with argument at most 1/3. Each term is rounded
down independently. All closed evaluations use ordinary kernel reduction.
-/

namespace Six.CostLog

private def term (x y i : ℕ) : ℕ :=
  let e := 2 * i + 1
  2000000000000000 * x ^ e / (e * y ^ e)

private def partialSum (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => partialSum x y i + term x y i

private def unitLog (a b : ℕ) := partialSum (a - b) (a + b) 16

/-- Lower bound for 10^15 times the logarithm of a positive ratio ≥ 1. -/
def lower (a b : ℕ) : ℕ :=
  let k := Nat.log2 (a / b)
  k * unitLog 2 1 + unitLog a (2 ^ k * b)

/-- Upper bound. Each use of the series loses at most 17 units. -/
def upper (a b : ℕ) : ℕ :=
  lower a b + 17 * (Nat.log2 (a / b) + 1)

private noncomputable def part (t : ℝ) (i : ℕ) :=
  2 * (1 / (2 * (i : ℝ) + 1)) * t ^ (2 * i + 1)

private lemma floor_bounds {n d : ℕ} (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧
      (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hd').2
    exact_mod_cast (Nat.div_mul_le_self n d)
  · apply (div_le_iff₀ hd').2
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (n / d))).le

private lemma term_bounds {x y : ℕ} (hy : 0 < y) (i : ℕ) :
    (term x y i : ℝ) ≤ 1000000000000000 * part ((x : ℝ) / y) i ∧
      1000000000000000 * part ((x : ℝ) / y) i ≤ (term x y i : ℝ) + 1 := by
  let e := 2 * i + 1
  have hd : 0 < e * y ^ e := Nat.mul_pos (Nat.succ_pos _) (pow_pos hy _)
  have hid : 1000000000000000 * part ((x : ℝ) / y) i =
      ((2000000000000000 * x ^ e : ℕ) : ℝ) / ((e * y ^ e : ℕ) : ℝ) := by
    unfold part e
    push_cast
    rw [div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hid]
  exact floor_bounds hd

private lemma sum_bounds {x y : ℕ} (hy : 0 < y) (n : ℕ) :
    (partialSum x y n : ℝ) ≤ 1000000000000000 *
      ∑ i ∈ Finset.range n, part ((x : ℝ) / y) i ∧
    1000000000000000 * (∑ i ∈ Finset.range n, part ((x : ℝ) / y) i) ≤
      (partialSum x y n : ℝ) + n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, Nat.cast_add, Nat.cast_succ, Finset.sum_range_succ, mul_add]
    obtain ⟨h₁, h₂⟩ := term_bounds (x := x) hy n
    exact ⟨add_le_add ih.1 h₁, by linarith only [ih.2, h₂]⟩

private lemma tail_bounds {t s : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3)
    (hs : HasSum (part t) s) :
    0 ≤ s - ∑ i ∈ Finset.range 16, part t i ∧
    s - ∑ i ∈ Finset.range 16, part t i ≤ 1 / 1000000000000000 := by
  have ht' := (hasSum_nat_add_iff' 16).2 hs
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
    (by norm_num : (1:ℝ)/9 < 1)).mul_left (2 * (1/3 : ℝ)^33)
  constructor
  · exact hasSum_le (fun i => by unfold part; positivity) hasSum_zero ht'
  · refine (hasSum_le (fun i => ?_) ht' hg).trans (by norm_num)
    unfold part
    calc
      _ ≤ 2 * 1 * (1/3 : ℝ) ^ (2 * (i + 16) + 1) := by
          have hi : (1 : ℝ) / (2 * ((i + 16 : ℕ) : ℝ) + 1) ≤ 1 := by
            rw [div_le_iff₀ (by positivity)]
            have : (0:ℝ) ≤ ((i + 16 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          gcongr
      _ = 2 * (1/3 : ℝ)^33 * (1/9 : ℝ)^i := by
          rw [show 2 * (i + 16) + 1 = 33 + 2 * i by omega, pow_add, pow_mul,
              show ((1/3:ℝ)^2) = 1/9 by norm_num]
          ring

private lemma unit_bounds {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) (hle' : a ≤ 2*b) :
    (unitLog a b : ℝ) ≤ 1000000000000000 * Real.log ((a : ℝ) / b) ∧
    1000000000000000 * Real.log ((a : ℝ) / b) ≤ (unitLog a b : ℝ) + 17 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hl : (b : ℝ) ≤ a := by exact_mod_cast hle
  have hu : (a : ℝ) ≤ 2*b := by exact_mod_cast hle'
  let t : ℝ := ((a - b : ℕ) : ℝ) / (a + b : ℕ)
  have ht : t = ((a : ℝ) - b) / ((a : ℝ) + b) := by
    rw [← Nat.cast_sub hle, ← Nat.cast_add]
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1/3 := by
    rw [ht, div_le_iff₀ (by positivity)]
    linarith
  have hs : HasSum (part t) (Real.log ((a : ℝ) / b)) := by
    have h' := Real.hasSum_log_one_add (a := (a : ℝ) / b - 1) (by
      rw [sub_nonneg, le_div_iff₀ hb', one_mul]
      exact hl)
    have hden : 0 < (a : ℝ) / b - 1 + 2 := by
      have : 0 ≤ (a : ℝ) / b := by positivity
      linarith
    have ht' : ((a : ℝ) / b - 1) / ((a : ℝ) / b - 1 + 2) = t := by
      rw [ht]
      field_simp
      ring
    rw [ht', show 1 + ((a : ℝ) / b - 1) = (a : ℝ) / b by ring] at h'
    exact h'
  have hsum := sum_bounds (x := a - b) (y := a + b) (by omega) 16
  have htail := tail_bounds ht0 ht1 hs
  unfold t at htail
  unfold unitLog
  norm_num only [Nat.cast_ofNat] at hsum
  constructor
  · linarith only [hsum.1, htail.1]
  · linarith only [hsum.2, htail.2]

/-- All ratios at least one are admitted. No numerical assumptions about the
number of powers of two extracted, or about the logarithms, are needed. -/
theorem bounds {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) :
    (lower a b : ℝ) / 1000000000000000 ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤ (upper a b : ℝ) / 1000000000000000 := by
  let k := Nat.log2 (a / b)
  have hm : 0 < a / b := Nat.div_pos hle hb
  have hk : 2^k * b ≤ a := (Nat.le_div_iff_mul_le hb).1 (Nat.log2_self_le hm.ne')
  have hk' : a ≤ 2 * (2^k * b) := by
    rw [← mul_assoc, ← pow_succ']
    exact ((Nat.div_lt_iff_lt_mul hb).1 Nat.lt_log2_self).le
  have ha := hb.trans_le hle
  have hdiv : Real.log ((a : ℝ) / b) =
      (k : ℝ) * Real.log 2 + Real.log ((a : ℝ) / ((2^k * b : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  have h₂ := unit_bounds (a := 2) (b := 1) (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h₂
  have h₁ := unit_bounds (by positivity) hk hk'
  have hz : 0 ≤ (k : ℝ) := by positivity
  rw [hdiv]
  change ((k * unitLog 2 1 + unitLog a (2 ^ k * b) : ℕ) : ℝ) / _ ≤ _ ∧
    _ ≤ ((k * unitLog 2 1 + unitLog a (2 ^ k * b) + 17 * (k + 1) : ℕ) : ℝ) / _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h₁ ⊢
  constructor
  · linarith only [h₁.1, mul_le_mul_of_nonneg_left h₂.1 hz]
  · linarith only [h₁.2, mul_le_mul_of_nonneg_left h₂.2 hz]

end Six.CostLog
end
