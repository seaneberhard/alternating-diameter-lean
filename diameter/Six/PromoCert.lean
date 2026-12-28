import Six.PromoPayment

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
