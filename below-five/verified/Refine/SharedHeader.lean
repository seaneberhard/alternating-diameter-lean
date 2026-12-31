import Formation.Step32

/-!
# Record one word in full and the others by quotients

All t + 2 recorded words have the same right factor. Once one of them
is specified, each of the remaining t + 1 choices is constrained both
by the original ball and by a second, smaller ball around that word.
The first two proofs adapt the counting interface of Six.PromoCert.
-/

noncomputable section
namespace Six.PromoCert
open Real Finset Babai Babai.Alt
open PromoDecoder PromoMask PromoRecovery PromoSplit PromoTraining PromoKernel
open PromoCriterion PromoPrefix PromoMoment MomentTraining
open scoped Classical

set_option maxHeartbeats 260000
variable {n s t w h m k a : ℕ} {θ X : Type} {F : Finset (Fin n)}
variable (P : Plan F (Fin n) θ X s t w h m)

variable [Fintype X] [Nonempty F] [NeZero n] [DecidableEq θ]

theorem sharedPrice {W : Finset (A n)} (G : Finset (Aux F θ X t w m))
    (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (Header (Fin n) θ t)) {A₀ U c : ℝ} (charge : (C.card:ℝ) ≤ A₀^(t+2)) (b v K J : ℝ) (V : A n)
    (hkeep : ∀ z ∈ G, (actual P).Good len a F.card b v K J (Equiv.refl _) z)
    (hpool : ∀ x ∈ W, ∀ z ∈ G, header (P.code (hidden V x) z) ∈ C)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : A₀^(t+2) * ((n:ℝ)^s * exp U *
        exp (2 * k * log F.card + 2 * k * (b + a * v) + 4 * K + J)) ≤ G.card * c) :
    (((W ×ˢ G).image (recordCode P V)).card : ℝ) ≤ G.card * c := by
  let S := (W ×ˢ G).image (recordCode P V)
  have hs : ∀ r ∈ S, ∃ M z, (actual P).Good len a F.card b v K J M z ∧
      (actual P).code M z = r := by
    intro r hr
    obtain ⟨⟨x,z⟩, hx, rfl⟩ := mem_image.mp hr
    exact ⟨hidden V x,z,(good_iff P len a F.card b v K J _ _).mpr
      (hkeep z (mem_product.mp hx).2),rfl⟩
  have sub : S.image header ⊆ C := by
    intro r hr
    obtain ⟨_,hr₁,rfl⟩ := mem_image.mp hr
    obtain ⟨⟨x,z⟩, h, rfl⟩ := mem_image.mp hr₁
    exact hpool x (mem_product.mp h).1 z (mem_product.mp h).2
  have he : (((S.image header).card):ℝ) ≤ A₀^(t+2) := by
    exact (Nat.cast_le.mpr (card_le_card sub)).trans charge
  have hb := occupied_count (actual P) len ha hN hB (score_pos P hN) S hs hU
  rw [Fintype.card_fin] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans hroom)

/-- The remaining success hypothesis concerns only the actual unmasked
threshold tests on retained draws. -/
def sharedForecast {W E : Finset (A n)} {usable : A n → Prop} (G : Finset (Aux F θ X t w m))
    (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    (C : Finset (Header (Fin n) θ t)) {A₀ U c : ℝ} (charge : (C.card:ℝ) ≤ A₀^(t+2)) (b v K J : ℝ)
    (hkeep : ∀ z ∈ G, (actual P).Good len a F.card b v K J (Equiv.refl _) z)
    (hpool : ∀ V ∈ E, usable V → ∀ x ∈ W, ∀ z ∈ G, header (P.code (hidden V x) z) ∈ C)
    (hU : ∀ d ≤ s, ∀ z : Fin d ↪ Fin n, log (PromoInsert.imagesIn P.e P.B z).card ≤ U)
    (hroom : A₀^(t+2) * ((n:ℝ)^s * exp U *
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
    convert sharedPrice P G len ha hN hB C charge b v K J V hkeep (hpool V hv hu) hU hroom using 1
    congr 3
    exact Subsingleton.elim _ _
  width := fun _ _ _ r _ => width P α β hL r
  correct := fun V _ _ x _ z _ i hi => correct P α β L (hidden V x) z i hi

#print axioms sharedForecast

end Six.PromoCert
end

noncomputable section
open Real Finset Babai.Alt
open scoped Classical
namespace Six.QuotientHeader
open PromoSplit
variable {n D t : ℕ}

abbrev Pair (n D : ℕ) := Fin D × Equiv.Perm (Fin n)

def pairs (D : ℕ) (B : Finset (A n)) : Finset (Pair n D) :=
  univ ×ˢ B.image Subtype.val

def choices (B B' : Finset (A n)) (a : Pair n D) : Finset (Pair n D) :=
  (pairs D B).filter fun b => b.2 * a.2⁻¹ ∈ B'.image Subtype.val

def family (B B' : Finset (A n)) (D t : ℕ) : Finset (Header (Fin n) (Fin D) t) :=
  (pairs D B).biUnion fun a =>
    (Fintype.piFinset fun _ : Fin t => choices B B' a) ×ˢ ({a} ×ˢ choices B B' a)

theorem countPairs (B : Finset (A n)) : (pairs D B).card = D * B.card := by
  rw [pairs,card_product,card_univ,Fintype.card_fin,card_image_of_injective _ Subtype.val_injective]

theorem countChoices (B B' : Finset (A n)) (a : Pair n D) :
    (choices B B' a).card ≤ D * min B.card B'.card := by
  have sub : (choices B B' a).card ≤ (pairs D B).card :=
    card_le_card (filter_subset _ _)
  let f : Pair n D → Pair n D := fun b => (b.1,b.2*a.2⁻¹)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have h₁ : x = x' := congrArg Prod.fst h
    have h₂ : y*a.2⁻¹ = y'*a.2⁻¹ := congrArg Prod.snd h
    exact Prod.ext h₁ (mul_right_cancel h₂)
  have bound : (choices B B' a).card ≤ (pairs D B').card := by
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩
  rw [countPairs] at sub bound
  rcases le_total B.card B'.card with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

theorem cardinal (B B' : Finset (A n)) (D t : ℕ) :
    (family B B' D t).card ≤ D * B.card * (D * min B.card B'.card)^(t+1) := by
  unfold family
  refine card_biUnion_le.trans ?_
  apply le_trans (b:=(∑ _a ∈ pairs D B, (D * min B.card B'.card)^(t+1)))
  · apply sum_le_sum
    intro a _
    simp only [card_product,card_singleton,one_mul,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    rw [← pow_succ]
    exact Nat.pow_le_pow_left (countChoices B B' a) _
  rw [sum_const,smul_eq_mul,countPairs]

def meanPrice (t : ℕ) (x y : ℝ) := (x+((t:ℝ)+1)*min x y)/((t:ℝ)+2)

theorem bill {B B' : Finset (A n)} (D t : ℕ) {x y U : ℝ}
    (hb : 0 < (B.card:ℝ)) (hc : 0 < (B'.card:ℝ))
    (fee : log (B.card:ℝ) ≤ (1+x)*U) (fee' : log (B'.card:ℝ) ≤ (1+y)*U) :
    ((family B B' D t).card:ℝ) ≤
      ((D:ℝ) * exp ((1+meanPrice t x y)*U))^(t+2) := by
  have cheap : ((min B.card B'.card:ℕ):ℝ) ≤ exp ((1+min x y)*U) := by
    rcases le_total x y with e|e
    · rw [min_eq_left e]
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans ((log_le_iff_le_exp hb).mp fee)
    rw [min_eq_right e]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans ((log_le_iff_le_exp hc).mp fee')
  have h : (B.card:ℝ) ≤ exp ((1+x)*U) := (log_le_iff_le_exp hb).mp fee
  apply (Nat.cast_le (α:=ℝ) |>.mpr (cardinal B B' D t)).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg D)) (t+1))
    (by positivity) (by positivity))
  rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul,mul_mul_mul_comm,← exp_add,
    show (D:ℝ)*(D:ℝ)^(t+1) = (D:ℝ)^(t+2) by rw [pow_succ _ (t+1),mul_comm]]
  apply le_of_eq
  congr 2
  unfold meanPrice
  push_cast
  field_simp
  ring

end Six.QuotientHeader
end

section
noncomputable section
open Finset Babai.Alt
open scoped Classical
namespace Six.Training
open PromoMass PromoHistories PromoRecovery PromoMoment PromoSplit CyclePredict
open WalkStabiliser QuotientHeader

variable {n d D s t w h m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Metric (A n) E} {x y u : A n} {r R : ℝ}

private theorem record_word (hr : 0 ≤ r) (hy : y ∈ ball M ((R+1)*r)) (hx : x ∈ ball M r)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ (ball M r).image Subtype.val)
    {i : ℕ} (hp : len M (u^i) ≤ r/10^80) :
    outputMap (hidden y x) (u.val^i) g ∈ (ball M ((R+3.01)*r)).image Subtype.val := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  have inv (v : A n) : len M v⁻¹ = len M v := TraceQuotients.ell_inv _ _ _ M.inv _
  have hm := (inv (x⁻¹*y)).trans_le
    (len_mul M ((inv x).trans_le ((mem_ball M).mp hx)) ((mem_ball M).mp hy))
  refine mem_image.mpr ⟨a * u^i * (x⁻¹*y)⁻¹, (mem_ball M).mpr ?_, ?_⟩
  · exact (len_mul M (len_mul M ((mem_ball M).mp ha) hp) hm).trans (by linarith only [hr])
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv,
      Subgroup.coe_mul, Subgroup.coe_inv]
    rfl


private theorem record_pair (hr : 0 ≤ r)
    {g g' : Equiv.Perm (Fin n)} (hg : g ∈ (ball M r).image Subtype.val)
    (hg' : g' ∈ (ball M r).image Subtype.val)
    {i j : ℕ} (hp : len M (u^i) ≤ r/10^80) (hp' : len M (u^j) ≤ r/10^80)
    (a : Equiv.Perm (Fin n)) :
    outputMap a (u.val^i) g * (outputMap a (u.val^j) g')⁻¹ ∈
      (ball M (2.01*r)).image Subtype.val := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hg'
  have inv (v : A n) : len M v⁻¹ = len M v := TraceQuotients.ell_inv _ _ _ M.inv _
  refine mem_image.mpr ⟨b*u^i*(c*u^j)⁻¹,(mem_ball M).mpr ?_,?_⟩
  · exact (len_mul M (len_mul M ((mem_ball M).mp hb) hp)
      ((inv (c*u^j)).trans_le (len_mul M ((mem_ball M).mp hc) hp'))).trans
        (by linarith only [hr])
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_pow,Subgroup.coe_inv,Subgroup.coe_mul,Subgroup.coe_pow]
  change _ = (b.val*u.val^i*a⁻¹) * (c.val*u.val^j*a⁻¹)⁻¹
  rw [mul_inv_rev (c.val*u.val^j) a⁻¹,← mul_assoc, mul_inv_cancel_right]

theorem shared_header_bound {X : Type} [Fintype X]
    {z : Draw (colour u.val d) (Fin n) (Fin D) X t w m}
    (P : Setup u.val d X D s t w h m)
    (hr : 0 ≤ r) (hσ : ∀ i, P.σ i = u.val ^ i.val)
    (hpow : ∀ l : ℕ, 0 < l → l ≤ 10000 * D → len M (u^l) ≤ r/10^80)
    (hB : P.B = (ball M r).image Subtype.val)
    (hy : y ∈ ball M ((R+1)*r)) (hx : x ∈ ball M r) (hz : z ∈ draws P) :
    header (P.code (hidden y x) z) ∈
      family (ball M ((R+3.01)*r)) (ball M (2.01*r)) D t := by
  have shifts (i : Fin D) : len M (u^i.val) ≤ r/10^80 := by
    by_cases hi : i.val = 0
    · rw [hi,pow_zero]
      exact (mem_ball M).mp (ball_one M (by positivity))
    exact hpow _ (Nat.pos_of_ne_zero hi) (by omega)
  let pair (i : Fin D) (g : Equiv.Perm (Fin n)) := (i,outputMap (hidden y x) (P.σ i) g)
  have single (i : Fin D) (g : Equiv.Perm (Fin n)) (hg : g ∈ P.B) :
      pair i g ∈ pairs D (ball M ((R+3.01)*r)) := by
    unfold pair
    rw [hσ]
    rw [hB] at hg
    exact mem_product.mpr ⟨mem_univ _,record_word hr hy hx hg (shifts i)⟩
  have both (j : Fin D) (g' : Equiv.Perm (Fin n)) (hg' : g' ∈ P.B)
      (i : Fin D) (g : Equiv.Perm (Fin n)) (hg : g ∈ P.B) :
      pair i g ∈ choices (ball M ((R+3.01)*r)) (ball M (2.01*r)) (pair j g') := by
    refine mem_filter.mpr ⟨single i g hg,?_⟩
    rw [hB] at hg hg'
    simp only [pair,hσ]
    exact record_pair hr hg hg' (shifts i) (shifts j) _
  obtain ⟨⟨g,aux⟩,hg,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,hn⟩ := mem_product.mp (mem_product.mp hg).1
  obtain ⟨h₁,h₂⟩ := mem_product.mp hn
  let a := pair aux.2.2.1 g.2.1
  have other := both aux.2.2.1 g.2.1 h₁
  refine mem_biUnion.mpr ⟨a,single _ _ h₁,mem_product.mpr ⟨?_,?_⟩⟩
  · exact Fintype.mem_piFinset.mpr
      (fun i => other (aux.2.1 i) (g.1 i) (Fintype.mem_piFinset.mp hw i))
  exact mem_product.mpr ⟨mem_singleton_self a,other aux.2.2.2.1 g.2.2 h₂⟩

end Six.Training
end
end

#print axioms Six.QuotientHeader.bill
#print axioms Six.Training.shared_header_bound
