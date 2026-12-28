import Six.PromoTrials

/-! Counting retained training draws among all auxiliary draws,
paper.tex lines 3023–3028, 3050–3056 and 3076. -/

noncomputable section

namespace Six.PromoMass
open Finset Real PromoInsert PromoHistories PromoSelector PromoDecoder PromoAverage
open CyclePredict PromoSplit PromoRecovery PromoSuccess PromoRetention PromoTrials
open PromoCross PromoKernel
open scoped Classical

set_option maxHeartbeats 250000
variable {β X : Type*} {d t m w D s h k a : ℕ}

abbrev Short (t D m : ℕ) (X : Type*) := Shifts t D × Fin D × Fin D × TwoLists m X

theorem normalized [Fintype X] (hn : 0 < D) (f : Short t D m X → Prop) :
    avg (fun v i j => ((univ.filter (fun x => ¬ f (v,i,j,x))).card:ℝ)) =
      ((univ.filter fun x => ¬ f x).card : ℝ) / ((D:ℝ)^t * D * D) := by
  have hd : (0:ℝ) < D := by positivity
  simp only [avg, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Fintype.sum_prod_type, ← mul_sum, inv_pow, Short]
  field_simp

theorem retain [Fintype X] (hn : 0 < D) (f : Short t D m X → Prop) {δ : ℝ}
    (h : avg (fun v i j => ((univ.filter (fun x => ¬ f (v,i,j,x))).card:ℝ)) ≤
      Fintype.card (TwoLists m X) * δ) :
    (1-δ) * Fintype.card (Short t D m X) ≤ ((univ.filter f).card:ℝ) := by
  rw [normalized hn, div_le_iff₀ (by positivity)] at h
  have hp : ((univ.filter f).card:ℝ) + ((univ.filter fun x => ¬ f x).card : ℝ) =
      Fintype.card (Short t D m X) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=univ) f).trans card_univ
  have he : (Fintype.card (Short t D m X):ℝ) =
      Fintype.card (TwoLists m X) * ((D:ℝ)^t * D * D) := by
    simp only [Short, Shifts, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow]
    ring
  rw [he] at hp ⊢
  linarith only [h,hp]


theorem portion {A B : Type*} [Fintype A] [Fintype B] (f : A × B → Prop)
    (S : Finset A) {p q : ℝ} (hq : 0 ≤ q) (hp : p * Fintype.card A ≤ (S.card:ℝ))
    (hf : ∀ a ∈ S, q * Fintype.card B ≤ ((univ.filter fun b => f (a,b)).card : ℝ)) :
    p * q * Fintype.card (A × B) ≤ ((univ.filter f).card : ℝ) := by
  calc
    _ = p * Fintype.card A * (q * Fintype.card B) := by
      rw [Fintype.card_prod,Nat.cast_mul]; ring
    _ ≤ S.card * (q * Fintype.card B) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = ∑ _ ∈ S, q * (Fintype.card B:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ S, ((univ.filter fun b => f (a,b)).card : ℝ) := sum_le_sum hf
    _ ≤ ∑ a, ((univ.filter fun b => f (a,b)).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by simp only [card_filter,Fintype.sum_prod_type,Nat.cast_sum]

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β} [Nonempty (colour u d)]
variable (P : Setup u d X D s t w h m)

abbrev Bundle (u : Equiv.Perm β) (d t w D m : ℕ) (X : Type*) :=
  Lists u d t w × Short t D m X

abbrev Words (β : Type*) (t : ℕ) :=
  (Fin t → Equiv.Perm β) × Equiv.Perm β × Equiv.Perm β

def pack (g : Words β t) (z : Bundle u d t w D m X) :
    Draw (colour u d) β (Fin D) X t w m :=
  draw (fixed P ⟨g.1,z.1,g.2.1,g.2.2⟩ z.2.1 z.2.2.1 z.2.2.2.1) z.2.2.2.2

omit [Nonempty (colour u d)] [DecidableEq β] in
theorem injective :
    Function.Injective (fun x : Words β t × Bundle u d t w D m X => pack P x.1 x.2) := by
  rintro ⟨⟨g,g₁,g₂⟩,x,v,i,j,p,q⟩ ⟨⟨g',g₁',g₂'⟩,x',v',i',j',p',q'⟩ he
  simp only [pack, draw, fixed, broad, Prod.mk.injEq, funext_iff, Function.comp_apply] at he ⊢
  exact ⟨⟨fun l => (he.1 l).2.1, he.2.1.2.1, he.2.2.2.1⟩,
    fun l c => (P.τ (v l)).symm.injective (by
      have hx := (he.1 l).2.2 c
      rw [← (he.1 l).1] at hx
      exact hx),
    fun l => (he.1 l).1, he.2.1.1, he.2.2.1, he.2.1.2.2, he.2.2.2.2⟩

variable [Fintype X] [Nonempty X] [DecidableEq X]

def success (len : h+k=m) (a : ℕ) (b V H J : ℝ)
    (g : Words β t) (z : Bundle u d t w D m X) : Prop :=
  (actual P).Good len a (colour u d).card b V H J (Equiv.refl β) (pack P g z)

theorem retained (hd : 0 < d) (hD : 4 * d ≤ D)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hc : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    (ht : 0 < t) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    {K U : ℝ} (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log K)
    (hu : ∀ y : Fin (w+1) → β, log (imagesIn P.e P.B y).card ≤ U)
    (peak : Peak u d) {Δ : ℝ}
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hcard : ((colour u d).card:ℝ) ≤ P.N)
    {ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn P.e P.B y).card ≤ U)
    (herr : error P.N Δ b ε u d k a ≤ 1) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      ∀ g : Words β t, (∀ i, g.1 i ∈ P.B) → g.2.1 ∈ P.B → g.2.2 ∈ P.B →
      0.00002 * (1-error P.N Δ b ε u d k a) * Fintype.card (Bundle u d t w D m X) ≤
      ((univ.filter (success ({P with select:=sel}) len a b (log K)
        (allowance U P.N ε m h k) ε g)).card:ℝ) := by
  obtain ⟨sel,stable,he⟩ := wide_trials P hd hD hσ hτ hN hc ht hB hK hlength hsize hu
  refine ⟨sel,fun g hg hg₁ hg₂ => ?_⟩
  obtain ⟨S,hs,ok⟩ := he g.1 hg
  have hn : 0 < D := by omega
  refine portion _ S (sub_nonneg.mpr herr) hs (fun x hx => retain hn _ ?_)
  let R : Setup u d X D s t w h m := {P with select:=sel}
  let Z : Original u d t w := ⟨g.1,x,g.2.1,g.2.2⟩
  have hbad := bad_average R Z hσ hτ peak hn hcut hΔ
    (fun v => stable (broad R Z v)) len hh hk ha hN hcard hB hg₁ hg₂ b hε hU himages
    univ (fun v _ => ok x hx g.2.1 g.2.2 v)
  simp only [mem_univ, ite_true] at hbad
  exact hbad

#print axioms retained

/-- All t+2 test words are sampled in the same ball. -/
def tuples (B : Finset (Equiv.Perm β)) (t : ℕ) : Finset (Words β t) :=
  (Fintype.piFinset fun _ : Fin t => B) ×ˢ (B ×ˢ B)

def draws : Finset (Draw (colour u d) β (Fin D) X t w m) :=
  (tuples P.B t ×ˢ (univ : Finset (Bundle u d t w D m X))).image
    (fun x => pack P x.1 x.2)

omit [DecidableEq β] [Nonempty (colour u d)] [Nonempty X] [DecidableEq X] in
theorem draws_card :
    (draws P).card = P.B.card^(t+2) * (colour u d).card^(w*t) * D^(t+2) *
      (Fintype.card X)^(2*m) := by
  rw [draws, card_image_of_injective _ (injective P)]
  simp only [tuples, card_product, Fintype.card_piFinset, prod_const, card_univ, Bundle, Lists,
    Short, Shifts, TwoLists, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, pow_add, pow_mul]
  ring

omit [Nonempty X] [Nonempty (colour u d)] [DecidableEq X] in
theorem draws_fraction (len : h+k=m) (a : ℕ) (b V H J : ℝ) {p : ℝ}
    (hf : ∀ g : Words β t, (∀ i, g.1 i ∈ P.B) → g.2.1 ∈ P.B → g.2.2 ∈ P.B →
      p * Fintype.card (Bundle u d t w D m X) ≤
      ((univ.filter (success P len a b V H J g)).card:ℝ)) :
    p * (draws P).card ≤
      (((draws P).filter ((actual P).Good len a (colour u d).card b V H J (Equiv.refl β))).card:ℝ) := by
  have he := injective P
  rw [draws, filter_image, card_image_of_injective _ he, card_image_of_injective _ he,
    card_product, card_univ, Nat.cast_mul]
  calc
    _ = ∑ _g ∈ tuples P.B t, p * (Fintype.card (Bundle u d t w D m X):ℝ) := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ g ∈ tuples P.B t, ((univ.filter (success P len a b V H J g)).card:ℝ) := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨hg₁,hg₂⟩ := mem_product.mp hg
      exact hf g (Fintype.mem_piFinset.mp hg₁) (mem_product.mp hg₂).1 (mem_product.mp hg₂).2
    _ = _ := by
      simp only [card_filter, Nat.cast_sum, sum_product, success]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr 2

end Six.PromoMass
