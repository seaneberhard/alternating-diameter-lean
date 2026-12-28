import Six.PromoCert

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
