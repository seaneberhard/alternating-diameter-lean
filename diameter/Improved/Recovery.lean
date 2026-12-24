import Improved.Decode
import Improved.Choice

/-!
# Decoding on a sparse set of positions

Two distinct inputs with the same record are read correctly at the same
position only when the two left or two right words agree at that position.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

open Classical

lemma common {P Q : Fin n → Prop} (h : Tight S (12*r))
    (hr : 0 ≤ r) (ha : a ∈ ball S (6*r)) (hb : b ∈ ball S (6*r))
    (hne : a ≠ b) (hf : ∀ x, P x → Q x → a.val x = b.val x) :
    ∑ i, bit (P i ∧ Q i) ≤ (n:ℝ)^(804/1000:ℝ) := by
  have hl : b⁻¹*a ∈ ball S (12*r) := by
    rw [show 12*r = 6*r+6*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hb) ha
  rw [bit_sum]
  refine le_trans ?_ (h _ hl (fun e => hne (inv_mul_eq_one.mp e).symm)).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨p,q⟩ := (mem_filter.mp hx).2
  exact mem_fixed.mpr (b.val.symm_apply_eq.mpr (hf x p q))

theorem recover {a' b' u' : A n} (hiso : Tight S (12*r)) (hr : 0 ≤ r)
    (hc : U ⊆ ball S (6*r)) (ha : a ∈ U) (hb : b ∈ U) (ha' : a' ∈ U) (hb' : b' ∈ U)
    (he : word a b u W V = word a' b' u' W V)
    (dif : (a,b,u) ≠ (a',b',u')) :
    ∑ x, bit (Readable U w m t q a b u (W,V) x ∧ Readable U w m t q a' b' u' (W,V) x)
      ≤ (n:ℝ)^(804/1000:ℝ) := by
  by_cases eb : b = b'
  · subst b'
    have ea : a ≠ a' := by
      intro e
      subst a'
      have eu : u = u' := mul_left_cancel (mul_right_cancel (mul_left_cancel he))
      exact dif (by rw [eu])
    exact common hiso hr (hc ha) (hc ha') ea (fun _ p p' => p.left_eq p' ha' he)
  exact common hiso hr (hc hb) (hc hb') eb (fun _ p p' => p.right_eq p' hb' he)

theorem Draw.compact {F : Finset (A n)}
    (h : Draw μ m t q) {N : ℕ} (f : Palette w N m) (hB : B ⊆ ball S r) (hiso : Tight S (12*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (6*r)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (3*r)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (hs : n ≤ 100000000*(goodLetters w t).card) :
    U.card * (U.card * F.card) ≤ n^2*(ball S (18*r)).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) x p := Readable U w (lightCap n m t) t q d.1 d.2.1 d.2.2 p x
  rw [← card_product,← card_product]
  refine list_code (μ:=μ.independent μ) h.trial.room X _ (goodLetters w t) hs E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx x hx'
    simp only [X,mem_product] at hx
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx'
    exact h.decode f hc hx.1 hx.2.1 (hf u hx.2.2) hh hx'
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact word_length hr (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact recover hiso hr hU hx.1 hx.2.1 hy.1 hy.2.1

end Diameter250.Code
