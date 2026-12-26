import Improved.Recovery

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.XIII
open Diameter250.Code Classical

variable {n t m q : ℕ} {w : A n} {S B U : Finset (A n)} {r : ℝ} {μ : Babai.Law B}

private lemma record_length {a b u W V : A n} (hr : 0 ≤ r)
    (ha : a ∈ ball S (12*r)) (hb : b ∈ ball S (12*r))
    (hu : u ∈ ball S (13*r)) (hW : W ∈ ball S r) (hV : V ∈ ball S r) :
    word a b u W V ∈ ball S (40*r) := by
  rw [show 40*r = 12*r+(r+12*r)+(13*r+2*r) by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (by positivity) (by positivity) ha (mem_ball_mul hr (by positivity) hV hb))
    (conjugate_length (by positivity) hr hu hW)

/-- Apply the decoding estimate to conjugates from the whole intermediate ball. -/
theorem compact {F : Finset (A n)}
    (h : Draw μ m t q) {N : ℕ} (f : Palette w N m) (hB : B ⊆ ball S r)
    (hiso : Tight S (24*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (12*r)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (13*r)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n)
    (hs : n ≤ 100000000*(goodLetters w t).card) :
    U.card * (U.card * F.card) ≤ n^2*(ball S (40*r)).card := by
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
    exact record_length hr (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  rw [show 24*r = 12*(2*r) by ring] at hiso
  rw [show 12*r = 6*(2*r) by ring] at hU
  exact Diameter250.Code.recover hiso (by positivity) hU hx.1 hx.2.1 hy.1 hy.2.1

end Diameter250.XIII
