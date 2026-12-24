import Improved.Decode
import Improved.Choice

/-!
# Decoding off a common exceptional set

Two successful encodings have a common set of correctly decoded letters of size at least 9n/10^9.
The fixed point bound in the active window makes this sufficient.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

theorem off_set {G I : Type*} [DecidableEq I] {B : Finset G} (μ : Babai.Law B) (X : Finset I) (hx : 0 < X.card) (P : I → G → Prop)
    [∀ g, DecidablePred fun i => ¬ P i g]
    (hp : ∀ i ∈ X, μ.prob (fun g => ¬ P i g) ≤ 1/40) :
    1/2 ≤ μ.prob (fun g => 20*(X.filter fun i => ¬ P i g).card ≤ X.card) := by
  classical
  let P' (i : I) g := ¬ P i g
  have ha : μ.mean (fun g => ((X.filter fun i => ¬ P i g).card:ℝ)) ≤
      (X.card:ℝ)*(1/40) := by
    rw [μ.mean_count X P']
    refine le_trans (sum_le_card_nsmul _ _ _ (fun i hi =>
      hp i hi)) ?_
    rw [nsmul_eq_mul]
  have hn : 0 < (X.card:ℝ) := by positivity
  let Q := fun g => 20*(X.filter fun i => ¬ P i g).card ≤ X.card
  have hf : ((X.card:ℝ)/20) * μ.prob (fun g => ¬ Q g) ≤ (X.card:ℝ)*(1/40) := by
    refine le_trans (μ.markov (fun _ _ => by positivity) ?_) ha
    intro g _ hg
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 20)]
    change ¬ 20*(X.filter fun i => ¬ P i g).card ≤ X.card at hg
    exact_mod_cast (by omega : X.card ≤ (X.filter fun i => ¬ P i g).card * 20)
  rw [μ.complement] at hf
  change 1/2 ≤ μ.prob Q
  nlinarith

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

open Classical in
def errors (U : Finset (A n)) (w : A n) (m t q : ℕ)
    (a b u : A n) (p : A n × A n) :=
  (univ \ shortCycles w t).filter fun x => ¬ Decoded U w m t q a b u p x

def Success (U : Finset (A n)) (w : A n) (m t q : ℕ)
    (a b u : A n) (p : A n × A n) : Prop :=
  20*(errors U w m t q a b u p).card ≤ (goodLetters w t).card

theorem Draw.success (h : Draw μ m t q) {N : ℕ} (f : Palette w N m)
    (hs : n ≤ 100000000*(goodLetters w t).card)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n)
    :
    1/2 ≤ (μ.independent μ).prob (Success U w (lightCap n m t) t q a b u) := by
  classical
  have ht (x : Fin n) (hx : x ∈ goodLetters w t) :
      (μ.independent μ).prob (fun p => ¬ Decoded U w (lightCap n m t) t q a b u p x) ≤ 1/40 := by
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx
    exact h.decode f hc ha hb hu hh hx
  have np : 0 < n := by have := h.trial.room.size;omega
  have he := off_set (μ.independent μ) (goodLetters w t)
    (by omega) (fun x p => Decoded U w (lightCap n m t) t q a b u p x) ht
  exact he

lemma agree {D E F : Finset (Fin n)} (hn : Room n) (h : Tight S (12*r))
    (hr : 0 ≤ r) (ha : a ∈ ball S (6*r)) (hb : b ∈ ball S (6*r))
    {z : ℕ} (hs : n ≤ 100000000*z) (hz : z + F.card = n)
    (hd : 20*D.card ≤ z) (he : 20*E.card ≤ z)
    (hf : ∀ x, x ∉ F → x ∉ D → x ∉ E → a.val x = b.val x) : a = b := by
  by_contra hne
  have hl : b⁻¹*a ∈ ball S (12*r) := by
    rw [show 12*r = 6*r+6*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hb) ha
  have hc := h.looser hn.one.le _ hl (fun e => hne (inv_mul_eq_one.mp e).symm)
  have hu : moved (b⁻¹*a) ⊆ F ∪ (D ∪ E) := by
    intro x hx
    by_contra hh
    simp only [mem_union,not_or] at hh
    have he' := hf x hh.1 hh.2.1 hh.2.2
    exact (mem_support.mp hx) (b.val.symm_apply_eq.mpr he')
  have hm := (card_le_card hu).trans (card_union_le _ _)
  have hde := card_union_le D E
  have near : 1000000000*((fixed (b⁻¹*a)).card:ℝ) < n :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hc (by norm_num)) hn.tiny
  have far : 1000000000*(fixed (b⁻¹*a)).card < n := by exact_mod_cast near
  have := fixed_count (b⁻¹*a)
  omega

theorem recover {a' b' u' : A n} (hn : Room n) (hiso : Tight S (12*r)) (hr : 0 ≤ r)
    (hs : n ≤ 100000000*(goodLetters w t).card) (hc : U ⊆ ball S (6*r))
    (ha : a ∈ U) (hb : b ∈ U) (ha' : a' ∈ U) (hb' : b' ∈ U)
    (h : Success U w m t q a b u (W,V)) (h' : Success U w m t q a' b' u' (W,V))
    (he : word a b u W V = word a' b' u' W V) :
    (a,b,u) = (a',b',u') := by
  classical
  have dec {a b u : A n} {x : Fin n} (hx' : x ∉ shortCycles w t)
      (hx : x ∉ errors U w m t q a b u (W,V)) :
      Decoded U w m t q a b u (W,V) x := by
    simpa [errors,hx'] using hx
  unfold Success at h h'
  have eb := agree hn hiso hr (hc hb) (hc hb') hs (card_letters w t) h h'
    (fun _ hh hx hx' => (dec hh hx).right_eq (dec hh hx') hb' he)
  subst b'
  have ea := agree hn hiso hr (hc ha) (hc ha') hs (card_letters w t) h h'
    (fun _ hh hx hx' => (dec hh hx).left_eq (dec hh hx') ha' he)
  subst a'
  have eu : u = u' := mul_left_cancel (mul_right_cancel (mul_left_cancel he))
  rw [eu]

theorem Draw.compact {F : Finset (A n)}
    (h : Draw μ m t q) {N : ℕ} (f : Palette w N m) (hB : B ⊆ ball S r) (hiso : Tight S (12*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (6*r)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (3*r)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (hs : n ≤ 100000000*(goodLetters w t).card) :
    U.card * (U.card * F.card) ≤ 2*(ball S (18*r)).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) := Success U w (lightCap n m t) t q d.1 d.2.1 d.2.2
  rw [← card_product,← card_product]
  refine (μ.independent μ).coding X _ E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx
    exact h.success f hs hc hx.1 hx.2.1 (hf u hx.2.2) hh
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact word_length hr (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact recover h.trial.room hiso hr hs hU hx.1 hx.2.1 hy.1 hy.2.1

end Diameter250.Code
