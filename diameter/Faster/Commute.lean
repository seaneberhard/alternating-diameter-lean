import Thirteen.Cancel

/-! Compare short centralisers at two radii. We decode two elements from
the smaller centraliser and a conjugate formed using the larger ball. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster
open Diameter250.XIII Diameter250.Code Classical

variable {n N m k q : ℕ} {w : A n} {S B : Finset (A n)}
    {μ : Babai.Law B} {r s t R : ℝ}

def cent (S : Finset (A n)) (w : A n) (s : ℝ) :=
  log ((commuters S (6*s) w).card : ℝ)

theorem commuter_pos (S : Finset (A n)) (w : A n) (s : ℝ) :
    0 < ((commuters S (6*s) w).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, mem_commuters.mpr ⟨one_ball _ _, by simp⟩⟩)

private lemma record_bound {a b u W V : A n}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (ha : a ∈ ball S (6*s)) (hb : b ∈ ball S (6*s))
    (hu : u ∈ ball S (r+2*t)) (hW : W ∈ ball S r) (hV : V ∈ ball S r) :
    word a b u W V ∈ ball S R := by
  refine ball_mono hR ?_
  rw [show 12*s + 2*t + 4*r = 6*s + (r+6*s) + (r+2*t+2*r) by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (by positivity) (by positivity) ha (mem_ball_mul hr (by positivity) hV hb))
    (conjugate_length (by positivity) hr hu hW)

private lemma decode_card {U F : Finset (A n)}
    (h : Draw μ m k q) (f : Palette w N m) (hB : B ⊆ ball S r)
    (hiso : Tight S (12*s)) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hR : 12*s + 2*t + 4*r ≤ R)
    (hU : U ⊆ ball S (6*s)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (r+2*t)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m k)).card ≤ n)
    (hg : n ≤ 100000000*(goodLetters w k).card) :
    U.card * (U.card * F.card) ≤ n^2 * (ball S R).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) x p :=
    Readable U w (lightCap n m k) k q d.1 d.2.1 d.2.2 p x
  rw [← card_product, ← card_product]
  refine list_code (μ:=μ.independent μ) h.trial.room X _ (goodLetters w k) hg E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx x hx'
    simp only [X,mem_product] at hx
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx'
    exact h.decode f hc hx.1 hx.2.1 (hf u hx.2.2) hh hx'
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact record_bound hr hs ht hR (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact Diameter250.Code.recover hiso hs hU hx.1 hx.2.1 hy.1 hy.2.1

private lemma log_count {x y a b d c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (h : x^2 * b ≤ (y*c) * (d^2*a)) :
    2*log x ≤ log y + log a - log b + (2*log d + log c) := by
  have e := Real.log_le_log (mul_pos (pow_pos hx 2) hb) h
  rw [log_mul (pow_pos hx 2).ne' hb.ne', log_pow,
    log_mul (mul_pos hy hc).ne' (mul_pos (pow_pos hd 2) ha).ne',
    log_mul hy.ne' hc.ne', log_mul (pow_pos hd 2).ne' ha.ne', log_pow,
    Nat.cast_ofNat] at e
  linarith only [e]

/-- The larger centraliser is charged once through the conjugate count.
The two factors on the left both come from the smaller centraliser. -/
theorem commuter_step (hn : Room n) (f : Palette w N m) (up : N ≤ n^3)
    (pw : ShortPowers S r w N) (h : Draw μ m k q) (hB : B ⊆ ball S r)
    (hh : 1000000*(heavy w 1000000 (lightCap n m k)).card ≤ n)
    (hs : n ≤ 100000000*(goodLetters w k).card)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (sep : Tight S (14*t)) :
    2*cent S w s ≤ cent S w t + volume S R - volume S t + (2*log n + log (rootFactor n : ℝ)) := by
  have s0 := hr.trans hrs
  have t0 := s0.trans hst
  have pr : Prepared S t w N :=
    ⟨hn,t0,sep,f.balanced,up,pw.mono (hrs.trans hst)⟩
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*s) w
  let F := conjugates S t (w^j)
  have hU : U ⊆ ball S (6*s) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ v ∈ U, v*w = w*v := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (r+2*t) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact conjugate_length hr t0 (pw j hj hj') hz
  have hf : ∀ v ∈ F, (fixed v).card = m := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact (fixed_conjugate z _).trans he
  have decode := decode_card h f hB (sep.mono (by linarith : 12*s ≤ 14*t))
    hr s0 t0 hR hU hc hF hf hh hs
  have count : U.card^2 * (ball S t).card ≤
      ((commuters S (6*t) w).card * rootFactor n) * (n^2 * (ball S R).card) := by
    calc
      _ ≤ U.card^2 * ((commuters S (6*t) w).card * (rootFactor n * F.card)) :=
        Nat.mul_le_mul_left _ (pr.conjugates_bound hj hj')
      _ = ((commuters S (6*t) w).card * rootFactor n) * (U.card * (U.card * F.card)) := by
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ decode
  have root : 0 < (rootFactor n : ℝ) := by
    have np : 0 < n := Nat.cast_pos.mp hn.pos
    unfold rootFactor
    positivity
  refine log_count (commuter_pos S w s) (commuter_pos S w t)
    (Vtlean.NonVN.card_pos S R) (Vtlean.NonVN.card_pos S t) hn.pos root ?_
  exact_mod_cast count

end Diameter250.Faster
end
