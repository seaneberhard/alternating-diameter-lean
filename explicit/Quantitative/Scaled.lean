import Quantitative.Surface

/-!
# Testing period classes at a lower threshold

Choose the segment length for 4m fixed points. With only m actual
fixed points there are still at least 25q expected hits. The right test
uses the cutoff 25(4m), so the heavy-class exponent is 10000.
-/

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {G : Type*} {B : Finset G} {μ : Law B} {σ : G → A n}
    {ε : ℝ} {q t m H : ℕ} {T D : Finset (Fin n)}

open Finset


namespace Scales
variable (sc : Scales n m t q)
include sc

lemma scaled_base {j : ℕ} (hj : 40000*j ≤ n*m) :
    27 * (3*(t:ℝ)*j) ≤ (q:ℝ)*((n:ℝ)/2)^2 := by
  have hm := sc.m_pos
  have ht : (t:ℝ)*m ≤ 101*q*n := by exact_mod_cast sc.above
  have hr : 40000*(j:ℝ) ≤ (n:ℝ)*m := by exact_mod_cast hj
  have hb := (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) t)).trans
    (show (t:ℝ)*(n*m) ≤ n*(101*q*n) by
      rw [show (t:ℝ)*(n*m) = (n:ℝ)*(t*m) by ring]
      exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n))
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by positivity)
  nlinarith only [hb,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t)
    (Nat.cast_nonneg (α:=ℝ) j)) (Nat.cast_nonneg (α:=ℝ) m)]

lemma scaled_chance {j : ℕ} (hj : 40000*j ≤ n*m) (he : ε ≤ 1) :
    (t.choose q:ℝ) * ((j:ℝ)^q*((1+ε)*(n.descFactorial (2*q):ℝ)⁻¹)) ≤ 1/(n:ℝ)^2 := by
  have hn := sc.n_pos
  have hq := sc.q_pos
  have hd : 0 < (n.descFactorial (2*q):ℝ) :=
    lt_of_lt_of_le (by positivity) (falling_pairs sc.room)
  have h27 : (1+ε)*(n:ℝ)^2 ≤ 27^q := by
    have h3 : (1+ε) ≤ 3^q := by
      have hh : (1000000:ℝ) ≤ n := by exact_mod_cast sc.large
      exact le_trans (by linarith) sc.n_pow
    apply (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) sc.n_pow 2)
      (by positivity) (by positivity)).trans
    rw [← pow_succ',← pow_mul,Nat.mul_comm q,pow_mul]
    norm_num
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2),← mul_assoc,← mul_assoc,
    mul_right_comm _ ((n.descFactorial (2*q):ℝ)⁻¹),← div_eq_mul_inv,div_le_iff₀ hd,one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^q by positivity)
  calc
    _ = ((1+ε)*(n:ℝ)^2)*(((q:ℝ)^q * t.choose q) * (j:ℝ)^q) := by ring
    _ ≤ 27^q*((3*(t:ℝ))^q * (j:ℝ)^q) :=
      mul_le_mul h27 (mul_le_mul_of_nonneg_right (q_choose q t) (by positivity))
        (by positivity) (by positivity)
    _ = (27*(3*(t:ℝ)*j))^q := by simp only [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (sc.scaled_base hj) q
    _ ≤ (q:ℝ)^q * (n.descFactorial (2*q):ℝ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (falling_pairs sc.room) (by positivity)

end Scales


theorem Spread.scaled_matches (h : Spread μ σ k ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hk : 2*q ≤ k) (sc : Scales n m t q) (ht : T.card = t)
    (f g : Perm (Fin n)) {R : Finset (Fin n × Fin n)} (hR : 40000*R.card ≤ n*m) :
    μ.prob (fun a => 3*q ≤ (matchesOn T R f g (σ a)).card) ≤ 1/(n:ℝ)^2 := by
  classical
  let D := (T.powersetCard q).filter (Uncrossed f g)
  have hc : (D.card:ℝ) ≤ (t.choose q:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard,ht])
  apply le_trans _ (sc.scaled_chance hR he')
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine μ.union_bound D (matched σ f g R) ?_ ?_
  · intro a _ ha
    obtain ⟨U,hU,hg,hm⟩ := matches_subset ha
    exact ⟨U,mem_filter.mpr ⟨hU,hg⟩,hm⟩
  intro U hU
  obtain ⟨hu,hg⟩ := mem_filter.mp hU
  exact h.matches he hk (mem_powersetCard.mp hu).2 hg R


end Babai.Alt
end
noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {B U : Finset (A n)} {μ : Law B} {q t m : ℕ} {T : Finset (Fin n)}
  {a b c d V W Z : A n}


namespace Sample
variable (h : Sample μ m t q)
include h


lemma scaled_light (ht : T.card = t) (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 3*q ≤ (matchesOn T (light w (25*m)) f g V).card) ≤ 1/(n:ℝ)^2 := by
  have l : 40000*(light w (25*m)).card ≤ n*m := by
    nlinarith only [light_le w (25*m)]
  exact h.spread.scaled_matches (by positivity) h.error_le le_rfl h.sc ht f g l

lemma scaled_false (ht : T.card = t) (ha : a*w = w*a)
    (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (u : A n) :
    (μ.independent μ).prob (rightTest T w (25*m) q a b u d) ≤ 2/(n:ℝ)^2 := by
  rw [show (2:ℝ)/(n:ℝ)^2 = 1/(n:ℝ)^2 + 1/(n:ℝ)^2 by ring]
  refine μ.conditional μ (by positivity) (h.graph_bound ht u 1 (b⁻¹*d).val) ?_
  intro W _ hW
  refine le_trans (μ.prob_mono ?_) (h.scaled_light ht w d.val (b*signal u W).val)
  intro V _ he
  have hc : 6*q ≤ (rightScore T w (25*m) (word a b u W V) V d).card := he
  have hd := hc.trans ((card_le_card (right_false ha hwrong)).trans (card_union_le _ _))
  omega

end Sample

namespace Sample
variable (h : Sample μ (4*m) t q)
include h

lemma quarter_hits (ht : T.card = t) (hu : (fixed u).card = m) (f : Perm (Fin n)) :
    μ.prob (fun W => (hits T (fixed u) f W⁻¹).card < 12*q) ≤ 1/100 := by
  have hn := h.sc.n_pos
  have hq : 100000 ≤ (q:ℝ) := by exact_mod_cast h.sc.repeats
  have ha : 25*q ≤ T.card*(fixed u).card/(n:ℝ) := by
    rw [ht,hu,le_div_iff₀ (by positivity)]
    have a := h.sc.below
    exact_mod_cast (show 25*q*n ≤ t*m by nlinarith only [a])
  refine le_trans (μ.prob_mono ?_) (h.spread.inverse.few_hits (T:=T) (D:=fixed u)
    (by have := h.sc.repeats;omega) (by positivity) le_rfl h.sc.large f (by linarith only [ha,hq]))
  intro g _ hg
  have hg' : ((hits T (fixed u) f g⁻¹).card:ℝ) < 12*q := by exact_mod_cast hg
  linarith only [hg',ha,hq]

lemma quarter_left (ht : T.card = t) (hu : (fixed u).card = m) (a b : A n) :
    (μ.independent μ).prob (fun p => ¬ leftTest T q a b u a p) ≤ 1/100 := by
  rw [Law.independent_swap,Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) (h.quarter_hits ht hu ((V*b)⁻¹).val)
  intro W _ he
  change ¬ 6*q ≤ (leftScore T (readLeft (word a b u W V) (V*b)) a).card at he
  rw [left_true] at he
  omega

lemma scaled_true (ht : T.card = t) (hu : (fixed u).card = m)
    (hh : (heavy w 1000000 (25*(4*m))).card ≤ m) (ha : a*w = w*a) (b : A n) :
    (μ.independent μ).prob (fun p => ¬ rightTest T w (25*(4*m)) q a b u b p) ≤ 11/1000 := by
  rw [show (11:ℝ)/1000 = 1/100 + 1/1000 by norm_num]
  refine μ.conditional μ (by norm_num) (h.quarter_hits ht hu 1) ?_
  intro W _ hW
  have hD := (Nat.mul_le_mul_left 10000 (hh.trans (by omega : m ≤ 4*m))).trans h.sc.rare
  have hq := h.sc.q_pos
  have ht' : 0 < (hits T (fixed u) 1 W⁻¹).card := by omega
  refine le_trans (μ.prob_mono ?_) (h.spread.few_losses (by omega) h.error_le
    h.sc.n_pos hD ht' b.val)
  intro V _ he
  have hc := (card_le_card (right_true (T:=T) (V:=V) (W:=W) (m:=25*(4*m)) (b:=b) (u:=u)
    ha)).trans (card_union_le _ _)
  change ¬ 6*q ≤ (rightScore T w (25*(4*m)) (word a b u W V) V b).card at he
  omega

end Sample


theorem Sample.scaled_decode (h : Sample μ (4*m) t q)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : (heavy w 1000000 (25*(4*m))).card ≤ m) (hx : t ≤ period w x) :
    (μ.independent μ).prob (fun p => ¬ Decoded U w (25*(4*m)) t q a b u p x) ≤ 1/40 := by
  let T := segment w x t
  have ht : T.card = t := segment_card hx
  have hl : (μ.independent μ).prob
      (fun p => ¬ Decodes U x a (fun d => leftTest T q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (leftTest T q a b u) h.sc.large ?_
      ((h.quarter_left ht hu a b).trans (by norm_num)) ?_
    · intro c hc' d hd' he p
      have e (R : A n) : leftScore T R c = leftScore T R d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold leftTest
      rw [e]
    intro d hd' he
    exact h.left_false_bound ht
      (fun _ hz => mt (segment_agree (hc _ ha) (hc _ hd') hz).mp he) _ _
  have hr : (μ.independent μ).prob
      (fun p => ¬ Decodes U x b (fun d => rightTest T w (25*(4*m)) q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (rightTest T w (25*(4*m)) q a b u) h.sc.large ?_
      (h.scaled_true ht hu hh (hc _ ha) b) ?_
    · intro c hc' d hd' he p
      have e (Z V : A n) : rightScore T w (25*(4*m)) Z V c = rightScore T w (25*(4*m)) Z V d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold rightTest
      rw [e]
    intro d hd' he
    exact h.scaled_false ht (hc _ ha)
      (fun _ hz => mt (segment_agree (hc _ hb) (hc _ hd') hz).mp he) _
  refine le_trans ((μ.independent μ).split_le ?_) ((add_le_add hl hr).trans (by norm_num))
  exact fun _ _ hbad => not_and_or.mp hbad


lemma scale_heavy (w : A n) (m : ℕ) : heavy w 1000000 (25*(4*m)) = heavy w 10000 m := by
  ext x
  simp only [heavy,mem_filter]
  exact and_congr_right fun _ => by omega

end Babai.Alt
end
