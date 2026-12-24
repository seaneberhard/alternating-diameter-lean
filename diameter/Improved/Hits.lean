import Improved.Chance

/-!
# Concentration of the number of useful positions

A direct second moment estimate with a half a percent margin. We can then
afford to lose another half a percent to heavy period classes.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
    {ε : ℝ} {T D : Finset (Fin n)}

lemma concentration (μ : Babai.Law B) (f : G → ℝ) {a : ℝ} (ha : 0 < a)
    (h₁ : 999999999/1000000000*a ≤ μ.mean f)
    (h₂ : μ.mean (fun x => f x^2) ≤ 100000001/100000000*a^2) :
    μ.prob (fun x => f x ≤ 199/200*a) ≤ 1/100 := by
  have hb : (a/200)^2 * μ.prob (fun x => f x ≤ 199/200*a) ≤ μ.mean (fun x => (f x-a)^2) := by
    apply μ.markov (fun _ _ => sq_nonneg _)
    intro x _ hx
    rw [← neg_sq (f x-a)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [μ.deviation] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (a/200)^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le]

lemma pair_factor {x : ℝ} (hn : 100000000000 ≤ (n:ℝ)) (hε : ε ≤ (n:ℝ)⁻¹)
    :
    x^2*((1+ε)*(n.descFactorial 2:ℝ)⁻¹) ≤ 1000000001/1000000000*(x/n)^2 := by
  have hn' : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have hn0 := show (0:ℝ) < n by linarith
  have he : ε * n ≤ 1 := by rwa [← le_div_iff₀ hn0,one_div]
  rw [show (n.descFactorial 2:ℝ) = ((n:ℝ)-1)*n by
        rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn']
        simp,div_pow,div_eq_mul_inv (x^2),mul_left_comm (1000000001/1000000000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith only [hn,mul_le_mul_of_nonneg_right he hn0.le,
    mul_le_mul_of_nonneg_right hn hn0.le]

lemma lower_tail (h : Spread μ σ k ε) (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε ≤ (n:ℝ)⁻¹)
    (hn : Room n) (f : Perm (Fin n))
    (ha : 1000000000 ≤ T.card*D.card/(n:ℝ)) :
    μ.prob (fun g => ((hits T D f (σ g)).card:ℝ) ≤ 199/200*(T.card*D.card/(n:ℝ))) ≤ 1/100 := by
  have hn' : 100000000000 ≤ (n:ℝ) := by linarith only [hn.huge]
  have herr : ε ≤ 1/1000000000 := by
    apply he'.trans
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp : 0 < T.card*D.card/(n:ℝ) := by linarith
  apply concentration μ _ hp
  · exact (mul_le_mul_of_nonneg_right (by linarith : 999999999/1000000000 ≤ 1-ε) hp.le).trans
      (h.first_lower (by omega) T D f)
  refine (h.second_upper hk he _ _ f).trans ?_
  have hb := pair_factor (x:=(T.card:ℝ)*D.card) hn' he'
  generalize (T.card:ℝ)*D.card/n = a at *
  nlinarith only [hb,mul_le_mul_of_nonneg_right herr hp.le,
    mul_le_mul_of_nonneg_right ha hp.le,hp]

lemma losses (h : Spread μ σ k ε) (hk : 1 ≤ k) (he' : ε ≤ 1)
    (hn : 0 < n) (hd : 1000000*D.card ≤ n) (ht : 0 < T.card) (f : Perm (Fin n)) :
    μ.prob (fun g => T.card ≤ 200*(hits T D f (σ g)).card) ≤ 1/1000 := by
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ)/200 by positivity)
  refine le_trans (μ.markov (f:=fun g => ((hits T D f (σ g)).card:ℝ)) (fun _ _ => by positivity)
    (fun g _ hg => ?_)) ((h.first_upper hk T D f).trans ?_)
  · have h' : (T.card:ℝ) ≤ 200*(hits T D f (σ g)).card := by exact_mod_cast hg
    linarith
  have hd' : 1000000*(D.card:ℝ) ≤ n := by exact_mod_cast hd
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) T.card),
    mul_le_mul_of_nonneg_right he' (show (0:ℝ) ≤ T.card*D.card by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) T.card) (Nat.cast_nonneg (α:=ℝ) D.card)]

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q) {a b : A n}
include h

lemma enough (ht : T.card = t) (hu : (fixed u).card = m) (f : Perm (Fin n)) :
    μ.prob (fun W => 100*(hits T (fixed u) f W⁻¹).card < 605*q) ≤ 1/100 := by
  have hq := h.trial.repeats
  have np := h.trial.room.pos
  have ha : log (m:ℝ) ≤ T.card*(fixed u).card/(n:ℝ) := by
    rw [ht,hu,le_div_iff₀ np]
    exact h.trial.below
  refine le_trans (μ.prob_mono ?_) (lower_tail (T:=T) (D:=fixed u) h.spread.inverse
    (by omega) (by positivity) le_rfl h.trial.room f (by linarith only [ha,h.trial.lower,h.trial.room.long]))
  intro g _ hg
  have hg' : 100*((hits T (fixed u) f g⁻¹).card:ℝ) < 605*q := by exact_mod_cast hg
  rw [ht,hu]
  linarith only [hg',h.trial.upper]

lemma left_good (ht : T.card = t) (hu : (fixed u).card = m) (a b : A n) :
    (μ.independent μ).prob (fun p => ¬ leftTest T q a b u a p) ≤ 1/100 := by
  rw [Babai.Law.independent_swap,Babai.Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) (h.enough ht hu ((V*b)⁻¹).val)
  intro W _ he
  change ¬ 6*q ≤ (leftScore T (readLeft (word a b u W V) (V*b)) a).card at he
  rw [left_true] at he
  omega

lemma right_good (ht : T.card = t) (hu : (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (ha : a*w = w*a) (b : A n) :
    (μ.independent μ).prob (fun p => ¬ rightTest T w (lightCap n m t) q a b u b p) ≤ 11/1000 := by
  rw [show (11:ℝ)/1000 = 1/100 + 1/1000 by norm_num]
  refine μ.conditional μ (by norm_num) (h.enough ht hu 1) ?_
  intro W _ hW
  have hq := h.trial.repeats
  have ht' : 0 < (hits T (fixed u) 1 W⁻¹).card := by omega
  refine le_trans (μ.prob_mono ?_) (losses h.spread (by omega) h.error_le
    (by have := h.trial.room.size;omega) hh ht' b.val)
  intro V _ he
  have hc := (card_le_card (right_true (T:=T) (V:=V) (W:=W) (m:=lightCap n m t) (b:=b) (u:=u)
    ha)).trans (card_union_le _ _)
  change ¬ 6*q ≤ (rightScore T w (lightCap n m t) (word a b u W V) V b).card at he
  omega
end Draw
end Diameter250.Code
