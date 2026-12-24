import Improved.Chance
import Improved.Lucky
import Improved.Tilt

/-!
# Concentration of the number of useful positions

The right test requires a rare upper tail. Once the first mask is
fixed we still have an ordinary concentration estimate on the left.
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

lemma Trial.many (h : Trial n m t q) : 10^9 ≤ (t:ℝ)*m/n := by
  have a : 2/3 * log (m:ℝ) ≤ (t:ℝ)*m/n :=
    (le_div_iff₀ h.room.pos).mpr h.below
  linarith only [a,h.lower,h.room.long]

lemma Trial.far (h : Trial n m t q) {i : ℕ} (hi : (i:ℝ) ≤ log n) :
    10^12*(i:ℝ)^2 ≤ t ∧ 10^12*(i:ℝ)^2 ≤ m := by
  have hn := h.room
  have lp := hn.plus
  have np := hn.pos
  have mp := h.mp
  have low : 10^12*(i:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 8+2 by decide,pow_add]
    exact mul_le_mul (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide)))
      (pow_le_pow_left₀ (by positivity) hi 2) (by positivity) (by positivity)
  constructor
  · apply le_of_mul_le_mul_right _ mp
    refine (mul_le_mul low h.high mp.le (by positivity)).trans ?_
    have up := hn.power (x:=804/1000) (y:=1) (by norm_num)
    rw [rpow_one] at up
    have v := (le_div_iff₀ np).mp h.many
    linarith only [up,v,np]
  have sm := hn.power (x:=0) (y:=1/2) (by norm_num)
  rw [rpow_zero,mul_one,←Real.sqrt_eq_rpow] at sm
  have root : √(n:ℝ) ≤ m := by
    rw [←log_le_log_iff (sqrt_pos_of_pos np) mp,log_sqrt np.le]
    linarith only [h.lower]
  exact low.trans (sm.trans root)

lemma slow_cost (hn : Room n) :
    8*exp (93/1000*log (n:ℝ)) ≤ cost n := by
  have u := hn.power (x:=93/1000) (y:=94/1000) (by norm_num)
  rw [mul_comm _ (log (n:ℝ)),←rpow_def_of_pos hn.pos]
  exact (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (10:ℕ) ≠ 0)))
    (rpow_pos_of_pos hn.pos _).le).trans u

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q) {a b : A n}
include h

lemma enough (ht : T.card = t) (hu : (fixed u).card = m) :
    4*(cost n)⁻¹ ≤ μ.prob (fun W => 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card) := by
  have hn := h.trial.room
  have np := hn.pos
  obtain ⟨j,hj,high,cut,pay⟩ := h.trial.upper
  let X := Tilt.count T (fixed u) (fun W => W⁻¹)
  have P (i : ℕ) (hi : i ≤ j+2) : Tilt.precise μ X i ((t:ℝ)*m/n) := by
    have z := h.trial.far ((Nat.cast_le (α:=ℝ) |>.mpr hi).trans high)
    have e : (n:ℝ)⁻¹ ≤ 1/10^12 := by
      rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn.huge])
    rw [←ht,←hu]
    exact Tilt.precise_hits h.spread.inverse (hi.trans hj)
      (by have := h.trial.gap;omega) e np
      (by rw [ht];exact Nat.cast_pos.mpr h.trial.range.pos)
      (by rw [hu];exact h.trial.mp) (by rw [ht];exact z.1) (by rw [hu];exact z.2)
  have b := Tilt.upper_tail h.trial.many (P j (by omega)) (P (j+1) (by omega)) (P (j+2) le_rfl) pay
  refine le_trans ?_ (μ.prob_mono (P:=fun W => (j:ℝ)+999/1000*((t:ℝ)*m/n) ≤ X W) ?_)
  · rw [←div_eq_mul_inv,div_le_iff₀ (cost_pos hn)]
    have a := mul_le_mul_of_nonneg_left (slow_cost hn)
      (μ.prob_nonneg (fun W => (j:ℝ)+999/1000*((t:ℝ)*m/n) ≤ X W))
    linarith only [a,b]
  intro W _ hw
  have c : 605*(q:ℝ) ≤ 100*(X W:ℝ) := by linarith only [cut,hw]
  exact_mod_cast c

lemma left_good (ht : T.card = t) (hu : (fixed u).card = m) (a b W : A n) :
    μ.prob (fun V => ¬ leftTest T 2 a b u a (W,V)) ≤ 1/100 := by
  let D := (fixed u).map (b*W).val.toEmbedding
  have hd : D.card = m := (card_map _).trans hu
  have ma : 10^9 ≤ (T.card:ℝ)*D.card/n := by rw [ht,hd];exact h.trial.many
  refine le_trans (μ.prob_mono ?_) (lower_tail (T:=T) (D:=D) h.spread.inverse
    (by have := h.trial.repeats;omega) (by positivity) le_rfl h.trial.room 1 (by linarith only [ma]))
  intro V _ he
  change ¬ 6*2 ≤ (leftScore T (readLeft (word a b u W V) (V*b)) a).card at he
  have eq : hits T (fixed u) ((V*b)⁻¹).val W⁻¹ = hits T D 1 V⁻¹ := by
    ext x
    simp only [hits,D,mem_filter,mem_map,Function.Embedding.coeFn_mk,
      mul_inv_rev,Subgroup.coe_inv,Subgroup.coe_mul,Perm.mul_apply,Perm.one_apply]
    refine and_congr_right fun _ => ⟨fun hz => ⟨_,hz,?_⟩,?_⟩
    · simp
    rintro ⟨y,hy,e⟩
    rw [←e]
    simpa using hy
  rw [left_true,eq] at he
  have c : ((hits T D 1 V⁻¹).card:ℝ) ≤ 12 := by exact_mod_cast (by omega : (hits T D 1 V⁻¹).card ≤ 12)
  linarith only [ma,c]

lemma right_good (W : A n) (hW : 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (ha : a*w = w*a) (b : A n) :
    μ.prob (fun V => ¬ rightTest T w (lightCap n m t) q a b u b (W,V)) ≤ 1/1000 := by
  have hq := h.trial.repeats
  have ht' : 0 < (hits T (fixed u) 1 W⁻¹).card := by omega
  refine le_trans (μ.prob_mono ?_) (losses h.spread (by omega) h.error_le
    (by have := h.trial.room.size;omega) hh ht' b.val)
  intro V _ he
  have hc := (card_le_card (right_true (T:=T) (V:=V) (W:=W) (m:=lightCap n m t) (b:=b) (u:=u)
    ha)).trans (card_union_le _ _)
  change ¬ 6*q ≤ (rightScore T w (lightCap n m t) (word a b u W V) V b).card at he
  omega

lemma both (ht : T.card = t) (hu : (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (ha : a*w = w*a) (b : A n) :
    2*(cost n)⁻¹ ≤ (μ.independent μ).prob (fun p => leftTest T 2 a b u a p ∧
      rightTest T w (lightCap n m t) q a b u b p) := by
  have e := mul_le_mul_of_nonneg_left (h.enough ht hu) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [←mul_assoc,show (1:ℝ)/2*4 = 2 by norm_num,Babai.Law.prob,←μ.scale] at e
  rw [Babai.Law.independent_prob]
  refine e.trans (μ.mono ?_)
  intro W _
  by_cases hW : 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card
  · rw [bit_yes hW,mul_one]
    have b1 := h.left_good ht hu a b W
    have b2 := h.right_good W hW hh ha b
    have c := (μ.split_le (fun V _ hq => not_and_or.mp hq)).trans (add_le_add b1 b2)
    rw [μ.complement] at c
    linarith only [c]
  rw [bit_no hW,mul_zero]
  exact μ.prob_nonneg _

end Draw
end Diameter250.Code
