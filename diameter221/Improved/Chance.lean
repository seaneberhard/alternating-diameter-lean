import Improved.Trial

/-!
# False positives in a segment

For the sparse graph use four disjoint pairs. For the period relation use
2q-4 pairs. This avoids needlessly dividing the available threshold in half.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
  {ε a : ℝ} {T : Finset (Fin n)}

lemma falling (h : 200*q ≤ n) :
    ((99/100*(n:ℝ))^2)^q ≤ (n.descFactorial (2*q):ℝ) := by
  rw [← pow_mul]
  have ht : 99*(n:ℝ) ≤ 100*((n+1-2*q:ℕ):ℝ) := by
    exact_mod_cast (by omega : 99*n ≤ 100*(n+1-2*q))
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (by linarith : 99/100*(n:ℝ) ≤ ((n+1-2*q:ℕ):ℝ)) _)
  exact_mod_cast Nat.pow_sub_le_descFactorial n (2*q)

lemma chance (hn : Room n) (he : ε ≤ 1) (hq : 0 < q) (hg : 200*q ≤ n)
    (ha : 0 < a) (hb : a*(3*(t:ℝ)*j) ≤ (q:ℝ)*(99/100*(n:ℝ))^2)
    (hl : 105/100*log (n:ℝ) ≤ q*log a) :
    (t.choose q:ℝ) * ((j:ℝ)^q*((1+ε)*(n.descFactorial (2*q):ℝ)⁻¹)) ≤
      1/(10000*(n:ℝ)) := by
  have np := hn.pos
  have hd : 0 < (n.descFactorial (2*q):ℝ) :=
    lt_of_lt_of_le (by positivity) (falling hg)
  have hp : (1+ε)*(10000*(n:ℝ)) ≤ a^q := by
    apply le_trans (b := 20000*(n:ℝ))
    · linarith only [mul_le_mul_of_nonneg_right he np.le]
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) np.ne',log_pow]
    linarith only [hl,hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20000)]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 10000*(n:ℝ)),
    ← mul_assoc _ (1+ε) ((n.descFactorial (2*q):ℝ)⁻¹),
    ← mul_assoc _ _ ((n.descFactorial (2*q):ℝ)⁻¹),
    mul_right_comm _ ((n.descFactorial (2*q):ℝ)⁻¹),← div_eq_mul_inv,div_le_iff₀ hd,one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^q by positivity)
  calc
    _ = ((1+ε)*(10000*(n:ℝ)))*(((q:ℝ)^q * t.choose q) * (j:ℝ)^q) := by ring
    _ ≤ a^q*((3*(t:ℝ))^q * (j:ℝ)^q) :=
      mul_le_mul hp (mul_le_mul_of_nonneg_right (q_choose q t) (by positivity))
        (by positivity) (by positivity)
    _ = (a*(3*(t:ℝ)*j))^q := by simp only [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb q
    _ ≤ (q:ℝ)^q * (n.descFactorial (2*q):ℝ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (falling hg) (by positivity)

lemma rare_match (h : Spread μ σ k ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hk : 2*q ≤ k) (hn : Room n) (ht : T.card = t)
    (f g : Perm (Fin n)) {R : Finset (Fin n × Fin n)}
    (hq : 0 < q) (hgap : 200*q ≤ n) (ha : 0 < a)
    (hcst : a*(3*(t:ℝ)*R.card) ≤ (q:ℝ)*(99/100*(n:ℝ))^2)
    (hlo : 105/100*log (n:ℝ) ≤ q*log a) :
    μ.prob (fun b => 3*q ≤ (matchesOn T R f g (σ b)).card) ≤ 1/(10000*(n:ℝ)) := by
  classical
  let D := (T.powersetCard q).filter (Uncrossed f g)
  have hc : (D.card:ℝ) ≤ (t.choose q:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard,ht])
  apply le_trans _ (chance hn he' hq hgap ha hcst hlo)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine μ.union_bound D (matched σ f g R) ?_ ?_
  · intro a _ ha
    obtain ⟨U,hU,hg,hm⟩ := matches_subset ha
    exact ⟨U,mem_filter.mpr ⟨hU,hg⟩,hm⟩
  intro U hU
  obtain ⟨hu,hg⟩ := mem_filter.mp hU
  exact h.matches he hk (mem_powersetCard.mp hu).2 hg R

structure Draw {B : Finset (A n)} (μ : Babai.Law B) (m t q : ℕ) : Prop where
  trial : Trial n m t q
  spread : Spread μ (fun g => g) (4*q) (n:ℝ)⁻¹

theorem draw {S : Finset (A n)} {r : ℝ} (h : Level S r (start n)) (sc : Trial n m t q) :
    ∃ μ : Babai.Law (ball S r), Draw μ m t q := by
  obtain ⟨hkn,μ,hμ⟩ := h
  have hn := sc.room.pos
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by positivity)
      (le_self_pow₀ sc.room.one.le (by have := sc.depth;have := sc.repeats;omega : 10*start n ≠ 0))
  exact ⟨μ,sc,(spread_of_mix (hμ.weaken he) hkn).mono sc.depth⟩

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q)
include h

lemma error_le : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.trial.room.one.le

lemma graph_bound (ht : T.card = t) (u : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => 3*4 ≤ (matchesOn T (graph u) f g W⁻¹).card) ≤ 1/(10000*(n:ℝ)) := by
  have ql := h.trial.repeats
  have np := h.trial.room.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr h.trial.range.pos
  refine rare_match h.spread.inverse (by positivity) h.error_le (by omega) h.trial.room ht f g
    (by decide) (by have := h.trial.gap;omega) (by positivity : 0 < (n:ℝ)/t) ?_ ?_
  · rw [show (n:ℝ)/t*(3*t*(graph u).card) = 3*n*(graph u).card by field_simp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (graph_le u)) np.le,
      sq_nonneg (n:ℝ)]
  · rw [log_div np.ne' tp.ne']
    push_cast
    linarith only [h.trial.range.small,h.trial.room.plus]

lemma light_bound (ht : T.card = t) (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 3*(2*q-4) ≤ (matchesOn T (light w (20000*m)) f g V).card) ≤
      1/(10000*(n:ℝ)) := by
  have ql := h.trial.repeats
  have np := h.trial.room.pos
  refine rare_match h.spread (by positivity) h.error_le (by omega) h.trial.room ht f g
    (by omega) (by have := h.trial.gap;omega) (by norm_num : (0:ℝ)<9/2) ?_ ?_
  · have v : 50*((light w (20000*m)).card:ℝ) ≤ (n:ℝ)*m := by
      exact_mod_cast (show 50*(light w (20000*m)).card ≤ n*m by
        nlinarith only [light_le w (20000*m)])
    linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_right h.trial.above np.le,
      mul_le_mul_of_nonneg_right h.trial.lower (sq_nonneg (n:ℝ)),
      mul_nonneg h.trial.room.plus.le (sq_nonneg (n:ℝ))]
  · have hlog : (3:ℝ)/2 ≤ log (9/2) := by
      rw [log_div (by norm_num) (by norm_num),show (9:ℝ)=3^2 by norm_num,log_pow]
      push_cast
      linarith only [log_three_gt_d9,log_two_lt_d9]
    linarith only [h.trial.lower,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (2*q-4))]

end Draw
end Diameter250.Code
