import Improved.Separate

/-!
# One logarithmic family separates every pair
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

def draws (n : ℕ) := ⌈3*log (n:ℝ)/gain⌉₊

lemma draws_price (hn : Tall n) : (draws n:ℝ) ≤ 4*Q^8*log (n:ℝ) := by
  have p := gain_pos
  have l := hn.plus
  apply (Nat.ceil_lt_add_one (show 0 ≤ 3*log (n:ℝ)/gain by positivity)).le.trans
  rw [gain,div_inv_eq_mul]
  linarith only [le_mul_of_one_le_left l.le (one_le_pow₀ Q_one (n:=8)),hn.L]

lemma enough_draws (hn : Tall n) : (n:ℝ)^2*(1-gain)^draws n < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr gain_le) (by linarith only [Real.add_one_le_exp (-gain)] :
    1-gain ≤ exp (-gain)) _) (sq_nonneg _))
  have b : 3 * log (n:ℝ) ≤ (draws n:ℝ)*gain := (div_le_iff₀ gain_pos).mp (Nat.le_ceil _)
  rw [←Real.exp_nat_mul,←Real.log_lt_log_iff
    (mul_pos (sq_pos_of_pos hn.pos) (exp_pos _)) zero_lt_one,
    Real.log_mul (sq_pos_of_pos hn.pos).ne' (exp_pos _).ne',log_pow,
    Real.log_exp,Real.log_one]
  push_cast
  linarith only [b,hn.plus]

lemma Diagram.family (a : Diagram P G H d) (h : Sample μ)
    (b : Balanced W d) :
    ∃ f : Fin (draws n) → A n, (∀ i, f i ∈ B) ∧
      ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ∃ i, separates G H W x y (f i).val := by
  let fail (p : Fin n × Fin n) (f : Fin (draws n) → A n) :=
    p.1 ∉ W ∧ p.2 ∉ W ∧ p.1 ≠ p.2 ∧ ∀ i, ¬ separates G H W p.1 p.2 (f i).val
  let ν := μ.iid (draws n)
  have c (p : Fin n × Fin n) (_ : p ∈ univ) :
      ν.prob (fail p) ≤ (1-gain)^draws n := by
    by_cases z : 0 < ν.prob (fail p)
    · obtain ⟨_,_,s,t,u,_⟩ := ν.occurs z
      let E (w : A n) := separates G H W p.1 p.2 w.val
      apply (ν.prob_mono (Q:=fun f => ∀ i, ¬E (f i)) (fun _ _ l => l.2.2.2)).trans
      unfold ν
      rw [μ.iid_prob (fun _ w => ¬E w),prod_const,card_univ,Fintype.card_fin,μ.complement]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (μ.prob_le_one _))
        (sub_le_sub_left (a.chance h b u s t) _) _
    exact (le_of_not_gt z).trans (pow_nonneg (sub_nonneg.mpr gain_le) _)
  have w := ν.union_bound univ fail (P:=fun f => ∃ p ∈ univ, fail p f) (fun _ _ l => l) c
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,←sq] at w
  obtain ⟨f,o,z⟩ := ν.avoid (w.trans_lt (enough_draws a.tall))
  refine ⟨f,pool_mem.mp o,fun x hx y hy ne => ?_⟩
  by_contra! m
  exact z ⟨(x,y),mem_univ _,hx,hy,ne,m⟩

end Diameter250.Initial
