import Improved.Tasks

/-!
# A common set of pins

Sum the weights over all pairs. At every round at least one relabelling
decreases their sum by the predicted factor. When the sum drops below
one every pair must be finished.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

namespace Data
variable {c : Data S} {f : ℕ → Condition n}

def total (k : ℕ) (u : Fin n × Fin n → ℕ) := ∑ p, weight k (u p)

lemma decay : 0 ≤ 1-gain/2 := by linarith only [gain_le]

lemma Tasks.many (q : Tasks c k f) (r : ℕ) :
    ∃ (T : Finset (Fin n)) (u : Fin n × Fin n → ℕ), T.card ≤ 3*r ∧
    (∀ p : Fin n × Fin n, Works k f T p.1 p.2 (u p)) ∧
    total k u ≤ (1-gain/2)^r*((n:ℝ)^2*2^k) := by
  induction r with
  | zero =>
    let u (p : Fin n × Fin n) := if p.1 = p.2 then k else 0
    refine ⟨∅,u,by simp,?_,?_⟩
    · intro p
      by_cases t : p.1 = p.2
      · simp [u,t,Works]
      rw [show u p = 0 by simp [u,t]]
      exact ⟨Nat.zero_le _,fun _ => t,q.begin _ _⟩
    have h (p : Fin n × Fin n) (_ : p ∈ univ) : weight k (u p) ≤ 2^k := by
      unfold weight
      split
      · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      positivity
    apply (sum_le_sum h).trans
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,sq,pow_zero,one_mul]
  | succ r ih =>
    obtain ⟨T,u,cap,ok,e⟩ := ih
    let w (v : A n) (p : Fin n × Fin n) := c.advance k f T p.1 p.2 (u p) v
    obtain ⟨v,_,t⟩ := minimum c.μ (fun v => total k (w v))
    refine ⟨c.add T v,w v,by have := c.price T v;omega,fun p => q.advance (ok p) v,?_⟩
    apply t.trans
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left e decay)
    unfold total
    rw [c.μ.linear_sum univ (fun p v => weight k (w v p)),mul_sum]
    exact sum_le_sum fun p _ => q.mean (ok p)

lemma enough (hn : Tall n) (small : (k:ℝ) ≤ 10*log (n:ℝ)) :
    (1-gain/2)^(20*draws n)*((n:ℝ)^2*2^k) < 1 := by
  have b : 3*log (n:ℝ) ≤ (draws n:ℝ)*gain := (div_le_iff₀ gain_pos).mp (Nat.le_ceil _)
  have h := hn.pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ decay (by linarith only [Real.add_one_le_exp (-(gain/2))] :
      1-gain/2 ≤ exp (-(gain/2))) _) (by positivity))
  rw [←Real.exp_nat_mul,←Real.log_lt_log_iff (by positivity) zero_lt_one,
    log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_one]
  push_cast
  linarith only [small,b,hn.plus,mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_two_lt_d9] : log 2 ≤ 1) (Nat.cast_nonneg (α:=ℝ) k)]

lemma cheap (hn : Tall n) (cap : T.card ≤ 3*(20*draws n)) :
    (T.card:ℝ) < log (n:ℝ)^(151/100:ℝ) := by
  have p := hn.plus
  have u := Q_pos
  have t : (T.card:ℝ) ≤ 240*Q^8*log (n:ℝ) := by
    have c := Nat.cast_le (α:=ℝ) |>.mpr cap
    push_cast at c
    linarith only [c,draws_price hn]
  apply lt_of_le_of_lt t
  rw [←Real.log_lt_log_iff (by positivity) (by positivity),log_rpow p,
      log_mul (by positivity) p.ne',log_mul (by positivity) (by positivity),log_pow,Q,log_exp]
  push_cast
  linarith only [hn.deep,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 240)]

theorem Path.rules_out (q : c.Path k (Done S)) (small : (k:ℝ) ≤ 10*log (n:ℝ))
    (esc : Escape S) : False := by
  obtain ⟨f,a,b⟩ := q
  obtain ⟨T,u,cap,good,m⟩ := a.many (20*draws n)
  obtain ⟨g,hg,pin,far⟩ := esc T (cheap c.tall cap)
  obtain ⟨x,_,_,ne⟩ := outside (W:=∅) far (by simp)
  let p := (x,g.val x)
  have w := good p
  have h : weight k (u p) < 1 :=
    (single_le_sum (f:=fun t => weight k (u t)) (fun _ _ => weight_nn ..)
      (mem_univ p)).trans_lt (m.trans_lt (enough c.tall small))
  have e : u p = k := le_antisymm w.1 (le_of_not_gt fun l => h.not_ge (weight_low l))
  have y := w.2.2 ne
  rw [e,b] at y
  exact y ⟨g,hg,pin,rfl⟩

end Data

end Diameter250.Initial.Tri
