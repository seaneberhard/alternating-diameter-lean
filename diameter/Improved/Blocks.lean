import Improved.ProofCost

/-!
# Converting expansion at one radius to transport

We pay a factor of order L times the logarithm of the number of tuples,
where 1/L is the expansion. This payment is made once for the entire
block.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {L j b : ℕ}

def countSteps (n L : ℕ) := ⌈((L:ℝ)+1)*(log (n:ℝ)^2+1)⌉₊

lemma grow_log {a b : ℕ} (u : 0 < (a:ℝ)) (v : 0 < (b:ℝ))
    (ab : a ≤ b) (e : a ≤ L*(b-a)) :
    log (a:ℝ) + 1/((L:ℝ)+1) ≤ log (b:ℝ) := by
  have f := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_mul,Nat.cast_sub ab] at f
  apply Fast.log_step u v
  rw [sub_mul,one_mul,one_div,←div_eq_inv_mul,le_sub_comm,
    div_le_iff₀ (by positivity)]
  linarith only [f]

theorem Grows.transport (a : Grows S r t L) (hn : Tall n) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ log (n:ℝ)) :
    Reaches (ball S (2*(countSteps n L:ℝ)*r)) (Tuples n t) := by
  let q := countSteps n L
  by_contra fail
  rw [show 2*(countSteps n L:ℝ)*r = (q:ℝ)*r+(q:ℝ)*r by ring] at fail
  obtain ⟨x,c⟩ := missing (by positivity) fail
  let B := fun i : ℕ => reachable S x ((i:ℝ)*r)
  have p (i : ℕ) : 0 < ((B i).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,reachable_self _ _ _⟩)
  have many (i : ℕ) (hi : i ≤ q) :
      (i:ℝ) * (1/((L:ℝ)+1)) ≤ log ((B i).card:ℝ) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp (p _)))
    | succ i ih =>
      have push : Push S r (B i) (B (i+1)) :=
        pushes hr (by positivity) (by rw [Nat.cast_add,Nat.cast_one];linarith) _ _
      have e : B (i+1) ⊆ B q := by
        intro y hy
        obtain ⟨g,hg,eq⟩ := mem_reachable.mp hy
        exact mem_reachable.mpr ⟨g,ball_mono
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hr) hg,eq⟩
      have bc : 2*(B q).card ≤ Fintype.card (Tuples n t) := c
      have le := card_le_card push.includes
      have small : (B i).card ≤ (B (i+1))ᶜ.card := by
        have := card_add_card_compl (B (i+1))
        have := card_le_card e
        omega
      have y := grow_log (p i) (p (i+1)) le (a push small)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left (ih (by omega)) _).trans y
  have up : ((B q).card:ℝ) ≤ (n:ℝ)^t := by
    apply (Nat.cast_le.mpr (card_le_univ _)).trans
    rw [tuple_card,← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)
  have m := (many q le_rfl).trans (log_le_log (p q) up)
  rw [log_pow,one_div,←div_eq_mul_inv] at m
  have b : log (n:ℝ)^2+1 ≤ (q:ℝ)/(L+1) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact Nat.le_ceil _
  linarith only [b,m,mul_le_mul_of_nonneg_right top hn.plus.le]

def step (_n : ℕ) := exp 100000

lemma toll_log : log (toll:ℝ) ≤ 30000 := by
  rw [toll,pad,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    log_pow,log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem pay_block_aux {C : ℕ} (price_pos : 0 < C) (price_log : log (C:ℝ) ≤ 30000)
    (hn : Tall n) (small : j ≤ b)
    (big : height n ≤ (b:ℝ)) :
    2*(countSteps n (C^j):ℝ)*(1+6*(j:ℝ)) ≤ step n^b := by
  have l := hn.plus
  have n1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  let u := (C:ℝ)^j
  have pos : 1 ≤ u := one_le_pow₀ (Nat.one_le_cast.mpr price_pos)
  have u0 := zero_lt_one.trans_le pos
  have x : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ n1
  have c : (countSteps n (C^j):ℝ) ≤ 5*u*log (n:ℝ)^2 := by
    rw [countSteps,Nat.cast_pow]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    change (u+1)*(log (n:ℝ)^2+1)+1 ≤ _
    nlinarith only [pos,x,mul_le_mul pos x zero_le_one u0.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ log (n:ℝ)^2) pos,
      le_mul_of_one_le_right u0.le x]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 1+6*(j:ℝ))).trans
  rw [step,←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) u0.ne',
    log_pow,log_pow,log_pow,log_exp,←ht hn]
  push_cast
  have a : (j:ℝ) ≤ b := Nat.cast_le.mpr small
  linarith only [a,big,lowerH hn,log_two_lt_d9,log_five_lt_d9,
    mul_le_mul_of_nonneg_left price_log (Nat.cast_nonneg (α:=ℝ) j),
    Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+6*(j:ℝ))]

lemma step_size (hn : Tall n) :
    1 ≤ step n ∧ log (step n) ≤ 1/10^7*height n := by
  rw [step,Real.log_exp]
  exact ⟨Real.one_le_exp_iff.mpr (by norm_num),by linarith only [lowerH hn]⟩

end Diameter250.Initial
