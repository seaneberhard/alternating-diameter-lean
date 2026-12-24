import Improved.AllPairs

/-!
# Choosing how many rows to intersect
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {R : ℝ}

lemma short_mask (hn : Tall n) (hp : 0 < p) (p2 : p ≤ 1/2)
    (h : 1 ≤ n*p^m) : (m:ℝ) ≤ 4*log (n:ℝ) := by
  have w := log_le_log zero_lt_one h
  rw [log_one,log_mul hn.pos.ne' (pow_pos hp _).ne',log_pow] at w
  have q := log_le_log hp p2
  rw [log_div one_ne_zero (by norm_num),log_one] at q
  linarith only [w,hn.plus,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

lemma choose_length (hn : Tall n) (hp : 0 < p) (p2 : p ≤ 1/2)
    (hR : 1 ≤ R) (room : R^8 ≤ n) (low : 1 ≤ R*p) :
    ∃ m : ℕ, (m:ℝ) ≤ 4*log (n:ℝ) ∧ R^2 ≤ n*p^m ∧ n*p^m ≤ R^3 := by
  let f := fun m : ℕ => R^2 ≤ n*p^m
  have r2 : f 0 := by
    simpa [f] using (pow_le_pow_right₀ hR (by decide : 2 ≤ 8)).trans room
  let bound := ⌈4*log (n:ℝ)⌉₊
  let m := Nat.findGreatest f bound
  have start : f m := Nat.findGreatest_spec (Nat.zero_le _) r2
  have cap : ∀ i : ℕ, f i → (i:ℝ) ≤ 4*log (n:ℝ) := fun i hi =>
    short_mask hn hp p2 ((one_le_pow₀ hR).trans hi)
  have endo : ¬ f (m+1) := by
    intro hx
    have z : m+1 ≤ bound := Nat.cast_le (α:=ℝ) |>.mp ((cap _ hx).trans (Nat.le_ceil _))
    have : m+1 ≤ m := Nat.le_findGreatest z hx
    omega
  refine ⟨m,cap _ start,start,?_⟩
  have e : n*p^(m+1) < R^2 := not_le.mp endo
  have d := mul_le_mul_of_nonneg_right e.le (zero_le_one.trans hR)
  rw [pow_succ] at d
  linarith only [d,mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ n*p^m)]

lemma ratio_cost (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (hs : 10000 ≤ s) :
    (1+1/(root n:ℝ))^m ≤ s^root n := by
  have k : (1:ℝ) ≤ root n := by exact_mod_cast (show 1 ≤ root n by have := root_big hn;omega)
  have kp := zero_lt_one.trans_le k
  have sp : 0 < s := by linarith only [hs]
  have ls : 4 ≤ log s := by
    have x := log_le_log (by norm_num : (0:ℝ)<2^8) (show 2^8 ≤ s by linarith only [hs])
    rw [log_pow] at x
    push_cast at x
    linarith only [x,log_two_gt_d9]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  have a : log (1+1/(root n:ℝ)) ≤ 1/root n := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+1/(root n:ℝ))]
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg m)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ls kp.le)
  rw [← mul_div_assoc,div_le_iff₀ kp]
  linarith only [hm,root_sq n]

end Diameter250.Initial.Duo
