import Improved.Rows

/-!
# A useful scale and a separating test

Write z = |W|d/n. We only need z to be bounded above and away from zero
by absolute constants. We allow a wide interval to make finding W easier.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}
variable {Y : Sym n → Finset (Fin n)} {U : Finset (Fin n)} {i j l : Fin n}

def Q := exp 100
def gain := (Q^8)⁻¹

lemma Q_large : 10000 ≤ Q := by
  rw [Q,show (100:ℝ) = ↑(4:ℕ)*25 by norm_num,Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (25:ℝ)) 4)
  norm_num

lemma Q_one : 1 ≤ Q := by linarith only [Q_large]
lemma Q_pos : 0 < Q := exp_pos _
lemma gain_pos : 0 < gain := inv_pos.mpr (pow_pos Q_pos _)
lemma gain_le : gain ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ Q_one)

lemma error_Q (_hn : Tall n) {k : ℕ} (u : k ≤ 8) : δ n * Q^k ≤ 1/10000 := by
  rw [δ,←div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have a : Q^9 ≤ 10^600 := by
    rw [←log_le_log_iff (pow_pos Q_pos _) (by positivity),log_pow,Q,Real.log_exp,log_pow]
    push_cast
    rw [show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_gt_d9,Real.log_five_gt_d9]
  apply le_trans _ a
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_right₀ Q_one u) Q_large (by norm_num) (pow_pos Q_pos _).le

lemma error_q (hn : Tall n) : δ n * Q ≤ 1/10000 := by
  simpa only [pow_one] using error_Q hn (by decide : 1 ≤ 8)

structure Balanced (W : Finset (Fin n)) (d : ℕ) : Prop where
  small : 20*W.card ≤ n
  low : Q⁻¹ ≤ expected W d
  high : expected W d ≤ Q

lemma away (hx : x ∉ W) : ∀ i ∈ W, i ∉ ({x} : Finset (Fin n)) := by
  intro i hi e
  rw [mem_singleton.mp e] at hi
  exact hx hi

lemma Target.moment (a : Target μ T Y d) (h : Sample μ (δ n) budget)
    (hw : ∀ i ∈ W, i ∉ T) (b : Balanced W d)
    (slots : T.card + 2 < max 3 (min 4 budget)) :
    μ.mean (fun w => tally Y W w.val^3) ≤ 24*Q^2*expected W d := by
  have z := expected_nn W d
  have e := tiny h.tall
  have l := mul_le_mul_of_nonneg_right
    (by linarith only [e.2] : 1+3*δ n ≤ 2) z
  have u := mul_le_mul_of_nonneg_left b.high (by norm_num : (0:ℝ) ≤ 2)
  have f := Q_one
  have g : 0 ≤ (1+3*δ n)*expected W d :=
    mul_nonneg (by linarith only [e.1]) z
  apply (a.third_hi h hw slots).trans
  apply (mul_le_mul_of_nonneg_left (a.second_hi h hw) (by positivity)).trans
  apply (mul_le_mul (show 2+(1+3*δ n)*expected W d ≤ 4*Q by linarith only [l,u,f])
    (mul_le_mul (show 1+(1+3*δ n)*expected W d ≤ 3*Q by linarith only [l,u,f])
      ((a.mean_hi h hw).trans l) (μ.lower _ _ fun _ _ => tally_nn ..)
      (by linarith only [f])) (mul_nonneg (by positivity)
      (μ.lower _ _ fun _ _ => tally_nn ..)) (by linarith only [f])).trans_eq
  ring

def count (G : Arcs n) (W : Finset (Fin n)) (x : Fin n) := tally (aim G x) W

lemma Diagram.gap (a : Diagram P G H d) (h : Sample μ)
    (b : Balanced W d) (ne : x ≠ y) (hx : x ∉ W) (hy : y ∉ W) :
    1/2*expected W d ≤
      μ.mean (fun w => (count G W x w.val-count G W y w.val)^2) := by
  have c := a.cross h ne hx hy
  have e := tiny a.tall
  have z := expected_nn W d
  have k := (mul_le_mul_of_nonneg_left b.high e.1.le).trans (error_q a.tall)
  have m := mul_le_mul_of_nonneg_right k z
  have t := mul_le_mul_of_nonneg_left m e.1.le
  have l := mul_le_mul_of_nonneg_right e.2 z
  unfold count
  have form (s t : ℝ) : 2*s*t = 2*(s*t) := by ring
  simp only [sub_sq,form,μ.mean_add,μ.mean_sub,μ.scale]
  linarith only [z,m,t,l,c,(a.aimG h x).second_lo h (away hx) a.half b.small,
    (a.aimG h y).second_lo h (away hy) a.half b.small]

end Diameter250.Initial
