import Improved.DuoSize

/-!
# Choosing the first power close to the square root of the degree
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- The first j for which 2j log a ≥ log n − 1000. -/
structure Width (n : ℕ) (a : ℝ) (j : ℕ) (s : ℝ) : Prop where
  tall : Tall n
  two : 2 ≤ a
  cap : 2*a ≤ n
  pos : 1 ≤ j
  reach : log (n:ℝ)-1000 ≤ 2*j*log a
  before : 2*((j:ℝ)-1)*log a < log (n:ℝ)-1000
  factor : a^j*s = n

lemma find_width (hn : Tall n) (ha : 2 ≤ a) (cap : 2*a ≤ n) :
    ∃ j s, Width n a j s := by
  have ap : 0 < a := by linarith only [ha]
  have u := log_le_log (by norm_num) ha
  have lp : 0 < 2*log a := by linarith only [u,log_two_gt_d9]
  let j := ⌈(log (n:ℝ)-1000)/(2*log a)⌉₊
  have hi : (log (n:ℝ)-1000)/(2*log a) ≤ j := Nat.le_ceil _
  have lo : (j:ℝ) < (log (n:ℝ)-1000)/(2*log a)+1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hn.long]) lp.le)
  have jp : 0 < (j:ℝ) :=
    lt_of_lt_of_le (div_pos (by linarith only [hn.long]) lp) hi
  refine ⟨j,n/a^j,hn,ha,cap,?_,?_,?_,?_⟩
  · exact_mod_cast jp
  · linarith only [(div_le_iff₀ lp).mp hi]
  · have z : (j:ℝ)-1 < (log (n:ℝ)-1000)/(2*log a) := by linarith only [lo]
    linarith only [(lt_div_iff₀ lp).mp z]
  field_simp

namespace Width
variable (w : Width n a j s)
include w

lemma base : 0 < a := lt_of_lt_of_le (by norm_num) w.two
lemma plus : 0 < s :=
  pos_of_mul_pos_right (w.tall.pos.trans_eq w.factor.symm) (pow_nonneg w.base.le j)
lemma log_scale : (j:ℝ)*log a + log s = log (n:ℝ) := by
  rw [← log_pow,← log_mul (pow_pos w.base _).ne' w.plus.ne',w.factor]

lemma lower_log : 1/2 ≤ log a := by
  linarith only [log_two_gt_d9,log_le_log (by norm_num) w.two]

lemma steps : (j:ℝ) ≤ 4*log (n:ℝ) := by
  have c : (1:ℝ) ≤ j := by exact_mod_cast w.pos
  linarith only [w.before,w.tall.long,
    mul_le_mul_of_nonneg_left w.lower_log (sub_nonneg.mpr c)]

lemma far (hj : 2 ≤ j) : 1000 ≤ log s := by
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have u : 0 ≤ log a := by linarith only [w.lower_log]
  linarith only [w.before,w.log_scale,mul_le_mul_of_nonneg_right j2 u]

lemma near (hj : 3 ≤ j) : log (n:ℝ) ≤ 4*log s := by
  have j3 : (3:ℝ) ≤ j := by exact_mod_cast hj
  have u : 0 ≤ log a := by linarith only [w.lower_log]
  linarith only [w.before,w.log_scale,mul_le_mul_of_nonneg_right j3 u]

lemma size : 2 ≤ s := by
  by_cases e : j = 1
  · have f := w.factor
    rw [e,pow_one] at f
    apply le_of_mul_le_mul_left _ w.base
    linarith only [f,w.cap]
  have z := w.far (by have := w.pos;omega)
  linarith only [z,log_le_sub_one_of_pos w.plus]

lemma narrow (room : (s^root n)^8 ≤ n) : j ≤ 2 := by
  have p := w.plus
  have c := log_le_log (by positivity) room
  rw [log_pow,log_pow] at c
  push_cast at c
  have z := log_pos (by linarith only [w.size] : 1 < s)
  have k : (1:ℝ) ≤ root n := by
    exact_mod_cast (show 1 ≤ root n by have := root_big w.tall;omega)
  by_contra! h
  linarith only [c,z,w.near (by omega),mul_le_mul_of_nonneg_right k z.le]

lemma cheap (small : s ≤ 1000*root n) : j ≤ 2 := by
  have t := w.tall.plus
  have l := log_le_log w.plus (small.trans
    (mul_le_mul_of_nonneg_left (root_hi w.tall) (by norm_num)))
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num)
    (sqrt_pos_of_pos t).ne',log_sqrt t.le] at l
  by_contra! h
  linarith only [l,w.near (by omega),w.tall.logs,w.tall.long,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000),log_two_lt_d9]

end Width

end Diameter250.Initial.Duo
