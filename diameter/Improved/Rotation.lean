import Improved.Fees

/-!
# Correcting the rotation after every step

Use the nominal multiplier 3d/2 in the logarithmic rotation.
When the set is too large use one output. When it is too small use
two. The error remains bounded without summing the individual errors.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

open Build
variable {T W Z U : Finset (Fin n)} {θ z x : ℝ} {i j : ℕ}

def stride (d : ℕ) := log (d:ℝ) + log (3/2:ℝ)

lemma buffer : 0 ≤ log (3/2:ℝ) ∧ log (3/2:ℝ) ≤ 1 :=
  ⟨log_nonneg (by norm_num),(log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)).trans (by norm_num)⟩

lemma wide_log (p : 0 < z) : log (2*z) ≤ log z+1 := by
  rw [log_mul (by norm_num) p.ne']
  linarith only [Real.log_two_lt_d9]

lemma Options.correct (o : Options S T z) (b : Ready S k T W) (p : 0 < z)
    (c : |log (3/2*z)-x| ≤ 1) :
    ∃ Z U, Ready S (k+2) Z U ∧ |log (U.card:ℝ)-x| ≤ 1 := by
  obtain ⟨Y,A,Z,B,a,q,l,u,l',u'⟩ := o
  have t : 0 < 3/2*z := by positivity
  have h := abs_le.mp c
  rcases le_total x (log (3/2*z)) with e|e
  · have f : 0 < (A.card:ℝ) := by linarith only [l,p]
    have v := b.take a f
    refine ⟨Y,A,⟨v.stable,?_,f⟩,?_⟩
    · have := v.paid
      rw [Nat.succ_mul] at this
      rw [Nat.add_mul]
      omega
    have l1 := log_le_log t (show 3/2*z ≤ 2*(A.card:ℝ) by linarith only [l,p])
    have u1 := log_le_log f (show (A.card:ℝ) ≤ 3/2*z by linarith only [u,p])
    apply abs_le.mpr
    constructor <;> linarith only [h.2,e,l1,u1,wide_log f]
  have f : 0 < (#(A ∪ B):ℝ) := by linarith only [l',p]
  have v := b.take a (by linarith only [l,p])
  refine ⟨Z,A ∪ B,v.take (q.more a.stable) f,?_⟩
  have l1 := log_le_log t (show 3/2*z ≤ (#(A ∪ B):ℝ) by linarith only [l',p])
  have u1 := log_le_log f (show (#(A ∪ B):ℝ) ≤ 2*(3/2*z) by linarith only [u',p])
  apply abs_le.mpr
  constructor <;> linarith only [h.1,e,l1,u1,wide_log t]

structure Run (S : Finset (A n)) (θ : ℝ) (i : ℕ) (T W : Finset (Fin n)) : Prop
    extends Ready S (2*i) T W where
  near : |log (W.card:ℝ)-place (log (n:ℝ)) θ i| ≤ 1

lemma wide_exp : 20000 ≤ exp 30 := by
  rw [show (30:ℝ) = ↑(30:ℕ)*1 by norm_num,exp_nat_mul]
  apply le_trans (by norm_num : (20000:ℝ) ≤ 2^30)
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _

namespace Scene
variable (o : Scene S r)
include o

lemma location (a : Run S (stride o.d) i T W) :
    0 < expected W o.d ∧
    |log (expected W o.d) + log (3/2:ℝ) -
      (place (log (n:ℝ)) (stride o.d) i + stride o.d-log (n:ℝ))| ≤ 1 := by
  refine ⟨mul_pos a.positive (div_pos o.dp o.tall.pos),?_⟩
  rw [expected,log_mul a.positive.ne' (div_pos o.dp o.tall.pos).ne',
    log_div o.dp.ne' o.tall.pos.ne']
  have h := abs_le.mp a.near
  unfold stride at h ⊢
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2]

lemma round (s : Spin (log (n:ℝ)) (stride o.d) 40 j) (e : i+1 ≤ j)
    (a : Run S (stride o.d) i T W) :
    ∃ Z U, Run S (stride o.d) (i+1) Z U := by
  obtain ⟨p,c⟩ := o.location a
  obtain ⟨g,h⟩ := s.between (by omega : 0 < i+1) e
  have finish {v : ℝ} (pv : 0 < v) (q : Options S T v)
      (cl : |log (3/2*v)-place (log (n:ℝ)) (stride o.d) (i+1)| ≤ 1) :
      ∃ Z U, Run S (stride o.d) (i+1) Z U := by
    obtain ⟨Z,U,m,b⟩ := q.correct a.toReady pv cl
    exact ⟨Z,U,by rw [show 2*i+2 = 2*(i+1) by omega] at m; exact ⟨m,b⟩⟩
  rcases s.step i with u|u
  · have t : expected W o.d ≤ 1/1000 := by
      have l := exp_le_exp.mpr (show log (expected W o.d) ≤ -30 by
        linarith only [u,h,(abs_le.mp c).2,buffer.1])
      rw [exp_log p,exp_neg] at l
      exact l.trans ((inv_anti₀ (by norm_num) wide_exp).trans (by norm_num))
    apply finish (mul_pos p o.tall.pos) (o.choices_up a.stable t)
    rw [log_mul (by norm_num) (mul_pos p o.tall.pos).ne',
      log_mul p.ne' o.tall.pos.ne',u]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp c).1,(abs_le.mp c).2]
  have t : 20000 ≤ expected W o.d := by
    apply wide_exp.trans
    rw [←Real.le_log_iff_exp_le p]
    linarith only [g,u,(abs_le.mp c).1,buffer.2]
  have slim : (o.d:ℝ)/n ≤ 1/100 := by
    have l : log ((o.d:ℝ)/n) ≤ -30 := by
      have a := s.high
      unfold stride at a
      rw [log_div o.dp.ne' o.tall.pos.ne']
      linarith only [a,buffer.1]
    rw [Real.log_le_iff_le_exp (div_pos o.dp o.tall.pos),exp_neg] at l
    exact l.trans ((inv_anti₀ (by norm_num) wide_exp).trans (by norm_num))
  apply finish p (o.choices_down a.stable t slim)
  rw [log_mul (by norm_num) p.ne',add_comm (log (3/2:ℝ)),u]
  exact c

lemma run (s : Spin (log (n:ℝ)) (stride o.d) 40 j) (e : i ≤ j) :
    ∃ T W, Run S (stride o.d) i T W := by
  induction i with
  | zero =>
    obtain ⟨T,W,a,b⟩ := begin_one o.tall S
    exact ⟨T,W,⟨by simpa using a,by simp [b,place_zero]⟩⟩
  | succ i ih =>
    obtain ⟨T,W,a⟩ := ih (by omega)
    exact o.round s e a

end Scene

end Diameter250.Initial
