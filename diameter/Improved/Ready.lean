import Improved.Intersect

/-!
# Keeping track of the cost of a sequence of operations
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

structure Ready (S : Finset (A n)) (k : ℕ) (T W : Finset (Fin n)) : Prop where
  stable : Preserved S (n:ℝ) T W
  paid : T.card ≤ 1+k*(root n+1)
  positive : 0 < (W.card:ℝ)

def Found (S : Finset (A n)) (d : ℕ) :=
  ∃ T W, Preserved S (n:ℝ) T W ∧ affordable T ∧ Balanced W d

lemma begin_one (hn : Tall n) (S : Finset (A n)) :
    ∃ T W, Ready S 0 T W ∧ W.card = 1 := by
  let x : Fin n := ⟨0,by have := hn.size;omega⟩
  refine ⟨{x},{x},⟨?_,by simp,by simp⟩,by simp⟩
  intro w _ p i hi
  rw [p _ hi]
  exact hi

lemma Ready.take {Z U : Finset (Fin n)} (b : Ready S k T W)
    (a : Advance S T Z U) (u : 0 < (U.card:ℝ)) : Ready S (k+1) Z U := by
  refine ⟨a.stable,?_,u⟩
  rw [Nat.succ_mul]
  have := a.paid
  have := b.paid
  omega

lemma Ready.finish (b : Ready S k T W) (hn : Tall n) (e : (k:ℝ) ≤ 10*log (n:ℝ))
    (c : Balanced W d) : Found S d := by
  refine ⟨T,W,b.stable,?_,c⟩
  unfold affordable
  have p : (T.card:ℝ) ≤ 1+k*((root n:ℝ)+1) := by exact_mod_cast b.paid
  have h : 1 ≤ (root n:ℝ) := Nat.one_le_cast.mpr (by have := root_big hn;omega)
  linarith only [hn.L,p,e,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) (root n)),
    le_mul_of_one_le_right hn.plus.le h]

lemma little : Q⁻¹ ≤ 1/10000 :=
  (inv_anti₀ (by norm_num) Q_large).trans_eq (one_div _).symm

lemma thin (hn : Tall n) (b : (W.card:ℝ) ≤ 2*Q⁻¹*n) : 20*W.card ≤ n := by
  have z := mul_le_mul_of_nonneg_right little hn.pos.le
  exact_mod_cast (show 20*(W.card:ℝ) ≤ n by linarith only [b,z,hn.pos])

lemma expected_le_d (W : Finset (Fin n)) (d : ℕ) (hn : Tall n) :
    expected W d ≤ d := by
  apply le_of_mul_le_mul_right _ hn.pos
  rw [expected_total hn,mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_univ W).trans_eq (Fintype.card_fin n))) (by positivity)

namespace Scene
variable (o : Scene S r)
include o

theorem dense (hi : log (n:ℝ) ≤ log (o.d:ℝ)+81) : Found S o.d := by
  obtain ⟨T,W,s,w⟩ := begin_one o.tall S
  apply s.finish o.tall (by simp; linarith only [o.tall.L])
  refine ⟨by have := o.tall.size;omega,?_,?_⟩
  · rw [expected,w,Nat.cast_one,one_mul,Q,←Real.exp_neg,
      ←Real.le_log_iff_exp_le (div_pos o.dp o.tall.pos),log_div o.dp.ne' o.tall.pos.ne']
    linarith only [hi]
  rw [expected,w,Nat.cast_one,one_mul]
  apply le_trans _ Q_one
  exact (div_le_one o.tall.pos).mpr (Nat.cast_le.mpr (by have := o.diag.half;omega))

end Scene

end Diameter250.Initial
