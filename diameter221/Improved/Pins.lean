import Improved.Family

/-!
# The charge for pinned letters

The number of pinned letters is O(log(n)^(3/2)). Their images cost one
more logarithm in the pigeonhole argument. This is where the exponent
257/100 in the growth input gives room.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

def affordable (T : Finset (Fin n)) := (T.card:ℝ) ≤ 100*log (n:ℝ)*root n

def tested (P : Finset (Fin n)) (f : Fin (draws n) → A n) :=
  univ.biUnion (fun i => P.image (f i).val.symm)

lemma tested_price (hn : Tall n) (f : Fin (draws n) → A n)
    (c : P.card ≤ root n) :
    ((tested P f).card:ℝ) ≤ 4*Q^8*log (n:ℝ)*root n := by
  have e : (tested P f).card ≤ draws n*root n :=
    card_biUnion_le.trans ((sum_le_sum (g:=fun _ => root n) fun _ _ => card_image_le.trans c).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]))
  apply (Nat.cast_le.mpr e).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (draws_price hn) (by positivity)

lemma budget (hn : Tall n) (p : affordable T) (f : Fin (draws n) → A n)
    (c : P.card ≤ root n) :
    ((T ∪ tested P f).card:ℝ) < log (n:ℝ)^(151/100:ℝ) := by
  have l := hn.plus
  have a := Q_pos
  have g : 100 + 4*Q^8 ≤ Q^9 := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left Q_large (pow_nonneg a.le 8),
      one_le_pow₀ Q_one (n:=8)]
  have t : ((T ∪ tested P f).card:ℝ) ≤ Q^9*log (n:ℝ)*root n := by
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    apply (add_le_add p (tested_price hn f c)).trans
    rw [←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g l.le) (by positivity)
  have j := mul_le_mul_of_nonneg_left (root_hi hn) (by positivity : 0 ≤ Q^9*log (n:ℝ))
  apply lt_of_le_of_lt (t.trans j)
  rw [←Real.log_lt_log_iff (by positivity) (by positivity),log_rpow l,
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) l.ne',log_pow,Q,Real.log_exp,log_mul (by norm_num)
    (sqrt_pos_of_pos l).ne',log_sqrt l.le]
  push_cast
  linarith only [hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Diameter250.Initial
