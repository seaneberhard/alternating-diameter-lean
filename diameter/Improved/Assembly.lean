import Improved.AxisUse

/-!
# Matching the complementary set to the graph
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


structure Auxiliary (S : Finset (A n)) (r s : ℝ) where
  P : Finset (Fin n)
  U : Finset (Fin n)
  V : Finset (Fin n)
  price : (P.card:ℝ) ≤ 50000*log (n:ℝ)
  act : Guard S (18*r) P U V
  lo : s^2 ≤ scaleK*U.card
  hi : (V.card:ℝ) ≤ scaleK*s^2

lemma Base.run (D : Base S r a) (E : Axis S r a s j)
    (big : 1000*(root n:ℝ) ≤ s) (A : Auxiliary S r s) :
    Controls S (8*r) (allowance n) := by
  let C := 100000*log (n:ℝ)
  have p : (E.P.card:ℝ)+A.P.card ≤ C := by
    unfold C
    linarith only [(Nat.cast_le (α:=ℝ)).mpr E.cost,E.w.steps,A.price,E.w.tall.plus]
  let L : Kit S r (a^j) s scaleK C :=
    ⟨D.μ,D.draw,D.pos,pow_pos D.price j,E.w.plus,E.w.factor,scaleK_one,
      E.F,E.J,A.U,A.V,E.P,A.P,E.valid,A.act,E.cap,E.simple,E.enough,A.lo,A.hi,p⟩
  have q : (root n:ℝ) ≤ s := by linarith only [big,root_pos E.w.tall]
  exact L.paid le_rfl q (fun room => ⟨E.cost.trans (E.w.narrow room),E.mask_row big room⟩)

lemma Width.whole (w : Width n a j s) (thin : 2*j*log a ≤ log (n:ℝ)+1000) :
    Nonempty (Auxiliary S r s) := by
  have p := w.tall.plus
  have np := w.tall.pos
  have sp := w.plus
  have cp := zero_lt_one.trans_le scaleK_one
  refine ⟨⟨∅,univ,univ,by simp;positivity,guard_all,?_,?_⟩⟩
  · rw [card_univ,Fintype.card_fin,← log_le_log_iff (by positivity) (by positivity),
      log_pow,log_mul cp.ne' np.ne',scaleK,log_exp]
    push_cast
    linarith only [w.log_scale,w.reach]
  rw [card_univ,Fintype.card_fin,← log_le_log_iff np (by positivity),
    log_mul cp.ne' (by positivity),log_pow,scaleK,log_exp]
  push_cast
  linarith only [w.log_scale,thin]

lemma adjusted {m : ℕ} (hn : Tall n)
    (guard : Guard S (18*r) P U V) (price : P.card ≤ 1+2*m)
    (len : (m:ℝ) ≤ 2*log (n:ℝ)) (sp : 0 < s)
    (pad : |p-2*log s| ≤ 2000)
    (lo : exp p/2 ≤ U.card) (hi : (V.card:ℝ) ≤ 2*exp p) :
    Nonempty (Auxiliary S r s) := by
  have cp := zero_lt_one.trans_le scaleK_one
  have t : (P.card:ℝ) ≤ 50000*log (n:ℝ) := by
    have c := (Nat.cast_le (α:=ℝ)).mpr price
    push_cast at c
    linarith only [c,len,hn.long]
  refine ⟨⟨P,U,V,t,guard,?_,?_⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left lo cp.le)
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul cp.ne' (by positivity),
      log_pow,log_div (by positivity) (by norm_num),log_exp,scaleK,log_exp]
    push_cast
    linarith only [(abs_le.mp pad).1,log_two_lt_d9]
  apply hi.trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul cp.ne' (by positivity),
    log_mul (by norm_num) (by positivity),log_exp,log_pow,scaleK,log_exp]
  push_cast
  linarith only [(abs_le.mp pad).2,log_two_lt_d9]

end Diameter250.Initial.Duo
