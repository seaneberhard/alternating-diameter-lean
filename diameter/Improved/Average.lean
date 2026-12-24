import Improved.Rolls

/-!
# Mean cost of the block construction

The weight 2^(s-a), where a counts rotations by one, dominates the
indicator of a shortage. In the shortage case the unused coordinates
provide as many cycles of length one as we need.
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset
open Real (rpow_le_rpow_of_exponent_le rpow_pos_of_pos log exp)
namespace Diameter250.Shuffle
variable {α β γ ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
variable {n t j h s m b ℓ : ℕ} {ν : Law (Perm (Fin n))}
variable [NeZero m] {k : ℕ}

def discount (τ : Turns b m) : ℝ := (1/2:ℝ)^#(active τ)

lemma mean_discount (b m : ℕ) [NeZero m] :
    (unif (Turns b m)).ex discount ≤ exp (- (b:ℝ)/(2*m)) := by
  let f (x : Dial m) : ℝ := if x = tick m then 1/2 else 1
  have one : (unif (Dial m)).ex f = 1 - 1/(2*(m:ℝ)) := by
    have h : Fintype.card (Dial m) = m := by rw [Fintype.card_multiplicative, ZMod.card]
    rw [ex_unif,h]
    have eq (x : Dial m) : f x = 1 - (if x = tick m then 1/2 else 0) := by
      unfold f; split <;> norm_num
    simp only [eq, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq',
      mem_univ, ite_true, card_univ, h]
    have hm : m ≠ 0 := NeZero.ne _
    field_simp
  have prod : discount (b:=b) (m:=m) = fun τ => ∏ i, f (τ i) := by
    funext τ
    unfold discount active f
    rw [← prod_filter,prod_const]
  have mean : (unif (Turns b m)).ex discount = (1 - 1/(2*(m:ℝ)))^b := by
    rw [prod,ex_unif_prod (Ω:=fun _ : Fin b => Dial m) (fun _ => f)]
    simp [one]
  have hm : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have a : 1/(2*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have d : 1-1/(2*(m:ℝ)) ≤ exp (-(1/(2*(m:ℝ)))) := by
    linarith only [Real.add_one_le_exp (-(1/(2*(m:ℝ))))]
  rw [mean]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr a) d b).trans
  rw [← Real.exp_nat_mul,show (b:ℝ)* -(1/(2*m)) = - (b:ℝ)/(2*m) by ring]

def fee (t m s : ℕ) : ℝ := 16 * (m*(t:ℝ)+1)^(2*s)

def debit (t j m s : ℕ) [NeZero m] (τ : Turns b m) : ℝ :=
  fee t m s + fee t 1 j * 2^s * discount τ

lemma shuffle_price (pd : PositiveDefinite ν) (mix : fixedTuples t ν ≤ 2)
    (np : 1 ≤ (n:ℝ)) (tn : t ≤ n) (size : s*m = j) (width : k*m = h)
    (hp : 0 < h) (sk : s ≤ k) (room : h+b*m ≤ t)
    (e : Fin (h+b*m) ↪ Fin (t+j)) (π : Perm (Fin h)) (τ : Turns b m) :
    twistedTrace ν (viaEmbeddingHom e (shuffle h b m (π,τ))) ^ 2 ≤
      debit t j m s τ * ((n:ℝ)^(2*j/(h:ℝ)))^π.numCycles := by
  have p := placed e (π,τ)
  have free := p.trans (has_free π τ)
  by_cases ok : s ≤ #(active τ)
  · apply (swap_trace pd mix np tn (full m) (ZMod.card _) (p.trans (has_copies π τ ok))
      free (Fintype.card_fin _) size width hp sk).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right (by unfold discount fee; positivity)
  have low := has_fixed (j:=j) e (shuffle h b m (π,τ)) (by omega)
  have jh : j ≤ h := size ▸ width ▸ Nat.mul_le_mul_right m sk
  apply (swap_trace pd mix np tn (full 1) (ZMod.card _) low free (Fintype.card_fin _)
    (Nat.mul_one j) (Nat.mul_one h) hp jh).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have u : 1 ≤ (2:ℝ)^s * discount τ := by
    rw [discount,one_div,inv_pow,←div_eq_mul_inv,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold debit
  apply le_add_of_nonneg_of_le (by unfold fee;positivity)
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) u

lemma average_price (pd : PositiveDefinite ν) (mix : fixedTuples t ν ≤ 2)
    (np : 1 ≤ (n:ℝ)) (tn : t ≤ n) (size : s*m = j) (width : k*m = h)
    (hp : 0 < h) (sk : s ≤ k) (room : 2*(h+b*m) ≤ t) :
    fixedTuples (t+j) (ν^2) ≤
      (fee t m s + fee t 1 j * 2^s * exp (-(b:ℝ)/(2*m))) *
        ((h+1:ℝ)^((n:ℝ)^(2*j/(h:ℝ)))) := by
  let e : Fin (h+b*m) ↪ Fin (t+j) := Fin.castLEEmb (by omega)
  let θ := (n:ℝ)^(2*j/(h:ℝ))
  let P := unif (Perm (Fin h))
  let Q := unif (Turns b m)
  have hp' : 0 < (n:ℝ) := by linarith
  have tpos : 0 < θ := Real.rpow_pos_of_pos hp' _
  have moment : P.ex (fun π => θ^π.numCycles) ≤ (h+1:ℝ)^θ := by
    simpa only [Fintype.card_fin] using ex_pow_numCycles_le (α:=Fin h) tpos.le
  have prim : Q.ex (debit t j m s) ≤ fee t m s + fee t 1 j * 2^s * exp (-(b:ℝ)/(2*m)) := by
    unfold debit
    rw [Law.ex_add,Law.ex_const,Law.ex_const_mul]
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (mean_discount b m) (by unfold fee; positivity)
  apply (half pd e (by omega) (shuffle h b m)).trans
  apply le_trans (b := (unif (Team h b m)).ex
    (fun g => debit t j m s g.2 * θ^g.1.numCycles))
  · exact Law.ex_mono _ (fun g => shuffle_price pd mix np tn size width hp sk (by omega) e g.1 g.2)
  rw [ex_unif_pair]
  simp only [Law.ex_mul_const,Law.ex_const_mul]
  exact mul_le_mul prim moment (P.ex_nonneg _ (fun _ => by positivity)) (by unfold fee;positivity)

end Diameter250.Shuffle
