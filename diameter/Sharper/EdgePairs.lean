import EdgeFirst
import EdgeSecond
import EdgeScales

/-! Concentration of the number of matches on moving letters. The estimate
is centred two units above the nominal mass, so the first moment enters the
deviation bound with a nonpositive coefficient at every mass. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgePairs
open Diameter250.Code EdgeSetup
variable {n m : ℕ} {B : Finset (A n)} {μ : Babai.Law B}

private lemma lowerLoss {N L t d a u : ℝ} (hn : 1 < N) (lp : 0 < L)
    (ls : L ≤ N) (ht : L^2 ≤ t) (tn : t ≤ N)
    (dp : 0 ≤ d) (small : d ≤ 2*L) (split : d+a = t)
    (up : 0 ≤ u) (top : t*u/N^2 ≤ 11/100*L) :
    t*u/N^2 - 3 ≤ (1-N⁻¹)*(a*(u-N)/N^2) := by
  have np : 0 < N := by linarith only [hn]
  have tp : 0 < t := (sq_pos_of_pos lp).trans_le ht
  have cost : d*u ≤ N^2 := by
    have step : d*(t*u/N^2) ≤ t := by
      apply (mul_le_mul small top (by positivity) (by positivity)).trans
      linarith only [ht,sq_nonneg L]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at step
    apply le_of_mul_le_mul_left _ tp
    linarith only [step]
  have charge : a*N ≤ N^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [tn,dp,split]) np.le
  have loss : t*u/N^2-2 ≤ a*(u-N)/N^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,
      div_mul_cancel₀ _ (by positivity)]
    linarith only [cost,charge,congrArg (fun z => z*u) split]
  have inv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn.le
  have err : N⁻¹*(t*u/N^2) ≤ 1 := by
    rw [inv_mul_le_iff₀ np]
    linarith only [top,lp,ls]
  apply le_trans _ (mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr inv))
  linarith only [err,inv_nonneg.mpr np.le]

private lemma fourRatio (hn : Room n) :
    (n:ℝ)^4*((1+(n:ℝ)⁻¹)*(n.descFactorial 4:ℝ)⁻¹) ≤ 1+20*(n:ℝ)⁻¹ := by
  have np := hn.pos
  have size := hn.size
  have big : 10000 ≤ (n:ℝ) := by exact_mod_cast size
  have fact : (n.descFactorial 4:ℝ) = ((n:ℝ)-3)*(n-2)*(n-1)*n := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.cast_mul,
      Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n),Nat.sub_zero,Nat.cast_one,mul_one]
    push_cast
    ring
  have pos : 0 < (n.descFactorial 4:ℝ) := by
    rw [fact]
    exact mul_pos (mul_pos (mul_pos (by linarith only [big])
      (by linarith only [big])) (by linarith only [big])) np
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ pos,fact]
  field_simp
  linarith only [mul_nonneg (show 0 ≤ 13*(n:ℝ)-109 by linarith only [big])
      (sq_nonneg (n:ℝ)),
    show 0 ≤ 214*(n:ℝ)-120 by linarith only [big]]

private lemma upperLoss (hn : Room n) {z : ℝ} (zp : 0 ≤ z)
    (top : z/(n:ℝ)^2 ≤ 11/100*log (n:ℝ)) (large : log (n:ℝ)^2 ≤ (n:ℝ)) :
    z^2*((1+(n:ℝ)⁻¹)*(n.descFactorial 4:ℝ)⁻¹) ≤ (z/(n:ℝ)^2)^2+1 := by
  have np := hn.pos
  have sqbound := pow_le_pow_left₀ (by positivity) top 2
  have err : (n:ℝ)⁻¹*(20*(z/(n:ℝ)^2)^2) ≤ 1 := by
    rw [inv_mul_le_iff₀ np]
    linarith only [sqbound,large,sq_nonneg (log (n:ℝ))]
  calc
    _ = (z/(n:ℝ)^2)^2*((n:ℝ)^4*((1+(n:ℝ)⁻¹)*(n.descFactorial 4:ℝ)⁻¹)) := by
      rw [← mul_assoc ((z/(n:ℝ)^2)^2),show (z/(n:ℝ)^2)^2*(n:ℝ)^4 = z^2 by field_simp]
    _ ≤ (z/(n:ℝ)^2)^2*(1+20*(n:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (fourRatio hn) (sq_nonneg _)
    _ ≤ _ := by linarith only [err]

private lemma lowerTail (hn : Room n) (X : A n → ℝ) {M : ℝ} (mp : 0 ≤ M)
    (top : M ≤ 11/100*log (n:ℝ)) (first : M-3 ≤ μ.mean X)
    (second : μ.mean (fun V => X V ^ 2) ≤ 3*μ.mean X + (M^2+1)) :
    μ.prob (fun V => X V < M - 5/10000*log (n:ℝ)) ≤ 1/100 := by
  have lp := hn.plus
  have bound : (5/10000*log (n:ℝ))^2 *
      μ.prob (fun V => X V < M - 5/10000*log (n:ℝ)) ≤
      μ.mean (fun V => (X V-(M+2))^2) := by
    apply μ.markov (fun _ _ => sq_nonneg _)
    intro V _ hV
    rw [← neg_sq (X V-(M+2))]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hV]) _
  rw [μ.deviation] at bound
  have dev : (5/10000*log (n:ℝ))^2 *
      μ.prob (fun V => X V < M - 5/10000*log (n:ℝ)) ≤ 9*M+8 := by
    linarith only [bound,second,mul_le_mul_of_nonneg_left first
      (by positivity : 0 ≤ 2*M+1)]
  apply le_of_mul_le_mul_left _ (show 0 < (5/10000*log (n:ℝ))^2 by positivity)
  linarith only [dev,top,hn.long,mul_le_mul_of_nonneg_right hn.long lp.le]

theorem concentration {T : Finset (Fin n)} (h : Data n m) (law : Mask μ)
    (ht : T.card = lengthT n m) (w : A n) (f g : Equiv.Perm (Fin n))
    (small : ((T.filter fun z => f z = g z).card:ℝ) ≤ 2*log (n:ℝ)) :
    μ.prob (fun V => ((matchesOn T (light w (width n m)) f g V).card:ℝ) <
      massL w m - 5/10000*log (n:ℝ)) ≤ 1/100 := by
  let R := light w (width n m)
  have top := EdgeScales.top h w
  have range := EdgeScales.length h
  have le : (lengthT n m:ℝ) ≤ n := Nat.cast_le.mpr range.le
  have eq : ((T.filter fun z => f z = g z).card:ℝ) +
      ((T.filter fun z => f z ≠ g z).card:ℝ) = (lengthT n m:ℝ) := by
    rw [← Nat.cast_add,← ht]
    exact congrArg (fun k : ℕ => (k:ℝ)) (card_filter_add_card_filter_not
      (s:=T) (p:=fun z => f z = g z))
  refine lowerTail h.room (fun V => ((matchesOn T R f g V).card:ℝ))
    (M:=massL w m) (by unfold massL; positivity) top ?_ ?_
  · exact (lowerLoss h.room.one h.room.plus
        (by linarith only [Real.log_le_sub_one_of_pos h.room.pos]) range.big le
        (Nat.cast_nonneg _) small eq (Nat.cast_nonneg R.card) top).trans
      (EdgeFirst.lower h.room law T R f g)
  refine (EdgeSecond.upper h.room law T R f g).trans (add_le_add le_rfl ?_)
  rw [ht]
  exact upperLoss h.room (z:=(lengthT n m:ℝ)*R.card) (by positivity) top (range.big.trans le)

end Diameter250.Faster.Independent.EdgePairs
end
