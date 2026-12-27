import TrimRate
import Improved.Choice

/-! Adapt the short-cycle count of Improved.Choice to covers at an
auxiliary degree v. The orbit lengths and the palette still refer to n. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.TrimCount
open Diameter250.Code

variable {n m t q v N : ℕ} {w : A n}
  (sc : Trial n m t q) (hv : Room v) (f : Palette w N m)
  (hc : ∃ U : Finset ℕ, log (v:ℝ)^2*U.card ≤
      956/1000*t*log (v:ℝ) + 359/100*t*(1+log (t:ℝ)) ∧
      (∀ b ∈ U, 0 < b ∧ b ≤ N) ∧ ∀ a, 0 < a → a ≤ t → ∃ b ∈ U, a ∣ b)
  (tl : 1+log (t:ℝ) ≤ 10001/10000*log (n:ℝ) - log (m:ℝ))
include sc hv f hc tl

private lemma count {e : ℝ} (ep : 0 ≤ e) (price : (t:ℝ)*m ≤ e*n)
    (cross : e*(956/1000*log (v:ℝ) +
       359/100*(10001/10000*log (n:ℝ) - log (m:ℝ))) ≤ 995/1000*log (v:ℝ)^2) :
    1000*(shortCycles w t).card ≤ 995*n := by
  obtain ⟨U,hU,hu,cover⟩ := hc
  have hs : shortCycles w t ⊆ U.biUnion fun b => fixed (w^b) := by
    intro x hx
    obtain ⟨a,ha,div⟩ := cover _ (period_pos w x) (le_of_lt (mem_filter.mp hx).2)
    exact mem_biUnion.mpr ⟨a,ha,mem_fixed.mpr (period_dvd.mpr div)⟩
  have hd : (shortCycles w t).card ≤ U.card * m := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using Finset.sum_le_sum (s:=U)
      (fun a ha => f.maximum a (hu a ha).1 (hu a ha).2)
  have hb : ((shortCycles w t).card:ℝ) ≤ (U.card:ℝ)*m := by exact_mod_cast hd
  have lp := hv.plus
  have tp : 0 ≤ log (t:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr sc.range.pos)
  have a := mul_le_mul price (show 956/1000*log (v:ℝ) + 359/100*(1+log (t:ℝ)) ≤
      956/1000*log (v:ℝ) + 359/100*(10001/10000*log (n:ℝ) - log (m:ℝ))
      by linarith only [tl]) (by positivity) (by positivity)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos lp)
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (log (v:ℝ))),
    mul_le_mul_of_nonneg_right hU sc.mp.le,a,mul_le_mul_of_nonneg_right cross sc.room.pos.le]

theorem early (lo : 12/10*log (n:ℝ) ≤ log (v:ℝ))
    (hi : log (v:ℝ) ≤ 120001/100000*log (n:ℝ))
    (price : (t:ℝ)*m ≤ 481/1000*log (n:ℝ)*n) :
    1000*(shortCycles w t).card ≤ 995*n := by
  have np := sc.room.plus
  refine count sc hv f hc tl (e:=481/1000*log (n:ℝ)) (by positivity) price ?_
  have a := pow_le_pow_left₀ (by positivity) lo 2
  linarith only [a,mul_le_mul_of_nonneg_right hi np.le,
    mul_le_mul_of_nonneg_right sc.lower np.le,sq_nonneg (log (n:ℝ))]

theorem middle (eq : v = n) (price : (t:ℝ)*m ≤ 689/1000*log (m:ℝ)*n) :
    1000*(shortCycles w t).card ≤ 995*n := by
  have mp := Real.log_nonneg (Nat.one_le_cast (α:=ℝ) |>.mpr sc.mm)
  refine count sc hv f hc tl (e:=689/1000*log (m:ℝ)) (by positivity) price ?_
  rw [eq]
  linarith only [sq_nonneg (log (m:ℝ)-4546359/7180000*log (n:ℝ)),sq_nonneg (log (n:ℝ))]

theorem late (lo : 975/1000*log (n:ℝ) ≤ log (v:ℝ))
    (hi : log (v:ℝ) ≤ 97501/100000*log (n:ℝ))
    (price : (t:ℝ)*m ≤ 689/1000*log (m:ℝ)*n)
    (past : 775/1000*log (n:ℝ) ≤ log (m:ℝ)) :
    1000*(shortCycles w t).card ≤ 995*n := by
  have np := sc.room.plus
  have mp := Real.log_nonneg (Nat.one_le_cast (α:=ℝ) |>.mpr sc.mm)
  refine count sc hv f hc tl (e:=689/1000*log (m:ℝ)) (by positivity) price ?_
  have a := pow_le_pow_left₀ (by positivity) lo 2
  linarith only [a,mul_le_mul_of_nonneg_right hi mp,
    mul_le_mul_of_nonneg_right past np.le,
    sq_nonneg (log (m:ℝ)-775/1000*log (n:ℝ)),sq_nonneg (log (n:ℝ))]

end Diameter250.Faster.Independent.TrimCount
end
