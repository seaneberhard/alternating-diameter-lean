import EdgeCover
import EdgeScales
import EdgeSetup

/-!
# Covering the short periods within the smaller power budget

The lower bound on the auxiliary degree v pays for the number of
moduli and the upper bound pays for their sizes.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeCost
open Diameter250.Code EdgeSetup
variable {n m b N t v : ℕ} {u w : A n}

private lemma budget (hn : Room n) (hv : Room v) (bp : 0 < b) (tp : 0 < t)
    (incl : maxPow n / b ≤ N)
    (fee : log (b:ℝ) + log (t:ℝ) ≤ log (m:ℝ) + 1/10000*log (n:ℝ))
    (upper : 1193/1000*log (v:ℝ) + log (m:ℝ) ≤ 16086/10000*log (n:ℝ)) :
    (v:ℝ)^(1193/1000:ℝ)*t ≤ N := by
  have np := hn.pos
  have vp := hv.pos
  have p : 0 < (b:ℝ) := Nat.cast_pos.mpr bp
  have s : 0 < (t:ℝ) := Nat.cast_pos.mpr tp
  let x := (v:ℝ)^(1193/1000:ℝ)*t
  have low : 1 ≤ x := one_le_mul_of_one_le_of_one_le
    (one_le_rpow hv.one.le (by norm_num)) (Nat.one_le_cast.mpr tp)
  have base : x*b ≤ (n:ℝ)^(1609/1000:ℝ) := by
    unfold x
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) p.ne',
      log_mul (by positivity) s.ne',log_rpow vp,log_rpow np]
    linarith only [upper,fee,hn.plus]
  have mult : (2:ℝ) ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have c : ⌈x⌉₊ ≤ N := by
    apply le_trans _ incl
    rw [Nat.le_div_iff_mul_le bp,maxPow,Nat.le_floor_iff (by positivity)]
    push_cast
    apply le_trans _ (hn.power (x:=1609/1000) (by norm_num))
    have r : (⌈x⌉₊:ℝ) ≤ 2*x := by
      linarith only [low,Nat.ceil_lt_add_one (zero_le_one.trans low)]
    apply (mul_le_mul_of_nonneg_right r p.le).trans
    rw [mul_assoc]
    exact mul_le_mul mult base (mul_nonneg (zero_le_one.trans low) p.le) (by positivity)
  exact (Nat.le_ceil x).trans (Nat.cast_le.mpr c)

private lemma cross_price {L M V : ℝ} (lp : 0 < L)
    (lo : 16085/10000*L ≤ 1193/1000*V + M) :
    3156/10000*L * (956/1000*V + 359/100*(10001/10000*L - M)) ≤
      995/1000*V^2 := by
  linarith only [mul_le_mul_of_nonneg_right lo lp.le, sq_nonneg L,
    sq_nonneg (V-413346843/497500000*L)]

private lemma count (h : Data n m) (ht : Cover.Range n t)
    (hv : Room v) (f : Palette w N m)
    (hc : ∃ U : Finset ℕ, log (v:ℝ)^2*U.card ≤
      956/1000*t*log (v:ℝ) + 359/100*t*(1+log (t:ℝ)) ∧
      (∀ b ∈ U, 0 < b ∧ b ≤ N) ∧ ∀ a, 0 < a → a ≤ t → ∃ b ∈ U, a ∣ b)
    (tl : 1+log (t:ℝ) ≤ 10001/10000*log (n:ℝ) - log (m:ℝ))
    (price : (t:ℝ)*m ≤ 3156/10000*log (n:ℝ)*n)
    (lo : 16085/10000*log (n:ℝ) ≤ 1193/1000*log (v:ℝ) + log (m:ℝ)) :
    1000*(shortCycles w t).card ≤ 995*n := by
  have cross := cross_price h.room.plus lo
  have np := h.room.plus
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
  have tp : 0 ≤ log (t:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr ht.pos)
  have a := mul_le_mul price (show 956/1000*log (v:ℝ) + 359/100*(1+log (t:ℝ)) ≤
      956/1000*log (v:ℝ) + 359/100*(10001/10000*log (n:ℝ) - log (m:ℝ))
      by linarith only [tl]) (by positivity) (by positivity)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos lp)
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (log (v:ℝ))),
    mul_le_mul_of_nonneg_right hU h.mp.le,a,mul_le_mul_of_nonneg_right cross h.room.pos.le]

private lemma estimates (h : Data n m) (g : Reduced u b) (f : Palette (u^b) N m)
    (ht : Cover.Range n t) (price : (t:ℝ)*m ≤ 3156/10000*log (n:ℝ)*n) :
    log (b:ℝ) + log (t:ℝ) ≤ log (m:ℝ) + 1/10000*log (n:ℝ) ∧
    1+log (t:ℝ) ≤ 10001/10000*log (n:ℝ) - log (m:ℝ) := by
  have hn := h.room
  have np := hn.pos
  have lp := hn.plus
  have mp := h.mp
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr g.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht.pos
  have above : (t:ℝ)*m ≤ 9*log (n:ℝ)*n :=
    price.trans (mul_le_mul_of_nonneg_right (by linarith only [lp]) np.le)
  have near : (b:ℝ)*t ≤ 18*log (n:ℝ)*m := by
    apply le_of_mul_le_mul_right _ mp
    apply le_trans (b:=(b:ℝ)*(9*log n*n)) (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left above (by positivity))
    have a : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast TrimPalette.joint g f
    linarith only [mul_le_mul_of_nonneg_left a lp.le]
  have z := log_le_log (mul_pos bp tp) near
  have y := log_le_log (mul_pos tp mp) above
  rw [log_mul bp.ne' tp.ne',log_mul (by positivity) mp.ne',
    log_mul (by norm_num) lp.ne'] at z
  rw [log_mul tp.ne' mp.ne',log_mul (by positivity) np.ne',
    log_mul (by norm_num) lp.ne'] at y
  exact ⟨by linarith only [z,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)],
    by linarith only [y,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]⟩

theorem enough : ∀ᶠ n : ℕ in atTop, ∀ {m b N : ℕ} {u : A n},
    Data n m → Reduced u b → Palette (u^b) N m → maxPow n/b ≤ N →
    1000*(shortCycles (u^b) (lengthT n m)).card ≤ 995*n := by
  filter_upwards [EdgeCover.aux] with n aux
  intro m b N u h g f incl
  have hn := h.room
  have np := hn.pos
  have lp := hn.plus
  let a := (16085/10000*log (n:ℝ) - log (m:ℝ))/(1193/1000*log (n:ℝ))
  have den : 0 < 1193/1000*log (n:ℝ) := by positivity
  have mp := h.long.lower
  have mh := log_le_log h.mp h.high
  rw [log_rpow np] at mh
  have low : 67/100 ≤ a := (le_div_iff₀ den).mpr (by linarith only [mh,lp])
  have high : a ≤ 1 := (div_le_iff₀ den).mpr (by linarith only [mp,lp])
  have tie : a * (1193/1000*log (n:ℝ)) = 16085/10000*log (n:ℝ) - log (m:ℝ) :=
    div_mul_cancel₀ _ den.ne'
  obtain ⟨v,hv,en,lower,upper⟩ := aux a low high
  have lo : 16085/10000*log (n:ℝ) ≤ 1193/1000*log (v:ℝ)+log (m:ℝ) := by
    linarith only [lower,tie]
  have hi : 1193/1000*log (v:ℝ)+log (m:ℝ) ≤ 16086/10000*log (n:ℝ) := by
    linarith only [upper,tie,lp]
  have vn : log (v:ℝ) ≤ log (n:ℝ) := by linarith only [hi,mp,lp]
  have ht := EdgeScales.length h
  have price := (div_le_iff₀ np).mp (EdgeScales.avg h).2
  obtain ⟨fee,tl⟩ := estimates h g f ht price
  have fit := budget hn hv g.pos ht.pos incl fee hi
  have small : log (lengthT n m:ℝ) ≤ 60/100*log (v:ℝ) := by
    linarith only [tl,lo,vn,lp]
  have win : EdgeCover.Range v (lengthT n m) := by
    refine ⟨(pow_le_pow_left₀ hv.plus.le vn 2).trans ht.big,small,?_,ht.pos⟩
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [←log_le_log_iff (Nat.cast_pos.mpr ht.pos) hv.pos]
    linarith only [small,hv.plus]
  have hc := EdgeCover.cover hv en win fit (ht.le.trans f.enough)
  exact count h ht hv f hc tl price lo

end Diameter250.Faster.Independent.EdgeCost
end
