import TrimBudget
import TrimCover
import TrimCount
import TrimTrial
import TrimFee

/-! Select the observation interval independently of the size of the
batches of primes. All powers include the preliminary exponent b. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.TrimChoice
open Diameter250.Code
variable {n m b N t q H : ℕ} {u : A n}

def Auxiliary (n : ℕ) (a : ℝ) :=
    ∃ v : ℕ, Room v ∧ Cover.Enough v ∧
      a*log (n:ℝ) ≤ log (v:ℝ) ∧ log (v:ℝ) ≤ (a+1/100000)*log (n:ℝ)

structure Supply (n : ℕ) : Prop where
  room : Room n
  enough : Cover.Enough n
  early : Auxiliary n (12/10)
  late : Auxiliary n (975/1000)

theorem supply : ∀ᶠ n : ℕ in atTop, Supply n := by
  filter_upwards [eventually_room,eventually_log (exp (10^8)),
    TrimCover.aux (a:=12/10) (by norm_num) le_rfl,
    TrimCover.aux (a:=975/1000) le_rfl (by norm_num)] with n hn e a b
  exact ⟨hn,e,a,b⟩

lemma middle_rate (hn : Room n)
    (bound : log (m:ℝ) ≤ 677/1000*log (n:ℝ))
    (sc : Trial n m (span n m false) (thresholdCount n m false)) :
    TrimRate.RateAt n m (span n m false) (thresholdCount n m false) 4 := by
  have hm : √(n:ℝ) ≤ m := by
    rw [← log_le_log_iff (sqrt_pos_of_pos hn.pos) sc.mp,log_sqrt hn.pos.le]
    linarith only [sc.lower]
  have avg := (div_le_iff₀ hn.pos).mpr (time hn hm sc.upperM false).2.2
  have ql : meanCut n m false ≤ (thresholdCount n m false:ℝ) := Nat.le_ceil _
  have qp := sc.repeats
  refine ⟨5,by norm_num,?_⟩
  rw [Nat.cast_sub (by omega)]
  norm_num [signalSize,meanCut] at avg ql ⊢
  have b := mul_le_mul_of_nonneg_right log_six
    (show 0 ≤ 6*(thresholdCount n m false:ℝ)-108 by
      exact sub_nonneg.mpr (by exact_mod_cast (show 108 ≤ 6*thresholdCount n m false by omega)))
  linarith only [b,avg,ql,bound,hn.long]

variable (g : Reduced u b) (f : Palette (u^b) N m)
    (sup : Supply n) (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ))
    (incl : TrimRate.power n/b ≤ N)

include g f sup tight incl in
theorem enough_early (small : log (m:ℝ) ≤ 516/1000*log (n:ℝ))
    (sc : Trial n m t q) (pay : (t:ℝ)*m ≤ 481/1000*log (n:ℝ)*n) :
    1000*(shortCycles (u^b) t).card ≤ 995*n := by
  obtain ⟨v,hv,en,lo,hi⟩ := sup.early
  have hn := sup.room
  have fee := TrimFee.early g f hn tight sc small
  have budget := TrimBudget.fits hn hv g.pos sc.range.pos incl fee hi (by norm_num)
  have tl := TrimBudget.time_log sc
  have ht := TrimBudget.window sc hv (by linarith only [hi,hn.plus])
    (by linarith only [tl,lo,sc.lower,hn.plus])
  have hc := TrimCover.cover hv en ht budget (sc.range.le.trans f.enough)
  exact TrimCount.early sc hv f hc tl lo (by linarith only [hi]) pay

include g f sup tight incl in
theorem enough_rest (sc : Trial n m t q)
    (pay : (t:ℝ)*m ≤ 689/1000*log (m:ℝ)*n) :
    1000*(shortCycles (u^b) t).card ≤ 995*n := by
  have hn := sup.room
  have tl := TrimBudget.time_log sc
  by_cases e : log (m:ℝ) ≤ 775/1000*log (n:ℝ)
  · have fee := TrimFee.middle g f hn tight sc e
    have budget := TrimBudget.fits hn hn g.pos sc.range.pos incl fee
      (show log (n:ℝ) ≤ 1*log (n:ℝ) by simp) (by norm_num)
    have hc := TrimCover.cover hn sup.enough sc.range budget (sc.range.le.trans f.enough)
    exact TrimCount.middle sc hn f hc tl rfl pay
  obtain ⟨v,hv,en,lo,hi⟩ := sup.late
  have fee := (TrimFee.fee g f hn tight incl sc).1
  have budget := TrimBudget.fits hn hv g.pos sc.range.pos incl fee hi (by norm_num)
  have ht := TrimBudget.window sc hv (by linarith only [hi,hn.plus])
    (by linarith only [tl,lo,e,hn.plus])
  have hc := TrimCover.cover hv en ht budget (sc.range.le.trans f.enough)
  exact TrimCount.late sc hv f hc tl lo (by linarith only [hi]) pay (le_of_not_ge e)

lemma cap_eq (w : A n) (m : ℕ) (a : ℕ) (pos : 0 < a) :
    heavy w 1000000 (TrimRate.cap m a) = heavy w a m := by
  unfold heavy
  apply filter_congr
  intro x _
  change 1000000*m/a < 1000000*(colour w (period w x)).card ↔
    m < a*(colour w (period w x)).card
  rw [Nat.div_lt_iff_lt_mul pos]
  rw [mul_assoc,mul_comm _ a]
  exact Nat.mul_lt_mul_left (by decide : 0 < 1000000)

include f in
lemma short_heavy (long : Trial n m t q) (pos : 0 < H)
    (few : ¬ n ≤ 100000000*(goodLetters (u^b) t).card) (fee : t^H ≤ N) :
    1000000*(heavy (u^b) 1000000 (TrimRate.cap m H)).card ≤ n := by
  rw [cap_eq _ _ _ pos]
  have a := near_heavy f long.range.pos pos fee
  let w := u^b
  have sub : heavy w H m ⊆ (heavy w H m ∩ shortCycles w t) ∪ goodLetters w t := by
    intro x hx
    by_cases hx' : x ∈ shortCycles w t
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hx'⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hx'⟩)
  have d := (card_le_card sub).trans (card_union_le _ _)
  change 1000000*(heavy w H m).card ≤ n
  change (heavy w H m ∩ shortCycles w t).card ≤ m at a
  change ¬ n ≤ 100000000*(goodLetters w t).card at few
  have mp := long.rare
  omega

include g f sup tight incl in
theorem choices :
    ∃ t q H, Trial n m t q ∧ 2 ≤ H ∧ TrimRate.RateAt n m t q H ∧
      n ≤ 100000000*(goodLetters (u^b) t).card ∧
      1000000*(heavy (u^b) 1000000 (TrimRate.cap m H)).card ≤ n := by
  have hn := sup.room
  let w := u^b
  let t := span n m true
  have big := trial hn f.root_le tight true
  have mp := big.1.rare
  by_cases good : n ≤ 100000000*(goodLetters w t).card
  · have rate := TrimRate.standard big.1
    rw [big.2] at rate
    refine ⟨_,_,2,big.1,le_rfl,rate,good,?_⟩
    rw [cap_eq _ _ 2 (by decide)]
    change 1000000*(heavy w 2 m).card ≤ n
    obtain ⟨E,few,short⟩ := TrimPalette.shorter g f
    have sub : heavy w 2 m ⊆ (heavy w 2 m ∩ shortCycles w (m/b+1)) ∪ E := by
      intro x hx
      by_cases hx' : x ∈ E
      · exact mem_union_right _ hx'
      exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr
        ⟨mem_univ _,Nat.lt_succ_of_le (short x hx')⟩⟩)
    have a := near_heavy f (Nat.succ_pos (m/b)) (by decide : 0 < 2)
      (TrimFee.long_cut g f hn tight incl)
    have d := (card_le_card sub).trans (card_union_le _ _)
    change (heavy w 2 m ∩ shortCycles w (m/b+1)).card ≤ m at a
    omega
  obtain ⟨_,h3,h4,h5⟩ := TrimFee.fee g f hn tight incl big.1
  by_cases small : log (m:ℝ) ≤ 516/1000*log (n:ℝ)
  · obtain ⟨sc,rate,pay⟩ := TrimTrial.early hn f.root_le tight small
    have few := enough_early g f sup tight incl small sc pay
    have a := card_letters (u^b) (TrimRate.short n m)
    exact ⟨_,_,3,sc,by decide,rate,by omega,short_heavy f big.1 (by decide) good h3⟩
  obtain ⟨sc,eq⟩ := trial hn f.root_le tight false
  have pay : (span n m false:ℝ)*m ≤ 689/1000*log (m:ℝ)*n := by
    have z := (time hn f.root_le sc.upperM false).2.2
    norm_num [signalSize] at z ⊢
    exact z
  have few := enough_rest g f sup tight incl sc pay
  have a := card_letters (u^b) (span n m false)
  have many : n ≤ 100000000*(goodLetters (u^b) (span n m false)).card := by omega
  by_cases mid : log (m:ℝ) ≤ 677/1000*log (n:ℝ)
  · exact ⟨_,_,4,sc,by decide,middle_rate hn mid sc,many,
      short_heavy f big.1 (by decide) good (h4 (le_of_not_ge small))⟩
  have r := TrimRate.standard sc
  have last : quota n m (span n m false) = 5 := by
    rw [eq]
    change portion n m = 5
    unfold portion
    rw [ite_eq_right]; intro h; exfalso; linarith only [h,mid,hn.plus]
  rw [last] at r
  exact ⟨_,_,5,sc,by decide,r,many,short_heavy f big.1 (by decide) good (h5 (le_of_not_ge mid))⟩

end Diameter250.Faster.Independent.TrimChoice
end
