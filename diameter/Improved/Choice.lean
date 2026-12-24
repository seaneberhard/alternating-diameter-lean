import Improved.SignalCost
import Improved.Trial

/-!
# Choosing a useful segment

If enough letters already have long periods, take two periods
at a time. Otherwise restrict to periods below the first cut, which
allows four or five at once. In that case a shorter segment suffices.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n m t q N H : ℕ} {w : A n}

def goodLetters (w : A n) (t : ℕ) := univ \ shortCycles w t

lemma card_letters (w : A n) (t : ℕ) :
    (goodLetters w t).card + (shortCycles w t).card = n := by
  simpa [goodLetters] using card_sdiff_add_card_eq_card
    (subset_univ (shortCycles w t))

lemma short_count (hn : Room n) (f : Palette w N m) {b : ℕ} (bp : 0 < b)
    (hN : Cover.capN n/b ≤ N) (price : (b:ℝ)*span n m false ≤ (n:ℝ)^(805/1000:ℝ))
    (e : Cover.Enough n)
    (hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)) :
    1000*(shortCycles w (span n m false)).card ≤ 995*n := by
  let t := span n m false
  obtain ⟨ht,_,cost⟩ := time hn f.root_le hmax false
  norm_num [signalSize] at cost
  change 1000*(shortCycles w t).card ≤ 995*n
  obtain ⟨U,hU,hu,hc⟩ := Cover.cover hn e ht bp price hN f.enough
  have hs : shortCycles w t ⊆ U.biUnion fun b => fixed (w^b) := by
    intro x hx
    obtain ⟨a,ha,div⟩ := hc _ (period_pos w x) (le_of_lt (mem_filter.mp hx).2)
    exact mem_biUnion.mpr ⟨a,ha,mem_fixed.mpr (period_dvd.mpr div)⟩
  have hd : (shortCycles w t).card ≤ U.card * m := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using Finset.sum_le_sum (s:=U)
      (fun a ha => f.maximum a (hu a ha).1 (hu a ha).2)
  have np := hn.pos
  have lp := hn.plus
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht.pos
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (sqrt_pos_of_pos np) f.root_le
  have ml := log_le_log (sqrt_pos_of_pos np) f.root_le
  rw [log_sqrt np.le] at ml
  have mn := (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ) ≤ 1000000000)).trans hn.tiny
  have le : log (m:ℝ) ≤ log (n:ℝ) := log_le_log mp (by linarith only [mn,mp])
  have cap : (t:ℝ)*m ≤ 2*log (n:ℝ)*n := cost.trans
    (mul_le_mul_of_nonneg_right (by linarith only [le,lp]) np.le)
  have tl := log_le_log (by positivity) cap
  rw [log_mul tp.ne' mp.ne',log_mul (by positivity) np.ne',log_mul (by norm_num) lp.ne'] at tl
  have c : 956/1000*log (n:ℝ) + 359/100*(1+log (t:ℝ)) ≤
      4551/1000*log (n:ℝ) - 359/100*log (m:ℝ) := by
    linarith only [tl,hn.long,hn.logs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cross : (689:ℝ)/1000*log (m:ℝ) * (4551/1000*log (n:ℝ) - 359/100*log (m:ℝ)) ≤
      995/1000*log (n:ℝ)^2 := by
    nlinarith only [sq_nonneg (log (m:ℝ)-4551/7180*log (n:ℝ)),sq_nonneg (log (n:ℝ))]
  have price := mul_le_mul cost c
    (show 0 ≤ 956/1000*log (n:ℝ) + 359/100*(1+log (t:ℝ)) from
      add_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg zero_le_one
        (Real.log_nonneg (Nat.one_le_cast.mpr ht.pos))))) (by
          have : 0 ≤ log (m:ℝ) := by linarith
          positivity)
  have hb : ((shortCycles w t).card:ℝ) ≤ (U.card:ℝ)*m := by exact_mod_cast hd
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos lp)
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (log (n:ℝ))),
    mul_le_mul_of_nonneg_right hU mp.le,price,mul_le_mul_of_nonneg_right cross np.le]

variable (h : Palette w N m)
include h

lemma tally (U : Finset ℕ) (hu : U ⊆ Ioc 0 t) (hn : 0 < t)
    (hcap : t^H ≤ N) (hs : U.card ≤ H) :
    ∑ d ∈ U, (colour w d).card ≤ m := by
  have hd : (U : Set ℕ).PairwiseDisjoint (colour w) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun _ ha hb => hne ((mem_colour.mp ha).symm.trans (mem_colour.mp hb))
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans (h.fixed_union U (fun _ ha => mem_Ioc.mp (hu ha)) hn hcap hs)
  intro x hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨d,hd,colour_fixed dvd_rfl hx⟩

theorem near_heavy (hn : 0 < t) (hH : 0 < H) (hcap : t^H ≤ N) :
    ((heavy w H m) ∩ shortCycles w t).card ≤ m := by
  let U := (Ioc 0 t).filter fun d => m < H*(colour w d).card
  have hu : U ⊆ Ioc 0 t := filter_subset _ _
  have hs : U.card < H := by
    by_contra! hbig
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hbig
    have hb := tally h T (hT.trans hu) hn hcap ht.le
    have hc : ∑ _ ∈ T, m < ∑ d ∈ T, H*(colour w d).card :=
      sum_lt_sum_of_nonempty (Finset.card_pos.mp (ht.symm ▸ hH))
        (fun _ hd => (mem_filter.mp (hT hd)).2)
    rw [sum_const,smul_eq_mul,ht,← Finset.mul_sum] at hc
    exact hc.not_ge (Nat.mul_le_mul_left H hb)
  refine (card_le_card ?_).trans (card_biUnion_le.trans (tally h _ hu hn hcap hs.le))
  intro x hx
  exact mem_biUnion.mpr ⟨period w x,mem_filter.mpr ⟨mem_Ioc.mpr ⟨period_pos w x,
    (mem_filter.mp (mem_inter.mp hx).2).2.le⟩,(mem_filter.mp (mem_inter.mp hx).1).2⟩,mem_colour.mpr rfl⟩



omit h in
lemma cap_heavy (w : A n) (m t : ℕ) :
    heavy w 1000000 (lightCap n m t) = heavy w (quota n m t) m := by
  ext x
  simp only [lightCap,quota,portion]
  split_ifs <;> simp only [heavy,mem_filter] <;> exact and_congr_right fun _ => by omega

omit h in
lemma long_cut {b : ℕ} (bp : 0 < b) (bb : b ≤ n) (hn : Room n)
    (hm : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    (m/b+1)^2 ≤ Cover.capN n/b := by
  rw [Nat.le_div_iff_mul_le bp]
  rcases le_or_gt b m with e|e
  · have step : (m/b+1)*b ≤ 2*m := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self m b
      omega
    apply le_trans _ (show (2*m)^2 ≤ Cover.capN n from ?_)
    · apply le_trans _ (Nat.pow_le_pow_left step 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (le_self_pow₀ bp (by decide))
    rw [Cover.capN,Nat.le_floor_iff (by positivity)]
    push_cast
    rw [mul_pow]
    have hp : (2:ℝ)^2 ≤ log (n:ℝ)^10 :=
      le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (10:ℕ) ≠ 0))
    apply (mul_le_mul hp (pow_le_pow_left₀ (by positivity) hm 2)
      (by positivity) (by positivity)).trans
    rw [←rpow_mul_natCast hn.pos.le]
    exact hn.power (by norm_num)
  rw [Nat.div_eq_of_lt e,zero_add,one_pow,one_mul]
  exact bb.trans ((le_self_pow₀ (by omega : 1 ≤ n) (by decide : (2:ℕ) ≠ 0)).trans
    (Cover.sq_le_cap (by omega)))

omit h in
theorem choices {u : A n} {b : ℕ} (g : Reduced u b) (f : Palette (u^b) (Cover.capN n/b) m)
    (hn : Room n) (e : Cover.Enough n)
    (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ∃ t q, Trial n m t q ∧ n ≤ 100000000*(goodLetters (u^b) t).card ∧
      1000000*(heavy (u^b) 1000000 (lightCap n m t)).card ≤ n := by
  have hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ) := tight.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  let w := u^b
  let t := span n m true
  have big := trial hn f.root_le tight true
  have mp := big.1.rare
  by_cases good : n ≤ 100000000*(goodLetters w t).card
  · refine ⟨_,_,big.1,good,?_⟩
    rw [cap_heavy,big.2]
    change 1000000*(heavy w 2 m).card ≤ n
    obtain ⟨E,few,short⟩ := shorter g f
    have sub : heavy w 2 m ⊆ (heavy w 2 m ∩ shortCycles w (m/b+1)) ∪ E := by
      intro x hx
      by_cases hx' : x ∈ E
      · exact mem_union_right _ hx'
      exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr
        ⟨mem_univ _,Nat.lt_succ_of_le (short x hx')⟩⟩)
    have a := near_heavy f (Nat.succ_pos (m/b)) (by decide : 0 < 2)
      (long_cut g.pos g.top hn tight)
    have d := (card_le_card sub).trans (card_union_le _ _)
    change (heavy w 2 m ∩ shortCycles w (m/b+1)).card ≤ m at a
    omega
  obtain ⟨sm,hs⟩ := trial hn f.root_le tight false
  refine ⟨_,_,sm,?_,?_⟩
  · have a := short_count hn f g.pos le_rfl (short_fee g f tight sm).1 e hmax
    have c := card_letters w (span n m false)
    change 1000*(shortCycles w (span n m false)).card ≤ 995*n at a
    change n ≤ 100000000*(goodLetters w (span n m false)).card
    omega
  rw [cap_heavy,hs]
  change 1000000*(heavy w (portion n m) m).card ≤ n
  have tp : 0 < t := big.1.range.pos
  have a := near_heavy f tp (by unfold portion; split <;> decide : 0 < portion n m) (short_fee g f tight big.1).2
  have sub : heavy w (portion n m) m ⊆ (heavy w (portion n m) m ∩ shortCycles w t) ∪ goodLetters w t := by
    intro x hx
    by_cases hx' : x ∈ shortCycles w t
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hx'⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hx'⟩)
  have d := (card_le_card sub).trans (card_union_le _ _)
  change (heavy w (portion n m) m ∩ shortCycles w t).card ≤ m at a
  omega

end Diameter250.Code
