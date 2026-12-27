import LowMid
import SpeedLaw
import WeightedGap
import WeightedSize

/-! Direct use of a large ball at a radius with a starting law.
If all nontrivial quotients move enough points, the uniform ball
gives the weighted walk a constant gap on the target tuples. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.DirectVolume
open PowerBase

variable {n t : ℕ} {S : Finset (A n)} {r : ℝ}

private lemma promote (hn : Room n) (hr : 0 ≤ r) (ht : t+2 ≤ n)
    (slack : (↑(2*t):ℝ) * log (n:ℝ) < (n:ℝ)^(199999/100000000:ℝ))
    {W : Law (A n)} (supp : W.support ⊆ ball S (2*r))
    (rev : PowerBase.Symm W) (gap : Gap W (Tuples n t) (1/896)) :
    Level S ((n:ℝ)^(21/10000:ℝ)*r) t := by
  let x := (n:ℝ)^(199999/100000000:ℝ)
  let j := ⌈10000*x⌉₊
  have one : 1 ≤ x := one_le_rpow hn.one.le (by norm_num)
  have high : (j:ℝ) ≤ 10001*x :=
    (Nat.ceil_lt_add_one (show 0 ≤ 10000*x by linarith only [one])).le.trans
      (by linarith only [one])
  have half : Gap (M W W) (Tuples n t) (1/1792) := by
    intro f hf
    rw [PowerMix.D_M]
    linarith only [gap f hf]
  have fee : 11*(t:ℝ)*log (n:ℝ) ≤ (j:ℝ)*(1/1792) := by
    push_cast at slack
    change 2*(t:ℝ)*log (n:ℝ) < x at slack
    linarith only [slack,one,show 10000*x ≤ (j:ℝ) from Nat.le_ceil _]
  have mix := PowerDamp.mixes (by omega : 1 ≤ n) (by omega : t ≤ n) rev rev
    (by norm_num : (1:ℝ)/1792 ≤ 1) half fee
  refine ⟨ht,_,mix.enlarge ?_⟩
  apply (SpeedLaw.support (by positivity : 0 ≤ 2*r) (PowerPrice.M_support supp supp) j).trans
  apply ball_mono
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  have L : 20002 ≤ log (n:ℝ)^10 :=
    (show 20002 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have pay : log (n:ℝ)^10*x ≤ (n:ℝ)^(21/10000:ℝ) :=
    hn.power (x:=199999/100000000) (by norm_num)
  linarith only [pay,high,mul_le_mul_of_nonneg_right L (zero_le_one.trans one)]

private lemma separated (hn : Room n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (bad : ¬diam S ≤ (n:ℝ)^(67171/10000:ℝ)*r)
    {b : Law (A n)} (sb : b.support ⊆ ball S r) :
    ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ) := by
  have h0 := zero_le_one.trans hr
  have triple : Level S (2*r) 3 :=
    (lev.restrict (by have := hn.start_low; omega : 3 ≤ start n)).radius (by linarith)
  intro g hg h hh diff
  have mem := mem_ball_mul h0 h0 (mem_ball_inv (sb hh)) (sb hg)
  rw [← two_mul] at mem
  have many : n < 4*(h⁻¹*g).val.support.card := by
    by_contra! small
    apply bad
    apply (XIII.small_six hn.toLarge gen (by linarith) triple mem
      (fun e => diff (inv_mul_eq_one.mp e).symm) small).trans
    have two : 2 ≤ (n:ℝ)^(7171/10000:ℝ) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    rw [show (67171/10000:ℝ) = (↑(6:ℕ):ℝ)+7171/10000 by norm_num,
      rpow_add hn.pos, rpow_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two h0) (by positivity)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<5),mul_comm]
  exact_mod_cast (show n ≤ 5*(h⁻¹*g).val.support.card by omega)

theorem exit : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → ∀ {r : ℝ}, 1 ≤ r →
      Level S r (start n) → (n:ℝ)^(2/1000:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(67171/10000:ℝ)*r := by
  have sizes := WeightedSize.sizes_pos (k:=10^12) (a:=199999/100000000)
    (b:=2/1000) (η:=1/10^10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_room,LowMid.routed_cost,sizes] with n hn cost scale
  intro S gen r hr lev vol
  by_contra bad
  have h0 := zero_le_one.trans hr
  have many : 10^12 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (start_sq n)
    exact (show (1000000000000:ℝ) ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (2:ℕ) ≠ 0))
  obtain ⟨t,more,third,slack,lower,top,past⟩ := LowMid.mid_scale hn
    (a:=199998/100000000) (d:=199999/100000000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨kn,_,tu,thirdU,ratio,matching⟩ := scale
  have cap : t ≤ ⌈(n:ℝ)^(199999/100000000:ℝ)⌉₊ :=
    Nat.cast_le (α:=ℝ) |>.mp (top.trans (Nat.le_ceil _))
  let b := Core.words S r
  have sb : b.support ⊆ ball S r := (support_unifOn (ball S r) ⟨1,one_ball _ _⟩).subset
  have atom (g : A n) : b.mass g ≤ exp (-(⌈(n:ℝ)^(2/1000:ℝ)⌉₊:ℝ)/10) := by
    unfold b Core.words
    erw [mass_unifOn]
    split
    · have p : 0 < ((ball S r).card:ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
      rw [one_div, ← Real.exp_log p, ← Real.exp_neg, Real.exp_le_exp]
      change _ ≤ Real.log ((ball S r).card:ℝ) at vol
      have one := one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 2/1000)
      linarith only [vol,one,Nat.ceil_lt_add_one (zero_le_one.trans one)]
    exact (exp_pos _).le
  obtain ⟨_,μ,mix⟩ := lev.restrict many
  have gap := WeightedGap.gap (by have := hn.size;omega : 672 ≤ n)
    (by norm_num : 2 ≤ (10:ℕ)^12) kn (many.trans_lt more) (cap.trans_lt tu)
    thirdU matching atom (separated hn gen hr lev bad sb) (η:=1/10^10) (by norm_num)
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg _)).trans ratio) mix
  have supp : (conv b (JointWords.words μ)).support ⊆ ball S (2*r) := by
    intro g hg
    obtain ⟨x,hx,h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp h
    have mem : y ∈ ball S r := by
      by_contra miss
      rw [Law.mem_support,JointWords.words,Law.mass_ofFinset,ite_eq_right miss] at hy
      exact hy rfl
    rw [two_mul]
    exact mem_ball_mul h0 h0 (sb hx) mem
  have out := promote hn h0 (by omega) slack (BuildWalk.step_support supp)
    (BuildWalk.reversible _) gap
  apply bad
  rw [show (67171/10000:ℝ) = 6715/1000 + 21/10000 by norm_num,
    rpow_add hn.pos, mul_assoc]
  exact cost gen (by positivity) past lower out

end Diameter250.Faster.Independent.DirectVolume
end
