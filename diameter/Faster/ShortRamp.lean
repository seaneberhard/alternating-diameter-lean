import Improved.BridgeBand

/-!
# The price of advancing from the intermediate law

Refine the number of doublings in Improved.BridgeBand. For the final
conversion we only need to reach each prescribed tuple. Both the extra
squarings and the information cost are bounded by powers of log n.
-/
noncomputable section
open Real Finset Equiv Vtlean.NonVN GroupDiameter Babai.Alt
namespace Diameter250.Shuffle
variable {n t k m : ℕ} {S : Finset (A n)} {r b c : ℝ} {μ : Law (Perm (Fin n))}

lemma ramp_repeats (hn : Room n) {v : ℕ} (lo : 1 ≤ v) (cap : (v:ℝ) ≤ log (n:ℝ)^5) :
    ∃ k : ℕ, (2:ℝ)^k ≤ (n:ℝ)^(1/10000:ℝ) ∧
      (1/2:ℝ)^(2^k:ℕ) ≤ ((n:ℝ)^(22*v))⁻¹ := by
  have np := hn.pos
  have lp := hn.plus
  have vp : (1:ℝ) ≤ v := Nat.one_le_cast.mpr lo
  have floor : 1 ≤ 44*(v:ℝ)*log (n:ℝ) := by
    linarith only [hn.L,mul_le_mul_of_nonneg_right vp lp.le]
  obtain ⟨i,l,u⟩ := exists_nat_pow_near floor (by norm_num : (1:ℝ)<2)
  refine ⟨i+1,?_,?_⟩
  · apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
    rw [pow_succ]
    have c : 88 ≤ log (n:ℝ)^4 :=
      (by linarith only [hn.L] : 88 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))
    linarith only [mul_le_mul_of_nonneg_right cap lp.le,l,
      mul_le_mul_of_nonneg_right c (show 0 ≤ log (n:ℝ)^6 by positivity)]
  rw [one_div,inv_pow,inv_le_inv₀ (by positivity) (by positivity),
    ← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [u,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show (0:ℝ) ≤ 2^(i+1) by positivity), pow_pos (by norm_num : (0:ℝ)<2) (i+1)]

lemma ramp_entropy (hn : Room n) (top : (t:ℝ) ≤ log (n:ℝ)^5) :
    ↑(2*t:ℕ)*log (n:ℝ) ≤ (n:ℝ)^(1/10000:ℝ) := by
  have l := hn.plus
  have a : 2 ≤ log (n:ℝ)^4 := (by linarith only [hn.L] : 2 ≤ log (n:ℝ)).trans
    (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  push_cast
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ log (n:ℝ)^6 by positivity),
    mul_le_mul_of_nonneg_right top l.le]

theorem ramp_cross (hn : Room n) (hr : 0 ≤ r)
    (hl : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (ht : 2*t ≤ n) (lo : 2 ≤ t) (top : (t:ℝ) ≤ log (n:ℝ)^5)
    (quality : collisions t (symmetrize μ ^ m) ≤ 1+1/2)
    (bill : (n:ℝ)^(1/10000:ℝ)*m ≤ (n:ℝ)^b)
    (ab : 1/10000 ≤ b) (price : (1/10000+b)/2+1/10000 ≤ c) :
    Babai.Reaches (ball S ((n:ℝ)^c*r)) (Tuples n t) := by
  obtain ⟨k,cost,s⟩ := ramp_repeats hn (by omega) top
  have a := (repeat_power ht quality k).trans s
  rw [←pow_mul] at a
  have bnd : ((m * 2^k:ℕ):ℝ) ≤ (n:ℝ)^b := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    exact (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)).trans bill
  intro x g
  exact Walk.reach_quick hn hr hl (probability hn (by omega) (by omega) a x (g • x))
    bnd (ramp_entropy hn top) ab price

lemma narrow_ramp (d : Band n t) :
    log (distance n t) < log (distance n (ramp n)) + 122/1000 := by
  have hn := d.tall
  have gl : log (n:ℝ)^(1886/1000:ℝ) ≤ ramp n := Nat.le_ceil _
  have a := log_le_log (rpow_pos_of_pos hn.plus _) gl
  have b := log_le_log d.roomy.pos
    (show (t:ℝ) ≤ (1000*log (n:ℝ))^2 from (Nat.lt_ceil.mp d.below).le)
  rw [log_rpow hn.plus] at a
  rw [log_pow,log_mul (by norm_num) hn.plus.ne'] at b
  push_cast at b
  have gp : 0 < distance n (ramp n) := by
    unfold distance
    linarith only [a,hn.deep]
  rw [log_lt_iff_lt_exp (zero_lt_one.trans_le d.room),exp_add,exp_log gp]
  have c : 1129/1000 ≤ exp (122/1000) := by
    have q : (1 + 122/1000/64:ℝ)^64 ≤ (exp (122/1000/64))^64 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (122/1000/64)]) _
    rw [← Real.exp_nat_mul, show (↑(64:ℕ):ℝ)*(122/1000/64)=122/1000 by norm_num] at q
    exact le_trans (by norm_num) q
  have room : distance n t < distance n (ramp n) * (1129/1000) := by
    unfold distance
    linarith only [a,b,hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  exact room.trans_le (mul_le_mul_of_nonneg_left c gp.le)

lemma short_ramp_price (hn : Room n) :
    (n:ℝ)^(1/10000:ℝ) * 2^⌈514/1000*log (n:ℝ)⌉₊ ≤ (n:ℝ)^(357/1000:ℝ) := by
  have np := hn.pos
  have lp := hn.plus
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 514/1000 * log (n:ℝ))
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow np,log_pow,log_rpow np]
  linarith only [hn.L,h,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg ⌈514/1000*log (n:ℝ)⌉₊)]

theorem short_ramp (hn : Tall n) (hr : 0 ≤ r) (h : Level S r (ramp n)) :
    Babai.Reaches (ball S ((n:ℝ)^(179/1000:ℝ)*r)) (Tuples n (start n)) := by
  have pn := hn.size
  have z := hn.start_low
  by_cases top : start n ≤ ramp n
  · intro x g
    exact ((h.restrict top).radius (le_mul_of_one_le_left hr
      (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 179/1000)))).transport (by omega) x (g • x)
  let k := ⌈514/1000*log (n:ℝ)⌉₊
  obtain ⟨ht,μ,hμ⟩ := h
  have hm := liftLaw_mixes (t:=ramp n) (by omega) (precision_lt
    (by have := ramp_large hn.toRoom;omega) (by omega)).le hμ
  rcases ramp_steps hn (Walk.mix_symm hm) (lt_of_not_ge top) k with ok|⟨t,d,hg,-⟩
  · apply ramp_cross hn.toRoom hr (fun _ hg => liftLaw_support μ hg)
      (by have := hn.toLarge.spare;omega) (by omega) hn.start_le ok
      (b:=357/1000) _ (by norm_num) (by norm_num)
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact short_ramp_price hn.toRoom
  have p := hn.plus
  have lo : 122/1000 ≤ (k:ℝ)/(421/100*log (n:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    unfold k
    linarith only [Nat.le_ceil (514/1000*log (n:ℝ)),p]
  exact False.elim (by linarith only [narrow_ramp d,hg,lo])

end Diameter250.Shuffle
