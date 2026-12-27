import Faster.ShortRamp

/-!
Start the doubling argument at degree ⌈(log n)^1.901⌉.
The induction is that of Improved/BridgeBand. We use the
logarithmic comparison from FineReach with the shorter distance.
-/
noncomputable section
open Real Finset Equiv Vtlean.NonVN GroupDiameter Babai.Alt
namespace Diameter250.Faster.Independent.NextReach
open Diameter250.Shuffle (gate Band distance layout double ramp_cross)
variable {n t : ℕ} {S : Finset (A n)} {r : ℝ}

def ramp (n : ℕ) := ⌈log (n:ℝ)^(1901/1000:ℝ)⌉₊

lemma gate_ramp (hn : Tall n) : gate n ≤ ramp n :=
  Nat.ceil_mono (rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num))

lemma ramp_large (hn : Room n) : 10000 ≤ ramp n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_ofNat]
  exact hn.L.trans ((rpow_one _).symm.le.trans
    ((rpow_le_rpow_of_exponent_le (by linarith only [hn.L])
      (by norm_num : (1:ℝ) ≤ 1901/1000)).trans (Nat.le_ceil _)))

lemma ramp_steps (hn : Tall n) {ν : Law (Perm (Fin n))} (h : Mixes ν (ramp n))
    (below : ramp n < start n) (k : ℕ) :
    collisions (start n) (ν^(2^k:ℕ)) ≤ 1+1/2 ∨
    ∃ t, Band n t ∧ log (distance n (ramp n)) + k/(421/100*log (n:ℝ)) ≤ log (distance n t) ∧
      Mixes (ν^(2^k:ℕ)) t := by
  induction k with
  | zero =>
    rw [pow_zero,pow_one]
    exact .inr ⟨ramp n,⟨hn,gate_ramp hn,below⟩,by simp,h⟩
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul,sq]
    rcases ih with done|⟨t,d,low,mixes⟩
    · exact .inl ((le_min_iff.mp collisions_mul_le_min).1.trans done)
    obtain ⟨b,h,k',m,s,j,plan⟩ := layout d
    obtain ⟨v,go⟩ := plan.advance
    obtain ⟨mix,good⟩ := double plan go mixes mixes
    by_cases top : start n ≤ v
    · left
      have c := (collisions_mono top mix.le (μ:=(ν^(2^k:ℕ)) * (ν^(2^k:ℕ)))).trans good
      exact c.trans (add_le_add le_rfl ((div_le_iff₀ d.roomy.pos).mpr
        (by
          have h : (10000:ℝ) ≤ t := by exact_mod_cast d.roomy.size
          linarith only [h])))
    refine .inr ⟨v,⟨hn,d.above.trans go.up.le,lt_of_not_ge top⟩,?_,mix⟩
    rw [Nat.cast_succ,add_div,←add_assoc]
    exact (add_le_add_left low _).trans go.progress

lemma distance_bound (d : Band n t) :
    log (distance n t) < log (distance n (ramp n)) + 10430/100000 := by
  have hn := d.tall
  have gl : log (n:ℝ)^(1901/1000:ℝ) ≤ ramp n := Nat.le_ceil _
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
  have c : 110988/100000 ≤ exp (10430/100000) := by
    have q : (1 + 10430/100000/128:ℝ)^128 ≤ (exp (10430/100000/128))^128 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (10430/100000/128)]) _
    rw [← Real.exp_nat_mul, show (↑(128:ℕ):ℝ)*(10430/100000/128)=10430/100000 by norm_num] at q
    exact le_trans (by norm_num) q
  have room : distance n t < distance n (ramp n) * (110988/100000) := by
    unfold distance
    linarith only [a,b,hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  exact room.trans_le (mul_le_mul_of_nonneg_left c gp.le)

lemma power_price (hn : Room n) :
    (n:ℝ)^(1/10000:ℝ) * 2^⌈43911/100000*log (n:ℝ)⌉₊ ≤ (n:ℝ)^(3045/10000:ℝ) := by
  have np := hn.pos
  have lp := hn.plus
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 43911/100000 * log (n:ℝ))
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow np,log_pow,log_rpow np]
  linarith only [hn.long,h,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg ⌈43911/100000*log (n:ℝ)⌉₊)]

theorem short_ramp (hn : Tall n) (hr : 0 ≤ r) (h : Level S r (ramp n)) :
    Babai.Reaches (ball S ((n:ℝ)^(15240/100000:ℝ)*r)) (Tuples n (start n)) := by
  have pn := hn.size
  have z := hn.start_low
  by_cases top : start n ≤ ramp n
  · intro x g
    exact ((h.restrict top).radius (le_mul_of_one_le_left hr
      (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 15240/100000)))).transport (by omega) x (g • x)
  let k := ⌈43911/100000*log (n:ℝ)⌉₊
  obtain ⟨ht,μ,hμ⟩ := h
  have hm := liftLaw_mixes (t:=ramp n) (by omega) (precision_lt
    (by have := ramp_large hn.toRoom;omega) (by omega)).le hμ
  rcases ramp_steps hn (Walk.mix_symm hm) (lt_of_not_ge top) k with ok|⟨t,d,hg,-⟩
  · apply ramp_cross hn.toRoom hr (fun _ hg => liftLaw_support μ hg)
      (by have := hn.toLarge.spare;omega) (by omega) hn.start_le ok
      (b:=3045/10000) _ (by norm_num) (by norm_num)
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact power_price hn.toRoom
  have p := hn.plus
  have lo : 10430/100000 ≤ (k:ℝ)/(421/100*log (n:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    unfold k
    linarith only [Nat.le_ceil (43911/100000*log (n:ℝ)),p]
  exact False.elim (by linarith only [distance_bound d,hg,lo])


end Diameter250.Faster.Independent.NextReach
