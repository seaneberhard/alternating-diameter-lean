import Improved.Cross

/-!
# From log(n)^(31/20) tuples to transport at the starting level

Remember the original measure and the exact power during the iteration.
The distance bound then halves the exponent, up to rounding.
-/
noncomputable section
open Real Filter Babai.Alt GroupDiameter
namespace Diameter250.Shuffle
variable {n t b h k m s j v : ℕ}
open Equiv Vtlean.NonVN
variable {S : Finset (A n)} {r : ℝ}

lemma gate_large (hn : Room n) : 10000 ≤ gate n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_ofNat]
  exact hn.L.trans ((rpow_one _).symm.le.trans
    ((rpow_le_rpow_of_exponent_le (by linarith only [hn.L])
      (by norm_num : (1:ℝ) ≤ 31/20)).trans (Nat.le_ceil _)))

lemma exhausted (d : Band n t) :
    log (distance n t) < log (distance n (gate n)) + 7/10 := by
  have hn := d.tall
  have gl : log (n:ℝ)^(31/20:ℝ) ≤ gate n := Nat.le_ceil _
  have a := log_le_log (rpow_pos_of_pos hn.plus _) gl
  have b := log_le_log d.roomy.pos
    (show (t:ℝ) ≤ (1000*log (n:ℝ))^2 from (Nat.lt_ceil.mp d.below).le)
  rw [log_rpow hn.plus] at a
  rw [log_pow,log_mul (by norm_num) hn.plus.ne'] at b
  push_cast at b
  have gp : 0 < distance n (gate n) := by
    unfold distance
    linarith only [a,hn.deep]
  rw [log_lt_iff_lt_exp (zero_lt_one.trans_le d.room),exp_add,exp_log gp]
  have c : 2 < exp (7/10) := (log_lt_iff_lt_exp (by norm_num)).mp
    (by linarith only [Real.log_two_lt_d9])
  have room : distance n t ≤ distance n (gate n) * 2 := by
    unfold distance
    linarith only [a,b,hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  exact room.trans_lt (mul_lt_mul_of_pos_left c gp)

lemma rounds (hn : Tall n) {ν : Law (Perm (Fin n))} (h : Mixes ν (gate n))
    (below : gate n < start n) (k : ℕ) :
    collisions (start n) (ν^(2^k:ℕ)) ≤ 1+1/2 ∨
    ∃ t, Band n t ∧ log (distance n (gate n)) + k/(421/100*log (n:ℝ)) ≤ log (distance n t) ∧
      Mixes (ν^(2^k:ℕ)) t := by
  induction k with
  | zero =>
    rw [pow_zero,pow_one]
    exact .inr ⟨gate n,⟨hn,le_rfl,below⟩,by simp,h⟩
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

lemma rounds_price (hn : Room n) :
    (n:ℝ)^(1/100:ℝ) * 2^⌈296/100*log (n:ℝ)⌉₊ ≤ (n:ℝ)^(207/100:ℝ) := by
  have np := hn.pos
  have lp := hn.plus
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 296/100 * log (n:ℝ))
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow np,log_pow,log_rpow np]
  linarith only [hn.L,h,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg ⌈296/100*log (n:ℝ)⌉₊)]

theorem gate_to_transport (hn : Tall n) (hr : 0 ≤ r) (h : Level S r (gate n)) :
    Babai.Reaches (ball S ((n:ℝ)^(106/100:ℝ)*r)) (Tuples n (start n)) := by
  have pn := hn.size
  have z := hn.start_low
  by_cases top : start n ≤ gate n
  · intro x g
    exact ((h.restrict top).radius (le_mul_of_one_le_left hr
      (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 106/100)))).transport (by omega) x (g • x)
  let k := ⌈296/100*log (n:ℝ)⌉₊
  obtain ⟨ht,μ,hμ⟩ := h
  have hm := liftLaw_mixes (t:=gate n) (by omega) (precision_lt
    (by have := gate_large hn.toRoom;omega) (by omega)).le hμ
  rcases rounds hn (Walk.mix_symm hm) (lt_of_not_ge top) k with ok|⟨t,d,hg,-⟩
  · apply short_cross hn.toRoom hr (fun _ hg => liftLaw_support μ hg)
      (by have := hn.toLarge.spare;omega) (by omega) hn.start_le ok
      (b:=207/100) _ (by norm_num) (by norm_num)
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact rounds_price hn.toRoom
  have p := hn.plus
  have lo : 7/10 ≤ (k:ℝ)/(421/100*log (n:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    unfold k
    linarith only [Nat.le_ceil (296/100*log (n:ℝ)),p]
  exact False.elim (by linarith only [exhausted d,hg,lo])

end Diameter250.Shuffle
