import Six.OrbitAdvance

/-! The intermediate trace iteration, paper.tex lines 537–553,
1093–1104 and 1383–1387. The initial degree and distance bound are
from Sharper/NextReach.lean lines 14–24 and 53–75, af8021f. -/
noncomputable section
open Real Finset Equiv Vtlean.NonVN GroupDiameter Babai.Alt Diameter250
open Diameter250.Shuffle (gate Band distance ramp_cross)
open Six.OrbitAdvance

namespace Six.OrbitClimb
variable {n t m : ℕ} {S : Finset (A n)} {r a q b c : ℝ}

def ramp (n : ℕ) := ⌈log (n:ℝ)^(1901/1000:ℝ)⌉₊

lemma gate_ramp (hn : Tall n) : gate n ≤ ramp n :=
  Nat.ceil_mono (rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num))

lemma ramp_large (hn : Room n) : 10000 ≤ ramp n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_ofNat]
  exact hn.L.trans ((rpow_one _).symm.le.trans
    ((rpow_le_rpow_of_exponent_le (by linarith only [hn.L])
      (by norm_num : (1:ℝ) ≤ 1901/1000)).trans (Nat.le_ceil _)))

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


/-- The remaining average estimate of the cycle exchange. The power tested
is the square of the current positive power rounded up to a multiple of 255. -/
def ExtraTrace (ν : Law (Perm (Fin n))) (a b : ℝ) : Prop :=
  ∀ t m : ℕ, Band n t → ramp n ≤ t → 0 < m →
    (n:ℝ)^(1/10000:ℝ)*m ≤ (n:ℝ)^b →
    fixedTuples t (((ν^2)^((m+254)/255))^255) ≤ 3/2 →
    ∃ ℓ : ℕ, keep n t a ≤ ℓ ∧ ℓ ≤ 2*t ∧
      fixedTuples ℓ (((ν^2)^((m+254)/255))^256) ≤ exp (((ℓ-keep n t a:ℕ):ℝ)/20)/2000

def repeatCount : ℕ → ℕ
  | 0 => 1
  | k+1 => Fast.longer (repeatCount k)

lemma positive (k : ℕ) : 0 < repeatCount k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [repeatCount, Fast.longer]; omega

lemma price (k : ℕ) :
    log ((repeatCount k:ℝ)+65536) ≤ log 65537 + k*(39141/10000000:ℝ) := by
  induction k with
  | zero => norm_num [repeatCount]
  | succ k ih =>
    rw [repeatCount, Nat.cast_succ]
    linarith only [Fast.next_price (repeatCount k), ih]

theorem price_le (hn : Tall n) (h : q*(39141/10000000) + 0.000101 ≤ b)
    {k : ℕ} (hk : (k:ℝ) ≤ q * log (n:ℝ) + 1) :
    (n:ℝ)^(1/10000:ℝ)*repeatCount k ≤ (n:ℝ)^b := by
  apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by norm_num : (0:ℝ) ≤ 65536)) (by positivity : 0 ≤ (n:ℝ)^(1/10000:ℝ)))
  rw [← log_le_log_iff (by have := hn.pos; positivity) (rpow_pos_of_pos hn.pos _),
      log_mul (by have := hn.pos; positivity) (by positivity), log_rpow hn.pos, log_rpow hn.pos]
  linarith only [price k, hk, hn.long, mul_le_mul_of_nonneg_right h hn.plus.le,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 65537)]



variable {ν : Law (Perm (Fin n))}

private theorem iterate (hn : Tall n) (pd : PositiveDefinite ν)
    (initial : collisions (ramp n) ν ≤ 3/2) (h : ExtraTrace ν a b)
    (ha : 0 < a) (ha' : a ≤ 0.004) (bill : q*(39141/10000000) + 0.000101 ≤ b)
    {k : ℕ} (hk : (k:ℝ) ≤ q*log (n:ℝ) + 1) :
    (∃ i ≤ k, collisions (start n) (ν ^ repeatCount i) ≤ 3/2) ∨
    ∃ t, Band n t ∧ ramp n ≤ t ∧
      log (distance n (ramp n)) + k*(a/log (n:ℝ)) ≤ log (distance n t) ∧
      collisions t (ν ^ repeatCount k) ≤ 3/2 := by
  induction k with
  | zero =>
    by_cases top : start n ≤ ramp n
    · have htop : ramp n ≤ n := by
        refine le_trans (b:=start n) ?_ (by have := hn.toLarge.spare; omega)
        exact Nat.ceil_le.mpr ((rpow_le_rpow_of_exponent_le
          (by linarith only [hn.L] : 1 ≤ log (n:ℝ)) (by norm_num : (1901:ℝ)/1000 ≤ 2)).trans
          (by rw [Real.rpow_two]; exact start_sq n))
      exact Or.inl ⟨0,le_rfl,by rw [repeatCount,pow_one]; exact (collisions_mono top htop).trans initial⟩
    exact Or.inr ⟨ramp n,⟨hn,gate_ramp hn, lt_of_not_ge top⟩,le_rfl,by simp,by simpa [repeatCount]⟩
  | succ k ih =>
    have hprev : (k:ℝ) ≤ q*log (n:ℝ)+1 := by rw [Nat.cast_succ] at hk; linarith only [hk]
    rcases ih hprev with ⟨i,hi,mix⟩ | ⟨t,band,lo,prog,mix⟩
    · exact Or.inl ⟨i,by omega,mix⟩
    have old : fixedTuples t (((ν^2)^((repeatCount k+254)/255))^255) ≤ 3/2 := by
      rw [← pow_mul, ← Fast.collision_power pd]
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le
        (show repeatCount k ≤ (repeatCount k+254)/255*255 by omega)
      rw [hu,pow_add]
      exact (le_min_iff.mp collisions_mul_le_min).1.trans mix
    obtain ⟨ℓ,hl,sz,extra⟩ := h t _ band lo (positive k) (price_le hn bill hprev) old
    obtain ⟨tv,near,gain⟩ := OrbitAdvance.advance band ha ha'
    have next := OrbitSpectral.step band tv.le hl sz near pd mix extra
    by_cases top : start n ≤ keep n t a
    · have vn : keep n t a ≤ n := by have := band.n_room; omega
      exact Or.inl ⟨k+1,le_rfl,(collisions_mono top vn).trans next⟩
    refine Or.inr ⟨_,⟨hn,band.above.trans tv.le,lt_of_not_ge top⟩,lo.trans tv.le,?_,next⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left prog _).trans gain



private theorem init {B : Finset (A n)} (hn : Tall n) (μ : Babai.Law B)
    (ht : t+2 ≤ n) (ht' : 1 ≤ t) (hμ : μ.Mixes (Tuples n t) (precision n t)) :
    collisions t (symmetrize (liftLaw μ)) ≤ 3/2 := by
  classical
  let N : ℝ := Fintype.card (Tuple n t)
  have : Nonempty (Tuple n t) := ⟨Fin.castLEEmb (by omega)⟩
  have hN : 0 < N := by unfold N; positivity
  let p (x y : Tuple n t) := (liftLaw μ).pr fun g => g • x = y
  have row (x : Tuple n t) : ∑ y, p x y = 1 := ((liftLaw μ).map (fun g => g • x)).sum_pr
  have he : precision n t ≤ 1/2 := by
    rw [precision, one_div]
    exact inv_anti₀ (by norm_num) ((show (2:ℝ) ≤ n by
      exact_mod_cast (show 2 ≤ n by omega)).trans (le_self_pow₀ hn.one.le (by omega)))
  have cap (x y : Tuple n t) : p x y ≤ (3/2) * N⁻¹ := by
    have b := (abs_le.mp (Babai.Law.mixes_iff.mp (hμ.weaken he) x y)).2
    have hb : p x y - N⁻¹ ≤ (1/2) * N⁻¹ := by
      unfold p
      rw [Law.pr_eq]
      exact b
    linarith only [hb]
  apply (le_min_iff.mp (collisions_mul_le_min (μ₁:=(liftLaw μ).map (·⁻¹))
    (μ₂:=liftLaw μ) (ℓ:=t))).2.trans
  unfold collisions
  calc
    _ ≤ ∑ x : Tuple n t, ∑ y : Tuple n t, ((3/2) * N⁻¹) * p x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (cap x y) ((liftLaw μ).pr_nonneg _)
    _ = 3/2 := by
      simp only [← Finset.mul_sum, row, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change 3/2 * (N * N⁻¹) = _
      field_simp

theorem climb (hn : Tall n) (pd : PositiveDefinite ν)
    (initial : collisions (ramp n) ν ≤ 3/2) (h : ExtraTrace ν a b)
    (ha : 0 < a) (ha' : a ≤ 0.004) (hq : 0 ≤ q) (gain : 0.1043 ≤ q*a)
    (bill : q*(39141/10000000) + 0.000101 ≤ b) :
    ∃ m : ℕ, (n:ℝ)^(1/10000:ℝ)*m ≤ (n:ℝ)^b ∧ collisions (start n) (ν^m) ≤ 3/2 := by
  let k := ⌈q*log (n:ℝ)⌉₊
  have bound : (k:ℝ) ≤ q * log (n:ℝ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hq hn.plus.le)).le
  rcases iterate hn pd initial h ha ha' bill bound with ⟨i,hi,hit⟩ | ⟨t,d,_,prog,_⟩
  · exact ⟨repeatCount i,price_le hn bill ((Nat.cast_le.mpr hi).trans bound),hit⟩
  have add : 0.1043 ≤ k * (a / log (n:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hn.plus]
    linarith only [mul_le_mul_of_nonneg_left gain hn.plus.le,
      mul_le_mul_of_nonneg_right (show q*log (n:ℝ) ≤ (k:ℝ) from Nat.le_ceil _) ha.le]
  exact False.elim (by linarith only [add,prog,distance_bound d])




/-- This is the remaining estimate for a given starting level and radius.
Only the tuple law itself is required on the generating set. -/
def ExchangeBound (S : Finset (A n)) (r a b : ℝ) : Prop :=
  ∀ μ : Babai.Law (ball S r), μ.Mixes (Tuples n (ramp n)) (precision n (ramp n)) →
    ExtraTrace (symmetrize (liftLaw μ)) a b

theorem reach (hn : Tall n) (hr : 0 ≤ r) (law : Level S r (ramp n))
    (exch : ExchangeBound S r a b)
    (ha : 0 < a) (ha' : a ≤ 0.004) (hq : 0 ≤ q) (gain : 0.1043 ≤ q*a)
    (bill : q*(39141/10000000) + 0.000101 ≤ b)
    (cost : (1/10000+b)/2+1/10000 ≤ c) :
    Babai.Reaches (ball S ((n:ℝ)^c*r)) (Tuples n (start n)) := by
  obtain ⟨ht,μ,hμ⟩ := law
  have initial := init hn μ ht (by have := ramp_large hn.toRoom; omega) hμ
  obtain ⟨m,hm,hit⟩ := climb hn (positiveDefinite_symmetrize _) initial
    (exch μ hμ) ha ha' hq gain bill
  apply ramp_cross hn.toRoom hr (fun _ hg => liftLaw_support μ hg)
    (by have := hn.toLarge.spare; omega) (by have := hn.start_low; omega) hn.start_le
    (m:=m) (by linarith only [hit]) hm (by linarith only [bill,hq]) cost

theorem first (hn : Tall n) (law : Level S ((n:ℝ)^(104135/100000:ℝ)) (ramp n))
    (exch : ExchangeBound S ((n:ℝ)^(104135/100000:ℝ)) 0.00373 0.1098) :
    Babai.Reaches (ball S ((n:ℝ)^(10964/10000:ℝ))) (Tuples n (start n)) := by
  have out := reach hn (by positivity) law exch (q:=28) (c:=0.05505)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [← Real.rpow_add hn.pos, show (0.05505:ℝ)+104135/100000=10964/10000 by norm_num] at out

theorem second (hn : Tall n) (law : Level S ((n:ℝ)^(101215/100000:ℝ)) (ramp n))
    (exch : ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    Babai.Reaches (ball S ((n:ℝ)^(1066/1000:ℝ))) (Tuples n (start n)) := by
  have out := reach hn (by positivity) law exch (q:=27.3) (c:=0.05365)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine out.mono (ball_mono ?_)
  rw [← Real.rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

end Six.OrbitClimb
