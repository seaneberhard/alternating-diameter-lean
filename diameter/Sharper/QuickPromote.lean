import Faster.Main

/-! In the last amplification of Faster/Upgrade use 1000t ≤ 1145k,
and spend the available layer estimate at rate .000355.
The local proofs follow Reduction/Records and Faster/Layer. -/
noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n k t m : ℕ} {S : Finset (A n)} {r a : ℝ}

lemma narrow_power (hn : 1 ≤ n) (ht : t ≤ n) (hs : 1000*t ≤ 1145*k) (h : (252/10:ℝ) ≤ a*m) :
    rate n k a ^ m ≤ (precision n t * (Fintype.card (Tuples n t):ℝ)⁻¹)^2 := by
  have p : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le p
  have f : (Fintype.card (Tuples n t):ℝ) ≤ (n:ℝ)^t := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n t
  rw [rate,precision,inv_pow,← mul_inv,inv_pow]
  · have hp : (0:ℝ) < Fintype.card (Tuples n t) := by
      have : Nonempty (Tuples n t) := ⟨Fin.castLEEmb ht⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    apply inv_anti₀ (by positivity)
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left f (pow_nonneg np.le (10*t))) 2).trans
    rw [← pow_add,← pow_mul,← Real.rpow_natCast,← Real.rpow_mul_natCast np.le]
    apply rpow_le_rpow_of_exponent_le p
    have hs' : 1000*(t:ℝ) ≤ 1145*k := by exact_mod_cast hs
    push_cast
    linarith only [hs',mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]

theorem narrow_layers (hr : 0 ≤ r)
    (hk : k ≤ t) (ht : t+2 ≤ n) (hs : 1000*t ≤ 1145*k)
    (ha : 0 < a) (ha' : a ≤ 20)
    (μ ν : Law (ball S r)) (hm : μ.Mixes (Tuples n k) (precision n k))
    (next : ∀ j, k < j → j ≤ t →
      OnLayer (μ.product ν (D:=ball S (2*r)) (fun _ hx _ hy =>
        ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy))) j (rate n k a)) :
    Level S (2*(⌈(252/10:ℝ)/a⌉₊:ℝ)*r) t := by
  have hn : 1 ≤ n := by omega
  have len : ∀ x ∈ ball S r, ∀ y ∈ ball S r, x*y ∈ ball S (2*r) :=
    fun _ hx _ hy => ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy)
  have base := (hm.damps.mono (precision_rate hn ha')).right ν len
  have dp := all_layers hk ht base next
  have nn : 0 ≤ rate n k a := by unfold rate; positivity
  let m := ⌈(252/10:ℝ)/a⌉₊
  obtain ⟨η,hη⟩ := iterate_damping _ (by positivity) nn dp m
  have en : (252/10:ℝ) ≤ a*m := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have ne : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  have close := hη.mixes (pow_nonneg nn _) (by unfold precision; positivity)
    (narrow_power hn (by omega) hs en)
  exact ⟨ht,_,close.enlarge (ball_mono (by unfold m;exact le_of_eq (by ring)))⟩


end Babai.Alt
end

noncomputable section
open Real Finset Vtlean.NonVN Diameter250 Diameter250.XIII
namespace Babai.Alt.Reading.Thirteen
open Classical Overlap

variable {n k i j q : ℕ} {S D' : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {F : Finset (Fin n)}

private lemma layer_reciprocal (S : Finset (A n)) (r : ℝ) :
    exp (4855/10000*volume S r) * exp (4855/10000*volume S r) /
      (ball S r).card ≤ exp (-(29/1000:ℝ)*volume S r) := by
  have vol : exp (volume S r) = ((ball S r).card:ℝ) :=
    Real.exp_log (Vtlean.NonVN.card_pos _ _)
  rw [← Real.exp_add, ← vol, ← Real.exp_sub]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Harmonic contraction on a layer with prefix blocks of sizes i and j. -/
theorem narrow_layer (hn : Room n) (hi : 2*i ≤ k) (hj : 2*j ≤ k)
    (hk : start n ≤ k) (hq : q = (146*k+999)/1000)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r))
    (big : 4*k ≤ n) (enough : 4*k ≤ F.card)
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hb : (ball S r).Nonempty)
    (len : ∀ v ∈ ball S r, ∀ x ∈ ball S r, v*x ∈ D')
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (rpt : Forecast13 (ball S r) F (exp (4855/10000*volume S r)) ((ball S r).card:ℝ)
      ((n:ℝ)^(2685/100000:ℝ)))
    (fin : ((n:ℝ)^(2685/100000:ℝ))^(i+j) * (4*chargePins n F.card (i+j) *
        (((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1886/10000:ℝ)*q))) ≤
      ((1/8192:ℝ)^2*((F.card:ℝ)/(4096*n))^(i+j) * rate n k (355/1000000))^2) :
    OnLayer (μ.product (Law.uniform hb) len) (i+j+q) (rate n k (355/1000000)) := by
  have hk1 : 100000 ≤ k := by
    refine le_trans ?_ hk
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    exact (show (100000:ℝ) ≤ (10000:ℝ)^2 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) hn.L 2).trans (start_sq n))
  have fpos : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have npos := hn.pos
  have split (x y : ℝ) : x^2 * y^(i+j) = x*y^i*(x*y^j) := by
    rw [sq, pow_add, mul_mul_mul_comm]
  have charge : 4*chargePins n F.card (i+j) =
      2*chargePins n F.card i * (2*chargePins n F.card j) := by
    unfold chargePins
    rw [← split, show (2:ℝ)^2 = 4 by norm_num]
  rw [pow_add ((n:ℝ)^(2685/100000:ℝ)), charge, split (1/8192) ((F.card:ℝ)/(4096*n))] at fin
  let s := exp (4855/10000*volume S r)
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have hw : 0 ≤ (n:ℝ)^(2685/100000:ℝ) := by positivity
  refine random_damp_sq (p:=i+j) (q:=q) (μ:=μ)
    (U:=(2*(chargePins n F.card i)^2)*(2*(chargePins n F.card j)^2))
    (hi:=2*chargePins n F.card i * (2*chargePins n F.card j)) (s:=s*s)
    (c:=((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-(1886/10000:ℝ)*q))
    hb len (by positivity) (by positivity) (by unfold rate; positivity) fin ?_
  intro P
  let left := oneBatch13 (by omega) (by omega) hk1 small hm many enough rpt hs hw
    hi (cut i j P).1
  let right := oneBatch13 (by omega) (by omega) hk1 small hm many enough rpt hs hw
    hj (cut i j P).2
  let b := merge (P:=P) hb left right
  refine ⟨b,?_⟩
  intro u hu off norm
  let H := fun (t : A n × A n) (z : A n × b.Aux) =>
    Report.words (ball S r ×ˢ b.pool) (b.code t) (b.code t z)
  refine Babai.Alt.Reading.Arrow.posterior_bound13 (P:=P) (u:=u)
    hn hk small hr sep hi hj hq hm many hu norm off
    (Law.uniform (hb.product b.ready)) H (fun _ _ => Report.words_subset) ?_ ?_
  · intro t z hz
    exact Fibre.words_ready (mem_image_of_mem (b.code t) hz)
  intro t ht
  exact (Fibre.batch_reciprocal b hb (v:=t) ht).trans (layer_reciprocal S r)

end Babai.Alt.Reading.Thirteen
end


noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.XIII
variable {n k p q : ℕ} {S : Finset (A n)} {F : Finset (Fin n)} {r : ℝ}

private lemma narrow_list (hn : Room n) (hk : 1 ≤ k) (hf : 0 < F.card)
    (hp : 1000*p ≤ 999*k) (hq : 146*k ≤ 1000*q) :
    ((n:ℝ)^(2685/100000:ℝ))^p *
      (4*chargePins n F.card p * (((F.card:ℝ)/n)^p * (n:ℝ)^(-(1886/10000:ℝ)*q))) ≤
      ((1/8192:ℝ)^2*((F.card:ℝ)/(4096*n))^p * rate n k (355/1000000))^2 := by
  have np := hn.pos
  have fp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr hf
  have kp : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
  have pc : 1000*(p:ℝ) ≤ 999*k := by exact_mod_cast hp
  have qc : 146*(k:ℝ) ≤ 1000*q := by exact_mod_cast hq
  have cap (z : ℝ) (hz : 0 < z) := Real.log_le_sub_one_of_pos hz
  have cost (z : ℝ) (hz : 0 < z) :=
    mul_le_mul_of_nonneg_left (cap z hz) (Nat.cast_nonneg (α:=ℝ) p)
  unfold chargePins rate
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_rpow np,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_div (by positivity) np.ne', log_mul (by norm_num) fp.ne',
      log_mul (by positivity) (by positivity), log_pow, log_div fp.ne' np.ne', log_rpow np,
      log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_div (by norm_num) (by norm_num), log_one,
      log_pow, log_div fp.ne' (by positivity), log_mul (by norm_num) np.ne',
      log_inv, log_rpow np]
  push_cast
  linarith only [kp,pc,cap 4 (by norm_num),cap 8192 (by norm_num),
    cost 2 (by norm_num),cost 4096 (by norm_num),
    mul_le_mul_of_nonneg_right pc hn.plus.le, mul_le_mul_of_nonneg_right qc hn.plus.le,
    mul_le_mul_of_nonneg_right hn.long (Nat.cast_nonneg (α:=ℝ) k)]

private lemma narrow_mask (hn : Room n) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card) : 4*k ≤ F.card := by
  have h : 4 ≤ log (n:ℝ)^10 :=
    (by norm_num : (4:ℝ) ≤ 2^10).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hn.L]) 10)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  exact (mul_le_mul h small (by positivity) (by positivity)).trans
    ((hn.power (by norm_num : (2:ℝ)/1000 + 1/10^12 ≤ 499/1000)).trans many)

private lemma narrow_repetitions :
    2*(⌈(252/10:ℝ)/(355/1000000)⌉₊:ℝ) ≤ 142000 := by
  have h : ⌈(252/10:ℝ)/(355/1000000)⌉₊ ≤ 71000 := Nat.ceil_le.mpr (by norm_num)
  have b : (⌈(252/10:ℝ)/(355/1000000)⌉₊:ℝ) ≤ 71000 := by exact_mod_cast h
  linarith only [b]

theorem narrow_upgrade (hn : Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hr : 0 ≤ r)
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (f : Forecast13 (ball S r) F (exp (4855/10000*volume S r))
      ((ball S r).card:ℝ) ((n:ℝ)^(2685/100000:ℝ)))
    (sep : Separated804 S (100*r)) (base : Level S r k) :
    Level S (142000*r) ⌊(1145/1000:ℝ)*k⌋₊ := by
  have kl := hn.start_low.trans hk
  have enough := narrow_mask hn small many
  have big : 4*k ≤ n := enough.trans (by simpa using card_le_univ F)
  let t := ⌊(1145/1000:ℝ)*k⌋₊
  have kt : k ≤ t := Nat.le_floor
    (le_mul_of_one_le_left (Nat.cast_nonneg k) (by norm_num : (1:ℝ) ≤ 1145/1000))
  have top : 1000*t ≤ 1145*k := by
    have b : (t:ℝ) ≤ (1145/1000:ℝ)*k := Nat.floor_le (by positivity)
    exact_mod_cast (show 1000*(t:ℝ) ≤ 1145*k by linarith only [b])
  obtain ⟨_,μ,hm⟩ := base
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  apply Level.radius _ (mul_le_mul_of_nonneg_right narrow_repetitions hr)
  apply narrow_layers hr kt (by omega) top
    (by norm_num : (0:ℝ) < 355/1000000) (by norm_num) μ (Law.uniform hb) hm
  intro l lo hi
  let q := (146*k+999)/1000
  let i := (l-q)/2
  let j := l-q-i
  have split : l = i+j+q := by unfold j i q; omega
  have left : 2*i ≤ k := by unfold i q; omega
  have right : 2*j ≤ k := by unfold j i q; omega
  have shortPrefix : 1000*(i+j) ≤ 999*k := by unfold q at split; omega
  have len : ∀ v ∈ ball S r, ∀ x ∈ ball S r, v*x ∈ ball S (2*r) :=
    fun _ hv _ hx => ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hv hx)
  rw [split]
  exact Babai.Alt.Reading.Thirteen.narrow_layer hn left right hk (q:=q) rfl
    small hr sep big enough many hb len hm f
    (narrow_list (F:=F) (q:=q) hn (by omega) (by omega) shortPrefix (by unfold q; omega))

end Diameter250.XIII


noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster
open Diameter250.XIII

def NarrowPromotion (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    Level S ((n:ℝ)^(18147/10000:ℝ)) (start n) →
    ∀ {r : ℝ} {k : ℕ}, (n:ℝ)^(2001/1000:ℝ)*(n:ℝ)^(18147/10000:ℝ) ≤ r →
      start n ≤ k → Level S r k → Separated804 S (14*stage r 219) →
      volume S r < (n:ℝ)^(199/100000:ℝ) → Calm S r →
      Level S (142000*r) ⌊(1145/1000:ℝ)*k⌋₊


theorem narrow_promote : ∀ᶠ n : ℕ in atTop, NarrowPromotion n := by
  filter_upwards [eventually_room, eventually_log (exp (10^8)), eventually_log ((2:ℝ)^30000)]
    with n hn en large
  intro S _ initial r k paid hk lev sep small slow
  have hR : 0 ≤ (n:ℝ)^(18147/10000:ℝ) := (rpow_pos_of_pos hn.pos _).le
  have hr : 0 ≤ r := (mul_nonneg (rpow_pos_of_pos hn.pos _).le hR).trans paid
  have tight : Tight S (14*stage r 219) := sep
  have nearby : Tight S (100*r) := tight.mono (stage_local hr)
  have sk : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ) :=
    (lev.size.trans small.le).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  obtain ⟨u,b,m,hu,g,f,pw⟩ := short_family hn hR initial
  -- The tests use u, while the list estimate uses the balanced power u^b.
  have powers : ShortPowers S r u (n^2) := by
    intro a _ ha
    have cap := ha.trans (Cover.sq_le_cap (by have := hn.size; omega))
    rw [Cover.capN, Nat.le_floor_iff (by positivity)] at cap
    exact ball_mono ((mul_le_mul_of_nonneg_right cap hR).trans paid) (mem_ball_pow hR hu)
  obtain ⟨d,peak,many⟩ := peak13 hn u
  have base := lev.restrict hk
  obtain ⟨fc⟩ := forecast_fast hn hr base.size (stage_record hr slow) peak many powers
    (fun D => long_list g f hn en hr (pw.mono paid) base tight slow D peak.pos peak.top)
    (divisor13 large peak.pos peak.top)
  exact narrow_upgrade hn hk sk hr many fc nearby lev


end Diameter250.Faster
