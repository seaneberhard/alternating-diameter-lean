import EdgeChoice
import EdgeList
import EdgeRead
import FineForecast

import SoftAmplify
import FinePosterior
import SoftBatch

/-! Only the original masks use the stronger opening level. The new
law used to test the next layer has relative error n^(-k). -/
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
theorem fine_layer (hn : Room n) (hi : 2*i ≤ k) (hj : 2*j ≤ k)
    (hk : start n ≤ k) (hq : q = (146*k+999)/1000)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r))
    (big : 4*k ≤ n) (enough : 4*k ≤ F.card)
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hb : (ball S r).Nonempty)
    (len : ∀ v ∈ ball S r, ∀ x ∈ ball S r, v*x ∈ D')
    (hm : μ.Mixes (Tuples n k) (softError n k))
    (rpt : Forecast13 (ball S r) F (exp (4855/10000*volume S r)) ((ball S r).card:ℝ)
      ((n:ℝ)^(26601/1000000:ℝ)))
    (fin : ((n:ℝ)^(26601/1000000:ℝ))^(i+j) * (4*chargePins n F.card (i+j) *
        (((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1895/10000:ℝ)*q))) ≤
      ((1/8192:ℝ)^2*((F.card:ℝ)/(4096*n))^(i+j) * rate n k (545/1000000))^2) :
    OnLayer (μ.product (Law.uniform hb) len) (i+j+q) (rate n k (545/1000000)) := by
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
  rw [pow_add ((n:ℝ)^(26601/1000000:ℝ)), charge, split (1/8192) ((F.card:ℝ)/(4096*n))] at fin
  let s := exp (4855/10000*volume S r)
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have hw : 0 ≤ (n:ℝ)^(26601/1000000:ℝ) := by positivity
  refine random_damp_sq (p:=i+j) (q:=q) (μ:=μ)
    (U:=(2*(chargePins n F.card i)^2)*(2*(chargePins n F.card j)^2))
    (hi:=2*chargePins n F.card i * (2*chargePins n F.card j)) (s:=s*s)
    (c:=((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-(1895/10000:ℝ)*q))
    hb len (by positivity) (by positivity) (by unfold rate; positivity) fin ?_
  intro P
  let left := oneBatchSoft (by omega) (by omega) hk1 small hm many enough rpt hs hw
    hi (cut i j P).1
  let right := oneBatchSoft (by omega) (by omega) hk1 small hm many enough rpt hs hw
    hj (cut i j P).2
  let b := merge (P:=P) hb left right
  refine ⟨b,?_⟩
  intro u hu off norm
  let H := fun (t : A n × A n) (z : A n × b.Aux) =>
    Report.words (ball S r ×ˢ b.pool) (b.code t) (b.code t z)
  refine Babai.Alt.Reading.Arrow.posterior_fine (P:=P) (u:=u)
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

private lemma fine_list (hn : Room n) (hk : 1 ≤ k) (hf : 0 < F.card)
    (hp : 1000*p ≤ 999*k) (hq : 146*k ≤ 1000*q) :
    ((n:ℝ)^(26601/1000000:ℝ))^p *
      (4*chargePins n F.card p * (((F.card:ℝ)/n)^p * (n:ℝ)^(-(1895/10000:ℝ)*q))) ≤
      ((1/8192:ℝ)^2*((F.card:ℝ)/(4096*n))^p * rate n k (545/1000000))^2 := by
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

private lemma fine_mask (hn : Room n) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card) : 4*k ≤ F.card := by
  have h : 4 ≤ log (n:ℝ)^10 :=
    (by norm_num : (4:ℝ) ≤ 2^10).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hn.L]) 10)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  exact (mul_le_mul h small (by positivity) (by positivity)).trans
    ((hn.power (by norm_num : (2:ℝ)/1000 + 1/10^12 ≤ 499/1000)).trans many)

private lemma fine_repetitions :
    2*(⌈(458/100:ℝ)/(545/1000000)⌉₊:ℝ) ≤ 17000 := by
  have h : ⌈(458/100:ℝ)/(545/1000000)⌉₊ ≤ 8404 := Nat.ceil_le.mpr (by norm_num)
  have b : (⌈(458/100:ℝ)/(545/1000000)⌉₊:ℝ) ≤ 8404 := by exact_mod_cast h
  linarith only [b]

theorem fine_upgrade (hn : Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hr : 0 ≤ r)
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (f : Forecast13 (ball S r) F (exp (4855/10000*volume S r))
      ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ)))
    (sep : Separated804 S (100*r)) (base : SoftLevel S r k) :
    SoftLevel S (17000*r) ⌊(1145/1000:ℝ)*k⌋₊ := by
  have kl := hn.start_low.trans hk
  have enough := fine_mask hn small many
  have big : 4*k ≤ n := enough.trans (by simpa using card_le_univ F)
  let t := ⌊(1145/1000:ℝ)*k⌋₊
  have kt : k ≤ t := Nat.le_floor
    (le_mul_of_one_le_left (Nat.cast_nonneg k) (by norm_num : (1:ℝ) ≤ 1145/1000))
  have top : 1000*t ≤ 1145*k := by
    have b : (t:ℝ) ≤ (1145/1000:ℝ)*k := Nat.floor_le (by positivity)
    exact_mod_cast (show 1000*(t:ℝ) ≤ 1145*k by linarith only [b])
  obtain ⟨_,μ,hm⟩ := base
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  apply SoftLevel.radius _ (mul_le_mul_of_nonneg_right fine_repetitions hr)
  apply soft_layers hr kt (by omega) top
    (by norm_num : (0:ℝ) < 545/1000000) (by norm_num) μ (Law.uniform hb) hm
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
  exact Babai.Alt.Reading.Thirteen.fine_layer hn left right hk (q:=q) rfl
    small hr sep big enough many hb len hm f
    (fine_list (F:=F) (q:=q) hn (by omega) (by omega) shortPrefix (by unfold q; omega))

end Diameter250.XIII
end

noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster.Independent.FinePromotion
open Diameter250.XIII EdgeSetup

def Promotes (n : ℕ) (R : ℝ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    OrderPromotion.Witness S R →
    ∀ {r : ℝ} {k : ℕ}, (n:ℝ)^(161/100:ℝ)*R ≤ r →
      start n ≤ k → Level S r (start n) → SoftLevel S r k → Separated804 S (14*stage r 219) →
      volume S r < (n:ℝ)^(2/1000:ℝ) → Calm S r →
      SoftLevel S (17000*r) ⌊(1145/1000:ℝ)*k⌋₊

theorem promote : ∀ᶠ n : ℕ in atTop, ∀ {R : ℝ}, 0 ≤ R → Promotes n R := by
  filter_upwards [eventually_room, EdgeChoice.choices, eventually_log ((2:ℝ)^30000)]
    with n hn en large
  intro R hR S _ initial r k paid hk base lev sep small slow
  have hr : 0 ≤ r := (mul_nonneg (rpow_pos_of_pos hn.pos _).le hR).trans paid
  have tight : Tight S (14*stage r 219) := sep
  have nearby : Tight S (100*r) := tight.mono (stage_local hr)
  have sk : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ) :=
    lev.size.trans small.le
  obtain ⟨u,b,m,hu,g,f,pw,mm,upper⟩ := EdgeWitness.short_family hn hR initial paid
    (nearby.mono (by linarith only [hr]))
  have h : Data n m := ⟨hn,f.root_le,mm⟩
  have ch : ∀ {μ : Babai.Law (ball S r)}, Mask μ → EdgeList.Certificate μ (u^b) m := by
    intro μ law
    rcases en g f h le_rfl with ⟨good,heavy⟩ | ⟨good,heavy⟩
    · refine ⟨_,lightCap n m (span n m true),thresholdCount n m true,good,?_⟩
      intro U c d v x hc ha hb hv hx
      have less : cost n ≤ charge n :=
        rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
      have prob := one_div_le_one_div_of_le (cost_pos hn) less
      rw [one_div,one_div] at prob
      exact prob.trans ((h.draw law).decode f hc ha hb hv heavy hx)
    refine ⟨_,width n m,fullQ (u^b) m,good,?_⟩
    intro U c d v x hc ha hb hv hx
    exact EdgeRead.decode h law f hc ha hb hv heavy hx
  let N := ⌊(n:ℝ)^(161/100:ℝ)⌋₊
  have np : 0 < N := Nat.floor_pos.mpr (one_le_rpow hn.one.le (by norm_num))
  have powers : ShortPowers S r u N := by
    intro a _ ha
    have cost := (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(161/100:ℝ))).mp ha
    exact ball_mono ((mul_le_mul_of_nonneg_right cost hR).trans paid) (mem_ball_pow hR hu)
  obtain ⟨d,peak,many⟩ := peak13 hn u
  obtain ⟨fc⟩ := FineForecast.forecast_fine hn hr base.size (stage_record hr slow) peak many powers
    np (TrimPalette.lcm_bound g f hn mm)
    (fun D => EdgeList.long_list f hn upper ch hr pw base tight slow D peak.pos peak.top)
    (divisor13 large peak.pos peak.top)
  exact fine_upgrade hn hk sk hr many fc nearby lev

end Diameter250.Faster.Independent.FinePromotion
end
