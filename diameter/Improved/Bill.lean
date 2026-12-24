import Improved.Tax
import Improved.SparseBill
import Improved.DenseBill

/-!
# Buying the two records at one radius

The two families of large fibres have different lower bounds. Each
has its own tail estimate. Neither estimate is imposed on the other
family.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}

open Decoder
variable {S B : Finset (A n)} {r : ℝ} {F : Finset (Fin n)} {μ : Law B}
  {V : A n} {K N t j : ℕ}


def cutoffSize (S : Finset (A n)) (r θ : ℝ) := exp ((1-θ)*volume S r)

def Fuel (S : Finset (A n)) (r : ℝ) (k : ℕ) (z : ScalePoint) : Prop :=
  6000*k*log (n:ℝ) ≤ volume S r ∧
  volume S (18*r)-volume S r ≤ z.x/30400*volume S r

variable {phase : ScalePoint}

lemma exact_bill (hn : Large n) (pk : p ≤ k) (f : Fuel S r k phase) :
    (n:ℝ)^p * cutoffSize S r thinDebit ≤ (ball S r).card * ((n:ℝ)^k)⁻¹ := by
  have b : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  have n0 := hn.pos
  rw [←log_le_log_iff (by unfold cutoffSize;positivity) (by positivity),
    log_mul (by positivity) (by unfold cutoffSize;positivity),log_mul b.ne' (by positivity),
    log_inv,log_pow,log_pow,cutoffSize,log_exp]
  change (p:ℝ)*log n + (1-thinDebit)*volume S r ≤ volume S r + -((k:ℝ)*log n)
  unfold thinDebit
  linarith only [f.1,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pk) hn.plus.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le]

lemma funded (hn : Large n) (hr : 0 ≤ r) (hk : 32768 ≤ k) (fuel : Fuel S r k phase) :
    WellFunded S r k (stride phase) wideDebit := by
  have u := le_mul_of_one_le_left hn.plus.le (Nat.one_le_cast (α:=ℝ) |>.mpr (by omega : 1 ≤ k))
  have z : 1 ≤ (k:ℝ)*log n/1000 := by linarith only [hn.L,u]
  have v := volume_nonneg S r
  have l0 := mul_nonneg phase.lo v
  have l1 := mul_le_of_le_one_left v phase.hi
  refine ⟨by norm_num [samples],by omega,by unfold widthRate stride;linarith only [phase.lo],by linarith only [hn.L],
    sub_nonneg.mpr (volume_le (ball_mono (by linarith))),?_,?_⟩
  · norm_num [samples,wideDebit]
    have hk' : 32768 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith only [fuel.1,fuel.2,l1,u,z,mul_le_mul_of_nonneg_right hk' hn.plus.le,hn.plus]
  norm_num [samples,widthRate,stride,wideDebit]
  linarith only [fuel.1,fuel.2,l1,l0,z]

def TailsFor (S : Finset (A n)) (r : ℝ) (q : ℕ) (θ : ℝ) (lo hi : ℕ) (ρ ε : ℝ) :=
  ∀ J ⊆ ball S r, cutoffSize S r θ ≤ (J.card:ℝ) → ∀ hj : J.Nonempty,
    ∀ h, lo ≤ h → h ≤ hi → h ≤ 2*q → (Law.uniform hj).Tail (Tuples n h)
      (threshold n h ρ) (decay n h ε)

variable (cfg : WideSetup n k q (stride phase))
include cfg

lemma suffix_tails {m z : ℕ} {θ ρ ε : ℝ}
    (ladder : Tails.Ladder m (9/10*(θ+3/10000)) ρ ε) (thin : thinDebit ≤ θ)
    (hn : Large n) (hr : 0 ≤ r) (sep : Tight S (36*r))
    (law : Level S r k) (fuel : Fuel S r k phase) :
    TailsFor S r q θ q z ρ ε := by
  have a := cfg.pos
  have b := cfg.lo
  have d := length_pos cfg
  have e := cfg.large
  obtain ⟨hk,μ,hm⟩ := law
  have mix := (Babai.Alt.marginal hm hk (show 2 ≤ k by omega)).weaken (half_precision hk a)
  have v := volume_nonneg S r
  have i : volume S (4*r) ≤ volume S (18*r) := volume_le (ball_mono (by linarith))
  have g : volume S (4*r) ≤ (1+1/10000)*volume S r := by
    linarith only [i,fuel.2,v,mul_le_of_le_one_left v phase.hi]
  intro J sub big hj h lo bound hi
  have l : (h:ℝ)*log n ≤ volume S r/10000 := by
    have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le
    have u : 2*(h:ℝ) ≤ k := by exact_mod_cast (by omega : 2*h ≤ k)
    linarith only [fuel.1,mul_le_mul_of_nonneg_right u hn.plus.le,nn]
  exact ladder.rapid hn hr (sep.mono (by linarith)) mix ((by norm_num [thinDebit] :
    0 ≤ thinDebit).trans thin) g (by omega) (by omega) l sub hj big

lemma together (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick) (hn : Large n) (hr : 0 ≤ r)
    (sep : Tight S (36*r)) (law : Level S r k) (fuel : Fuel S r k phase)
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (wide : 512*k ≤ F.card)
    (rpt : PartialForecast (ball S r) F ((n:ℝ)^(-40*((stride phase)*q)))
      (cutoffSize S r wideDebit) ((n:ℝ)^(listRate (stride phase))))
    (pk : p ≤ k) (top : (p:ℝ)+q ≤ k+(advance phase)*q)
    {μ : Law (ball S r)} (mix : μ.Mixes (Tuples n k) (precision n k)) :
    TwoPieces μ ⟨1,one_ball _ _⟩ p q (rate n k dampen / 4) := by
  have inside : Scope μ p k := ⟨cfg.hk,cfg.large,pk,cfg.pos,mix⟩
  have hp := hn.pos
  have bill := single_bill cfg tiny pk top
  have room := cfg.lo
  have fit := budgets cfg tiny
  have paid : 0 ≤ rate n k dampen/4 := by unfold rate;positivity
  refine ⟨⟨_,split_pos cfg.one q (splitCut phase),?_⟩⟩
  intro P u hu norm
  constructor
  · intro h
    apply exact_saving inside hu norm (min_le_left _ (k-q)) (by omega)
      (split_pos cfg.one q (thinCut phase)) (h.trans fit.1) (threshold_nn _ _ _) (decay_nn _ _ _)
      (show 0 < cutoffSize S r thinDebit from exp_pos _) (by positivity) paid
      (exact_bill hn pk fuel) bill
    intro T sub big ht
    exact suffix_tails (z:=q) cfg (thin_ladder phase) le_rfl hn hr sep law fuel T sub big ht q le_rfl
      (by omega) (by omega)
  intro h
  have t := final_list_one cfg
  have short : 100*p ≤ 301*q := by
    have b : 1000*k ≤ 4001*q := by have := cfg.hi;have := cfg.bottom;omega
    have c : 1000*(k:ℝ) ≤ 4001*q := by exact_mod_cast b
    unfold advance at top
    exact_mod_cast (show 100*(p:ℝ) ≤ 301*q by linarith only [(phase.product q).1,top,c,Nat.cast_nonneg (α:=ℝ) q])
  have w := wide_list_width cfg short
  have pos : 0 < (F.card:ℝ) := (rpow_pos_of_pos hp _).trans_le hf
  have b := chargePins_nn n F.card p
  have m := wide_layer_price cfg pk F.card le_rfl w
  have e := m.trans (mul_le_mul_of_nonneg_left (rate_budget cfg) (nn _ b _))
  apply list_saving inside hu norm (M:=splitAt n q (wideCut phase)) (fun y => (h y).trans fit.2)
    (show 0 < cutoffSize S r wideDebit from exp_pos _) (by positivity) paid (zero_le_one.trans t)
    (Nat.cast_pos.mp pos) (by omega) (cfg.excess pk) rpt (nn _ b _) (nn _ b _)
    (square_price cfg tiny F.card p) e
  intro T sub big ht
  apply dense_matrix cfg tiny top hf
  intro j lo hi
  exact suffix_tails cfg wide_ladder (by norm_num [thinDebit,wideDebit])
    hn hr sep law fuel
    T sub big ht j lo hi hi

end Diameter250.Split
