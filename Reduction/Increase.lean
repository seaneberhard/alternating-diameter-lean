import Reduction.Tails

noncomputable section -- Babai.PrefixPrice
/-! Lower success and upper membership estimates for a whole tuple.
The two estimates use the same power of the density of F. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

namespace Forecast
open Rates
variable {x : ℝ} (r : Forecast B F s H w)

private lemma compare_price (hn : 1 ≤ n) (hp : 4*8^p ≤ (n:ℝ)^x) :
    cost n (chargePins n F.card p) (-x) ≤
      (1/2:ℝ)*((F.card:ℝ)/(4*n))^p * (1/2) := by
  have gt : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [cost,rpow_neg gt.le]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hp)
    (chargePins_nn _ _ _)).trans_eq ?_
  have e : (2*(F.card:ℝ)/n) = (F.card/(4*(n:ℝ))) * 8 := by ring
  rw [chargePins,e,mul_pow]
  field_simp
  ring

lemma lower (P : Tuples n p) (hn : 1 ≤ n) (hp : 4*8^p ≤ (n:ℝ)^x) (lf : 4*p ≤ F.card)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) (v : A n) :
    cost n (chargePins n F.card p) (-x) ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(4*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 2*(r.good d).card) : a ≤ t d := by
    have g := pin_lower hn (v⁻¹ • P) (r.good d) (by omega) hm he
    refine le_trans ?_ g
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    have eq : (F.card:ℝ) ≤ 2*(r.good d).card := by exact_mod_cast hd
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right eq (Nat.cast_nonneg (α:=ℝ) n)])
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine (compare_price hn hp).trans
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))

include r in
theorem predicts (P : Tuples n p) (hn : 1 ≤ n) (hp : 4*8^p ≤ (n:ℝ)^x)
    (lf : 4*p ≤ F.card) (lp : 2*p ≤ n)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) :
    Predicts μ P (fun V => pin P (movedSet V F))
      (cost n (chargePins n F.card p) (-x)) (2*chargePins n F.card p) s (w^p) H := by
  refine ⟨r.Aux,r.Symbol,r.pool,r.ready,(fun V => r.ok V P),r.code,
    fun v _ => r.lower P hn hp lf hm he v,?_,?_,fun _ hv => r.reports P hv⟩
  · intro V _
    have e := pin_upper hn lp P (movedSet V F) hm (by linarith)
    rwa [moved_card] at e
  intro V _ v _ d hd ok
  exact (moved_pin V v F P).mpr fun j => r.sub d hd (ok j)

end Forecast
end Babai.Alt
end

noncomputable section -- Babai.Jump
/-! A law at k, two tail bounds on sufficiently large subsets and a single
list prediction scheme yield a higher tuple level at constant radius cost. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

open Rates Vtlean.NonVN
variable {η γ δ σ r : ℝ} {S : Finset (A n)} {t : ℕ}

def TailFamily (B : Finset (A n)) (q : ℕ) (H γ δ σ : ℝ) :=
  ∀ C ⊆ B, H ≤ (C.card:ℝ) → ∀ hc : C.Nonempty, Tails (Law.uniform hc) q γ δ σ

lemma half_precision (hk : k+2 ≤ n) (pos : 1 ≤ k) : precision n k ≤ 1/2 := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have e : (2:ℝ) ≤ (n:ℝ)^(10*k) :=
    hn.trans (le_self_pow₀ (by linarith) (by omega))
  rw [precision,one_div]
  exact inv_anti₀ (by norm_num) e

theorem forecast_layer (cfg : Setup n k q η γ δ σ) (pk : p ≤ k)
    (hp : (p:ℝ)+q ≤ k+η*q) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (lf : 4*k ≤ F.card)
    (hh : 0 < H) (hw : 0 ≤ w) (l : w^p ≤ (n:ℝ)^(η*q))
    (price : s ≤ (n:ℝ)^(-40*(η*q))) (rpt : Forecast B F s H w)
    (tails : TailFamily B q H γ δ σ) :
    LayerData μ p q (rate n k η) := by
  intro P
  have hn := cfg.one
  have hf' : 0 < (F.card:ℝ) := (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).trans_le hf
  have cost_pos : 0 < Rates.cost n (chargePins n F.card p) (-(η*q)) := by
    unfold Rates.cost chargePins
    positivity
  have pred := rpt.predicts P hn (cfg.excess pk) (by omega) (by linarith only [cfg.large,pk])
    (marginal hm cfg.hk pk) (half_precision cfg.hk cfg.pos)
  refine ⟨_,_,_,_,_,_,_,cost_pos,nn n (chargePins_nn n F.card p) _,pow_nonneg hw _,hh.le,
    layer_price cfg pk F.card price l,pred,?_⟩
  intro u hu off V _ C sub big
  have hc : C.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  have g : (n:ℝ)^(47/100:ℝ) ≤ (movedSet V F).card := by rw [moved_card];exact hf
  have out := conditional_covariance cfg pk hp hm hu off g hc (tails C sub big hc)
  rwa [moved_card] at out

theorem tuple_jump (cfg : Setup n k q η γ δ σ)
    (hr : 0 ≤ r) (kt : k ≤ t) (top : (t:ℝ) ≤ k + η*q)
    (level : Level S r k) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (lf : 4*k ≤ F.card)
    (hh : 0 < H) (hw : 1 ≤ w) (l : w^k ≤ (n:ℝ)^(η*q))
    (price : s ≤ (n:ℝ)^(-40*(η*q))) (rpt : Forecast (ball S r) F s H w)
    (tails : TailFamily (ball S r) q H γ δ σ) :
    Level S (2*(⌈44/η⌉₊:ℝ)*r) t := by
  have le : η ≤ 1 := by linarith only [cfg.base]
  have tq : t ≤ k+q := by
    have e := top.trans (add_le_add_right
      (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) q) le) _)
    exact_mod_cast e
  have lq := cfg.lo
  have hq := cfg.hi
  have lg := cfg.large
  have kp := cfg.pos
  obtain ⟨_,μ,hm⟩ := level
  refine promotion hr kt (by omega) (by omega) cfg.ep (by linarith) μ hm ?_
  intro j hj tj
  let p := j-q
  have eq : j = p+q := by unfold p;omega
  have pk : p ≤ k := by omega
  have hi : (p:ℝ)+q ≤ k+η*q := by
    rw [← Nat.cast_add,← eq]
    exact (Nat.cast_le.mpr tj).trans top
  exact ⟨p,q,eq,forecast_layer cfg pk hi hm hf lf hh (zero_le_one.trans hw)
    ((pow_le_pow_right₀ hw pk).trans l) price rpt tails⟩

end Babai.Alt
end

noncomputable section -- Babai.TailFamily
/-! The tail-family hypothesis in tuple_jump follows from separation,
the small volume increment and the current tuple law. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

variable {S : Finset (A n)} {V Y Z : ArrayG n (m+1)}

variable {η γ : ℝ}

lemma large_room (cfg : Setup n k q η γ (tailRate (2/100)) (tailRate γ))
    (h : 100*η ≤ tailRate ρ) : 4 ≤ (n:ℝ)^(saving ρ * ρ/2) := by
  have h1 : (1:ℝ) ≤ k := Nat.one_le_cast.mpr cfg.pos
  have hn : (1:ℝ) ≤ n := Nat.one_le_cast.mpr cfg.one
  unfold tailRate exponent at h
  exact (le_trans (by linarith : (4:ℝ) ≤ 8*k) cfg.room).trans
    (rpow_le_rpow_of_exponent_le hn (by linarith [cfg.ep]))

theorem all_tails (cfg : Setup n k q η γ (tailRate (2/100)) (tailRate γ))
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (ht : 0 ≤ θ) (t₁ : θ ≤ saving (2/100)) (t₂ : θ ≤ saving γ)
    (hR : 0 ≤ r) (sep : Separated S (4*r)) (level : Level S r k)
    (g : volume S (4*r) ≤ (1+θ)*volume S r)
    (l : (2:ℝ)*q*log n ≤ θ*volume S r) :
    TailFamily (ball S r) q (exp ((1-θ)*volume S r)) γ (tailRate (2/100)) (tailRate γ) := by
  have a := cfg.pos
  have b := cfg.lo
  have c := cfg.hi
  have h := cfg.large
  have hn : 4 ≤ n := by omega
  have hq : 1 ≤ q := by omega
  obtain ⟨hk,μ,hm⟩ := level
  have mix := (marginal hm hk (show 2 ≤ k by omega)).weaken (half_precision hk a)
  have nl : 0 ≤ log (n:ℝ) := log_nonneg (Nat.one_le_cast.mpr cfg.one)
  have price (j : ℕ) (hj : j ≤ 2*q) : (j:ℝ)*log n ≤ θ*volume S r :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ 2*q) nl) l
  intro C sub big hc
  refine ⟨separated_tail hn hR sep mix hγ hγ' (large_room cfg cfg.sparse) ht t₂ g hq
    (by omega) (price _ (by omega)) sub hc big,?_⟩
  intro j jq hj
  exact separated_tail hn hR sep mix (by norm_num : (0:ℝ) < 2/100) (by norm_num)
    (large_room cfg (by linarith [cfg.dense])) ht t₁ g (hq.trans jq) (by omega)
    (price _ hj) sub hc big

end Tails
end Babai.Alt
end

noncomputable section -- Babai.Repetitions
/-! Common numerical parameter for the power test and the harmonic estimate. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

def times (ω : ℝ) := ⌈2/ω⌉₊

lemma times_pos (h : 0 < ω) : 1 ≤ times ω := Nat.ceil_pos.mpr (by positivity)

lemma repeated (hn : 1 ≤ n) (hw : 0 < ω) (big : 4 ≤ (n:ℝ)^ω) :
    (n:ℝ) * (2 / (n:ℝ)^ω)^times ω ≤ 1 := by
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have p : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have e : 2 / (n:ℝ)^ω ≤ (n:ℝ)^(-(ω/2)) := by
    rw [div_le_iff₀ (by positivity),← rpow_add p,show -(ω/2)+ω = ω/2 by ring]
    apply le_of_sq_le_sq _ (by positivity)
    rw [← rpow_mul_natCast p.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num)]
    exact le_trans (by norm_num) big
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e (times ω)) p.le).trans ?_
  rw [← rpow_mul_natCast p.le]
  have a : 2 ≤ (times ω:ℝ) * ω := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  calc
    _ = (n:ℝ)^(1 + -(ω/2)*times ω) := by rw [rpow_add p,rpow_one]
    _ ≤ (n:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le hn' (by linarith)
    _ = 1 := rpow_zero _

open Rates
variable {δ σ : ℝ}

lemma size_room (cfg : Setup n k q η γ δ σ) (hk : start n ≤ k)
    (hl : 1 ≤ log (n:ℝ)) :
    4 ≤ (n:ℝ)^(η/40) ∧ 1 + log (n:ℝ) ≤ (n:ℝ)^(η/40) := by
  have a : log (n:ℝ) ≤ k := (le_self_pow₀ (n:=4) hl (by decide)).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
  exact ⟨le_trans (by linarith) cfg.room,le_trans (by linarith) cfg.room⟩

lemma list_width (cfg : Setup n k q η γ δ σ) :
    (((n:ℝ)^(η/40))^8)^k ≤ (n:ℝ)^(η*q) := by
  rw [← pow_mul,← rpow_mul_natCast (Nat.cast_nonneg n)]
  push_cast
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one) (by
    linarith only [mul_le_mul_of_nonneg_left
      (show (k:ℝ) ≤ 5*q by exact_mod_cast cfg.hi) cfg.ep.le])

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.RichForecast
/-! Discharge the entire list-prediction hypothesis of tuple_jump under
the local volume and common-power assumptions. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}

abbrev Funded (S : Finset (A n)) (r : ℝ) (k : ℕ) (η θ : ℝ) :=
  Funds (times (η/40)) k (η/40) (θ*volume S r)
    (volume S (36*r) - volume S r) (log n)

theorem rich_forecast (cfg : Setup n k q η γ δ σ) (hk : start n ≤ k)
    (hK : 2 ≤ K) (hr : 0 ≤ r) (rich : Rich S r K g N)
    (h : Funded S r k η θ) (p : Peak g d) :
    Nonempty (Forecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) (((n:ℝ)^(η/40))^8)) := by
  obtain ⟨hw,room⟩ := size_room cfg hk h.scale
  have a := cfg.lo
  have b := h.len
  have powers : ShortPowers S r g (n^2) :=
    fun i hi e => rich.powers i hi (e.trans (Nat.pow_le_pow_right cfg.one hK))
  have v : volume S (4*r) ≤ volume S (36*r) := volume_le (ball_mono (by linarith))
  let M := times (η/40)
  let U := trainLen M (θ*volume S r) (log n)
  refine make_forecast (u:=U) (m:=M) (t:=1/(8*(M:ℝ))) (J:=2*exp
    (2*(volume S (36*r) - volume S r))) ⟨1,one_ball _ _⟩ p hr powers hw room
    (Nat.succ_pos _) b (by positivity) (fun D => rich.images D p.pos p.top) ?_
    (repeated cfg.one h.rate hw) ?_ ?_
  · rw [log_mul (by norm_num) (by positivity),log_exp,log_rpow (Nat.cast_pos.mpr cfg.one)]
    exact le_trans (add_le_add_left log_two_le _) h.accurate
  · have pm : 0 < (M:ℝ) := Nat.cast_pos.mpr b
    exact le_of_eq (by field_simp)
  refine le_trans ?_ (h.affordable (q:=q) (by omega) (η:=η) (by linarith [cfg.base]))
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (sub_le_sub_right v _) _) (Nat.cast_nonneg M)) _

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.LocalJump
/-! The two conditions of tuple_jump now follow from Rich, with numerical
constraints only. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}

structure Limits (η γ θ : ℝ) : Prop where
  gp : 0 < γ
  gs : γ ≤ 1
  tp : 0 < θ
  td : θ ≤ saving (2/100)
  ts : θ ≤ saving γ
  ep : 0 < η
  base : 100*η ≤ 35/100
  spike : 100*η ≤ γ
  dense : 100*η ≤ tailRate (2/100)-4*γ
  sparse : 100*η ≤ tailRate γ

theorem local_jump (lim : Limits η γ θ)
    (cfg : Setup n k q η γ (tailRate (2/100)) (tailRate γ)) (hk : start n ≤ k)
    (hK : 2 ≤ K) (hr : 0 ≤ r) (rich : Rich S r K g N)
    (h : Funded S r k η θ) (level : Level S r k) (kj : k ≤ j)
    (top : (j:ℝ) ≤ k + η*q) :
    Level S (2*(⌈44/η⌉₊:ℝ)*r) j := by
  obtain ⟨d,p⟩ := peak_exists g cfg.one
  obtain ⟨f⟩ := rich_forecast cfg hk hK hr rich h p
  have hn := Nat.one_le_cast (α:=ℝ) |>.mpr cfg.one
  have near : (n:ℝ)^(η/40) ≤ (n:ℝ)^(6/100:ℝ) :=
    rpow_le_rpow_of_exponent_le hn (by linarith [lim.base])
  have hf := p.many (size_room cfg hk h.scale).2 near
  have four : (4:ℝ)*k ≤ (colour g d).card := calc
    _ ≤ 8*(k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    _ ≤ _ := cfg.room.trans (near.trans ((rpow_le_rpow_of_exponent_le hn
      (by norm_num : (6/100:ℝ) ≤ 47/100)).trans hf))
  refine tuple_jump cfg hr kj top level hf (by exact_mod_cast four) (exp_pos _)
    (one_le_pow₀ (le_trans (by norm_num) (size_room cfg hk h.scale).1)) (list_width cfg)
    le_rfl f ?_
  have a := cfg.lo
  have v : volume S (4*r) ≤ volume S (36*r) := volume_le (ball_mono (by linarith))
  apply all_tails cfg lim.gp lim.gs lim.tp.le lim.td lim.ts hr
    (rich.separated.mono (by linarith)) level (by linarith [h.tail.1])
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*q ≤ k) : (2:ℝ)*q ≤ k)
    (zero_le_one.trans h.scale)).trans h.tail.2

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.SelectRates
/-! All constants are chosen independently of the level, word ball, degree,
and original generating set. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}

lemma limits_exist : ∃ η γ θ, Limits η γ θ := by
  let a := tailRate (2/100)
  let γ := min 1 (a/8)
  have ha : 0 < a := rate_pos (by norm_num)
  have hg : 0 < γ := by unfold γ;positivity
  have b : 0 < a-4*γ := by linarith only [ha,show γ ≤ a/8 from min_le_right _ _]
  let t := min (35/100) (min γ (min (a-4*γ) (tailRate γ)))
  have ht : 0 < t := lt_min (by norm_num) (lt_min hg (lt_min b (rate_pos hg)))
  refine ⟨t/100,γ,min (saving (2/100)) (saving γ),hg,min_le_left _ _,
    lt_min (saving_pos _) (saving_pos _),min_le_left _ _,min_le_right _ _,
    by positivity,?_,?_,?_,?_⟩
  all_goals rw [mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0)]; first
    | exact min_le_left _ _
    | exact le_trans (min_le_right _ _) (min_le_left _ _)
    | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

def rateCost (η : ℝ) := 2000*(times (η/40):ℝ)^2

lemma cost_pos (h : 0 < η) : 0 < rateCost η := by
  have h' := times_pos (show 0 < η/40 by positivity)
  unfold rateCost
  positivity

structure Prices (p : Parameters) (η θ : ℝ) : Prop where
  c : p.c = (η/40)*θ / rateCost η
  C : rateCost η / ((η/40)*θ) ≤ p.C
  repeatCost : 2*(⌈44/η⌉₊:ℝ) ≤ p.C
  δ : p.δ = η/80
  ζ : p.ζ = η/5

lemma choose_prices (lim : Limits η γ θ) (a b : ℝ) :
    ∃ p : Parameters, p.setup = a ∧ p.finish = b ∧ Prices p η θ := by
  have e := lim.ep
  have t := lim.tp
  have x := cost_pos e
  let C := max 1 (max (rateCost η/((η/40)*θ)) (2*(⌈44/η⌉₊:ℝ)))
  let p : Parameters := ⟨C,(η/40)*θ/rateCost η,η/5,η/80,a,b,le_max_left _ _,
    by positivity,by positivity,by positivity,by linarith [lim.base]⟩
  exact ⟨p,rfl,rfl,rfl,le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),rfl,rfl⟩

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.PayJump
/-! Price the jump under the two local volume inequalities in the
radius recurrence. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}

variable {p : Parameters} (lim : Limits η γ θ) (cost : Prices p η θ)
include lim cost

lemma pay_jump (hr : 0 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ log (n:ℝ))
    (hE : p.C*k*log n ≤ volume S r)
    (hΔ : volume S (36*r) - volume S r ≤ p.c*volume S r) :
    Funded S r k η θ := by
  have hη := lim.ep
  have ht := lim.tp
  have a := cost_pos hη
  have b : 0 < η/40*θ := by positivity
  have e := (div_le_iff₀ b).mp cost.C
  have kcost := (mul_le_mul_of_nonneg_right e
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (zero_le_one.trans hl)))
  have v := mul_le_mul_of_nonneg_left hE b.le
  rw [cost.c,div_mul_eq_mul_div] at hΔ
  have w := (le_div_iff₀ a).mp hΔ
  refine ⟨times_pos (by positivity), hk, by positivity,by linarith only [lim.base],hl,
    sub_nonneg.mpr (volume_le (ball_mono (by linarith))),?_⟩
  unfold rateCost at kcost w
  linarith only [kcost,w,v]

lemma level_parameters (hn : 1 ≤ n) (hk : 16 ≤ k) (small : (k:ℝ) < (n:ℝ)^p.δ)
    (hkn : k+2 ≤ n) (height : 8 ≤ (n:ℝ)^p.δ) :
    Setup n k (k/4) η γ (tailRate (2/100)) (tailRate γ) := by
  have hn' := Nat.one_le_cast (α:=ℝ) |>.mpr hn
  have a : 8*(k:ℝ) ≤ (n:ℝ)^(η/40) := by
    apply (mul_le_mul height small.le (by positivity) (by positivity)).trans
    rw [← rpow_add (Nat.cast_pos.mpr hn),cost.δ,show η/80+η/80=η/40 by ring]
  have b : 2*k ≤ n := by
    have c := a.trans (rpow_le_rpow_of_exponent_le hn' (show η/40 ≤ 1 by linarith [lim.base]))
    rw [rpow_one] at c
    exact_mod_cast (by linarith : 2*(k:ℝ) ≤ n)
  exact ⟨hkn,b,by omega,by omega,by omega,lim.ep,a,lim.base,lim.spike,lim.dense,lim.sparse⟩

lemma next_upper (hk : 16 ≤ k) :
    (p.nextLevel k:ℝ) ≤ k + η*(↑(k/4:ℕ):ℝ) := by
  have a : (k:ℝ) ≤ 5*↑(k/4:ℕ) := by exact_mod_cast (by omega : k ≤ 5*(k/4))
  have hz := p.z0
  refine (Nat.floor_le (by positivity : 0 ≤ (1+p.ζ)*k)).trans ?_
  rw [cost.ζ]
  linarith [mul_le_mul_of_nonneg_left a lim.ep.le]

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.JumpRates
/-! Universal proportional level promotion. The same parameters work for
every generating set and for every law at each admissible level. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

variable {p : Parameters}

def Promotes (p : Parameters) : Prop :=
  ∀ {n k K N : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n},
    2 ≤ log (n:ℝ) → 8 ≤ (n:ℝ)^p.δ → 2 ≤ p.ζ*start n →
    2 ≤ K → 0 ≤ r → start n ≤ k → Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    Rich S r K g N → p.C*k*log n ≤ volume S r →
    volume S (36*r) - volume S r ≤ p.c*volume S r →
    Level S (p.C*r) (p.nextLevel k)

theorem promotes (lim : Limits η γ θ) (cost : Prices p η θ) : Promotes p := by
  intro n k K N S r g hL height rounding hK hr hk level small rich hE hΔ
  have h : 16 ≤ k := by
    have a : (2:ℝ)^4 ≤ (k:ℝ) := (pow_le_pow_left₀ (by norm_num) hL 4).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
    exact_mod_cast (by linarith : (16:ℝ) ≤ k)
  have hl := level.1
  have cfg := level_parameters lim cost (by omega) h small hl height
  have funds := pay_jump lim cost hr (by omega) (by linarith) hE hΔ
  have a := p.nextLevel_le (rounding.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) p.z0.le))
  exact (local_jump lim cfg hk hK hr rich funds level a (next_upper lim cost h)).radius
    (mul_le_mul_of_nonneg_right cost.repeatCost hr)

theorem promotion_exists (a b : ℝ) :
    ∃ p : Parameters, p.setup = a ∧ p.finish = b ∧ Promotes p := by
  obtain ⟨η,γ,θ,h⟩ := limits_exist
  obtain ⟨p,ha,hb,c⟩ := choose_prices h a b
  exact ⟨p,ha,hb,promotes h c⟩

lemma Promotes.costs (h : Promotes p) (a b : ℝ) :
    Promotes {p with setup := a, finish := b} := h

end Babai.Alt
end

noncomputable section -- Babai.Promotion
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n n₀ K k : ℕ} {S : Finset (A n)} {r R a b δ : ℝ} {p : Parameters}

structure Ready (p : Parameters) (K n : ℕ) : Prop where
  large : 36 ≤ n
  scale : 8*((K:ℝ)+10) ≤ log (n:ℝ)
  rounding : 2 ≤ p.ζ * start n
  height : 8 ≤ (n:ℝ)^p.δ

lemma ready_eventually (p : Parameters) (K : ℕ) : ∃ N, ∀ n ≥ N, Ready p K n := by
  let x := max (8*((K:ℝ)+10)) (max (2/p.ζ) (8/p.δ))
  refine ⟨max 36 ⌈exp x⌉₊,?_⟩
  intro n hn
  obtain ⟨h,h'⟩ := max_le_iff.mp hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : x ≤ log (n:ℝ) :=
    (Real.le_log_iff_exp_le hp).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr h'))
  obtain ⟨s,h⟩ := max_le_iff.mp hl
  obtain ⟨t,d⟩ := max_le_iff.mp h
  refine ⟨by omega,s,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ p.z0).mp (t.trans ((le_self_pow₀ (by linarith : 1 ≤ log (n:ℝ))
      (by decide : (4:ℕ) ≠ 0)).trans (Nat.le_ceil _)))
  rw [rpow_def_of_pos hp]
  exact le_trans (by linarith [(div_le_iff₀ p.d0).mp d]) (add_one_le_exp _)

end Babai.Alt
end

noncomputable section -- Babai.Ends
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n n₀ K k : ℕ} {S : Finset (A n)} {r R a b δ : ℝ} {p : Parameters}

def VolumeExit (δ b : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ r ≥ (1:ℝ), Level S r (start n) → (n:ℝ)^δ ≤ volume S r →
      diam S ≤ (n:ℝ)^b * r

def FixedExit (b : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ r ≥ (1:ℝ), Level S r (start n) → ¬Separated S r →
      diam S ≤ (n:ℝ)^b * r

end Babai.Alt
end

noncomputable section -- Babai.TwoInputs
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n n₀ : ℕ} {b : ℝ}

theorem eventually_large : ∃ N, ∀ n ≥ N, Large n := by
  refine ⟨max 10000 ⌈exp (10^20)⌉₊,fun n hn => ?_⟩
  obtain ⟨a,c⟩ := max_le_iff.mp hn
  exact ⟨a,(Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega : 0 < n))).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr c))⟩

theorem fixed_of_volume (v : VolumeExit (1/1000) b n₀) :
    ∃ N, FixedExit (max 40 (b+30)) N := by
  obtain ⟨N,h⟩ := eventually_large
  refine ⟨max N n₀,?_⟩
  intro n hn S hS r hr lev bad
  obtain ⟨u,z⟩ := max_le_iff.mp hn
  have a := h n u
  have p : 0 ≤ r := by linarith
  rcases fixed_volume a hS hr lev bad with d|g
  · refine d.trans (mul_le_mul_of_nonneg_right ?_ p)
    apply le_trans _ (rpow_le_rpow_of_exponent_le a.one.le (le_max_left _ _))
    norm_num
  have m : r ≤ (n:ℝ)^30*r := le_mul_of_one_le_left p (one_le_pow₀ a.one.le)
  apply (v n z S hS _ (hr.trans m) (lev.radius m) g).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p
  apply le_trans _ (rpow_le_rpow_of_exponent_le a.one.le (le_max_right _ _))
  rw [rpow_add a.pos]
  norm_num

end Babai.Alt
end
