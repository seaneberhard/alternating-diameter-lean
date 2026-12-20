import Quantitative.WideForecast
import Quantitative.Narrow

/-!
# Applying the optimized tests to a level increase

We use the original prediction and amplification results with the improved
covariance bound and keep the stronger fixed-point condition through the
construction of the window.
-/

open Real Finset Vtlean.NonVN
noncomputable section

namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

open Rates Tails
variable {N j : ℕ} {δ σ : ℝ}


structure Tuned (η γ θ δ σ : ℝ) : Prop where
  tp : 0 < θ
  ep : 0 < η
  base : 100*η ≤ 1/10
  spike : 4000*η ≤ γ
  dense : 600*η ≤ δ-41*γ/20
  sparse : 100*η ≤ σ
  limit : δ ≤ 12/1000
  smallTest : ∃ m, Babai.Alt.Tails.Ladder m θ γ σ
  largeTest : ∃ m, Babai.Alt.Tails.Ladder m θ (245/1000) (δ/2)

theorem tuned_tails (lim : Tuned η γ θ δ σ) (hn : Large n)
    (cfg : WideSetup n k q η γ δ σ)
    (hR : 0 ≤ r) (sep : Tight S (4*r)) (level : Level S r k)
    (g : volume S (4*r) ≤ (1+θ/100)*volume S r)
    (l : (2:ℝ)*q*log n ≤ θ*volume S r/100) :
    TightFamily (ball S r) q (exp ((1-θ)*volume S r)) γ δ σ := by
  have a := cfg.pos
  have b := cfg.lo
  have c : k ≤ 5*q := by have := cfg.hi; have := cfg.bottom; omega
  have h := cfg.large
  have hq : 1 ≤ q := by omega
  obtain ⟨hk,μ,hm⟩ := level
  have mix := (marginal hm hk (show 2 ≤ k by omega)).weaken (half_precision hk a)
  have nl : 0 ≤ log (n:ℝ) := log_nonneg (Nat.one_le_cast.mpr cfg.one)
  have price (j : ℕ) (hj : j ≤ 2*q) : (j:ℝ)*log n ≤ θ*volume S r/100 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ 2*q) nl) l
  intro C sub big hc
  obtain ⟨_,st⟩ := lim.smallTest
  obtain ⟨_,lt⟩ := lim.largeTest
  refine ⟨lim.limit,st.tail hn hR sep mix lim.tp.le g hq
    (by omega) (price _ (by omega)) sub hc big,?_⟩
  intro j jq hj
  exact lt.tail hn hR sep mix lim.tp.le g (hq.trans jq) (by omega) (price _ hj) sub hc big

lemma broad_peak {g : A n} {d : ℕ} {W : ℝ} (p : Peak g d) (h : 1 + log (n:ℝ) ≤ W) (hs : W ≤ (n:ℝ)^(2/1000:ℝ)) :
    (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card := by
  have a := p.multiples (a:=1) Nat.zero_lt_one
  simp only [one_dvd,filter_true,card_univ,Fintype.card_fin,Nat.cast_one,one_mul] at a
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (p.pos.trans_le p.top)
  have hc : (n:ℝ) ≤ (colour g d).card^(2:ℕ) * (n:ℝ)^(2/1000:ℝ) := by
    rw [sq]
    exact a.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.length) (Nat.cast_nonneg _))
      (h.trans hs) (by linarith [log_nonneg (Nat.one_le_cast.mpr
        (show 1 ≤ n from p.pos.trans_le p.top))]) (by positivity))
  have b : ((n:ℝ)^(499/1000:ℝ))^2 ≤ ((colour g d).card:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn (2/1000))
    rw [← rpow_mul_natCast hn.le,← rpow_add hn]
    norm_num at hc ⊢
    exact hc
  exact le_of_sq_le_sq b (Nat.cast_nonneg _)


theorem tuned_jump (lim : Tuned η γ θ δ σ) (large : Large n) (sep : Tight S (36*r))
    (cfg : WideSetup n k q η γ δ σ) (hk : start n ≤ k)
    (hK : 2 ≤ K) (hr : 0 ≤ r) (rich : Rich S r K g N)
    (h : WellFunded S r k η θ) (level : Level S r k) (kj : k ≤ j)
    (top : (j:ℝ) ≤ k + η*q) :
    Level S (2*(⌈44/η⌉₊:ℝ)*r) j := by
  obtain ⟨d,p⟩ := peak_exists g cfg.one
  obtain ⟨f⟩ := fitted_forecast cfg hk hK hr rich h p
  have hn := Nat.one_le_cast (α:=ℝ) |>.mpr cfg.one
  have near : (n:ℝ)^(widthRate η) ≤ (n:ℝ)^(2/1000:ℝ) :=
    rpow_le_rpow_of_exponent_le hn (by unfold widthRate; linarith only [lim.spike,lim.dense,lim.limit])
  have hf := broad_peak p (wide_room cfg hk h.scale).2 near
  have four : (4:ℝ)*k ≤ (colour g d).card := calc
    _ ≤ 8*(k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    _ ≤ _ := cfg.room.trans ((rpow_le_rpow_of_exponent_le hn
      (show 180*η ≤ 499/1000 by linarith only [lim.base])).trans hf)
  refine tight_jump cfg hr kj top level hf (by exact_mod_cast four) (exp_pos _)
    (final_list_one cfg) (wide_list_width cfg)
    le_rfl f ?_
  have a := cfg.lo
  have v : volume S (4*r) ≤ volume S (36*r) := volume_le (ball_mono (by linarith))
  apply tuned_tails lim large cfg hr
    (sep.mono (by linarith)) level (by linarith [h.tail.1])
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*q ≤ k) : (2:ℝ)*q ≤ k)
    (zero_le_one.trans h.scale)).trans h.tail.2

variable {p : Parameters} (lim : Tuned η γ θ δ σ) (cost : Plan p η θ)
include lim cost

lemma tuned_pay (hn : Large n) (hr : 0 ≤ r) (hk : 1 ≤ k)
    (hE : p.C*k*log n ≤ volume S r)
    (hΔ : volume S (36*r) - volume S r ≤ p.c*volume S r) :
    WellFunded S r k η θ := by
  have cp := zero_lt_one.trans_le p.C1
  have ep := lim.ep
  have v := volume_nonneg S r
  have u : (k:ℝ)*log n ≤ 1/p.C*volume S r := by
    rw [one_div,le_inv_mul_iff₀ cp,←mul_assoc]
    exact hE
  have w := le_mul_of_one_le_left hn.plus.le (Nat.one_le_cast (α:=ℝ) |>.mpr hk)
  have z : 1 ≤ (1/p.C)*volume S r/1000 := by linarith only [hn.L,w,u]
  have m := Nat.cast_nonneg (α:=ℝ) samples
  refine ⟨by norm_num [samples],hk,by unfold widthRate; positivity,by linarith only [hn.L],
    sub_nonneg.mpr (volume_le (ball_mono (by linarith))),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right cost.space v,
      mul_le_mul_of_nonneg_left (w.trans u) m,mul_le_mul_of_nonneg_left hΔ m,u]
  · linarith only [mul_le_mul_of_nonneg_right cost.fit v,
      mul_le_mul_of_nonneg_left z m,
      mul_le_mul_of_nonneg_left hΔ m]

lemma tuned_parameters (hn : Large n) (hk : 32768 ≤ k) (small : (k:ℝ) < (n:ℝ)^p.δ)
    (hkn : k+2 ≤ n) (sum : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ η/10*(j:ℝ)) :
    WideSetup n k (k/4) η γ δ σ := by
  have h : 10^5 ≤ η^2*log (n:ℝ) :=
    cost.spare.trans (mul_le_mul_of_nonneg_left hn.log (sq_nonneg _))
  have hh : 10^8 ≤ η*log (n:ℝ) := by
    linarith only [h,mul_le_mul_of_nonneg_right lim.base (mul_nonneg lim.ep.le hn.plus.le)]
  have high : (8:ℝ)^6 ≤ (n:ℝ)^η := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hh]) (add_one_le_exp _)
  have enough : 300 + log (n:ℝ) ≤ (n:ℝ)^((η/10)) := by
    have l := Real.add_one_le_exp (log (n:ℝ)*(η/10)/2)
    have t := pow_le_pow_left₀
      (show 0 ≤ log (n:ℝ)*(η/10)/2 + 1 by have := lim.ep;have := hn.plus;positivity) l 2
    rw [sq (exp _),←Real.exp_add,add_halves,← rpow_def_of_pos hn.pos] at t
    linarith only [t,mul_le_mul_of_nonneg_right h hn.plus.le,hh,hn.log]
  have a : 8*(k:ℝ) ≤ (n:ℝ)^(180*η) := by
    apply (mul_le_mul (le_trans (by norm_num : (8:ℝ) ≤ 8^6) high) small.le
      (by positivity) (by positivity)).trans
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [cost.δ])
  have b : 2*k ≤ n := by
    have c := a.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (show 180*η ≤ 1 by linarith only [lim.base]))
    rw [rpow_one] at c
    exact_mod_cast (by linarith : 2*(k:ℝ) ≤ n)
  exact ⟨hkn,b,by omega,hk,by omega,by omega,lim.ep,a,high,enough,sum,lim.base,lim.spike,lim.dense,lim.sparse⟩

lemma tuned_upper (hk : 16 ≤ k) :
    (p.nextLevel k:ℝ) ≤ k + η*(↑(k/4:ℕ):ℝ) := by
  have a : (k:ℝ) ≤ 5*↑(k/4:ℕ) := by exact_mod_cast (by omega : k ≤ 5*(k/4))
  have hz := p.z0
  refine (Nat.floor_le (by positivity : 0 ≤ (1+p.ζ)*k)).trans ?_
  rw [cost.ζ]
  linarith [mul_le_mul_of_nonneg_left a lim.ep.le]


end Decoder

open Decoder
variable {p : Parameters} {η γ θ δ σ : ℝ}

def TunedPromotes (p : Parameters) (η : ℝ) : Prop :=
  ∀ {n k K N : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n},
    Large n → (∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ η/10*(j:ℝ)) → Tight S (36*r) → 8 ≤ (n:ℝ)^p.δ → 2 ≤ p.ζ*start n →
    2 ≤ K → 0 ≤ r → start n ≤ k → Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    Rich S r K g N → p.C*k*log n ≤ volume S r →
    volume S (36*r) - volume S r ≤ p.c*volume S r →
    Level S (p.C*r) (p.nextLevel k)

theorem tuned_promotes (lim : Tuned η γ θ δ σ) (cost : Plan p η θ) : TunedPromotes p η := by
  intro n k K N S r g large sum sep _height rounding hK hr hk level small rich hE hΔ
  have h : 32768 ≤ k := by
    have a : (10000:ℝ)^4 ≤ (k:ℝ) := (pow_le_pow_left₀ (by norm_num) large.L 4).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
    exact_mod_cast (by linarith : (32768:ℝ) ≤ k)
  have hl := level.1
  have cfg := tuned_parameters lim cost large h small hl sum
  have funds := tuned_pay lim cost large hr (by omega) hE hΔ
  have a := p.nextLevel_le (rounding.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) p.z0.le))
  exact (tuned_jump lim large sep cfg hk hK hr rich funds level a (tuned_upper lim cost (by omega))).radius
    (mul_le_mul_of_nonneg_right cost.repeatCost hr)

variable {n K : ℕ} {S : Finset (A n)} {R : ℝ}

structure TunedGates (p : Parameters) (S : Finset (A n)) (R : ℝ) (K : ℕ) : Prop where
  large : 3 ≤ n
  scale : 8*((K:ℝ)+10) ≤ log (n:ℝ)
  rounding : 2 ≤ p.ζ * start n
  base : 1 ≤ R
  initial : Level S R (start n)
  terminal : ∀ r ≥ R, Level S r (start n) → (n:ℝ)^p.δ ≤ volume S r →
    diam S ≤ (n:ℝ)^p.finish * r
  fixed : ∀ r ≥ R, (n:ℝ)^p.finish * r < diam S → Tight S (36*r)
  promote : ∀ r ≥ R, ∀ k ≥ start n, Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    ∀ w m, Rich S r K w m → Tight S (36*r) → p.C*k*log (n:ℝ) ≤ volume S r →
    volume S (36*r) - volume S r ≤ p.c*volume S r →
    Level S (p.C*r) (p.nextLevel k)

theorem TunedGates.window (g : TunedGates p S R K) (hK : 10000 ≤ K) (big : 10^8 ≤ log (n:ℝ)) :
    Window p S ((n:ℝ)^(K+10)*R) := by
  have hn : 1 ≤ n := by linarith [g.large]
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hR := zero_le_one.trans g.base
  have hle : R ≤ (n:ℝ)^(K+10)*R := le_mul_of_one_le_left hR (one_le_pow₀ hn')
  obtain ⟨w,m,c⟩ := narrow_powers hK big hn g.scale hR g.initial
  refine ⟨g.large,g.rounding,g.base.trans hle,g.initial.radius hle,
    fun r hr => g.terminal r (hle.trans hr),?_,?_⟩
  · intro r hr k hk hl small hard
    have pos : 1 ≤ start n := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro z
      have hz := g.rounding
      rw [z,Nat.cast_zero,mul_zero] at hz
      norm_num at hz
    exact c.increment r hr (g.fixed r (hle.trans hr) hard) (pos.trans hk)
      (small.le.trans (rpow_le_rpow_of_exponent_le hn' p.d1)) hl
  intro r hr k hk hl small hard
  exact g.promote r (hle.trans hr) k hk hl small w m
    (c.rich hn hr (g.fixed r (hle.trans hr) hard)) (g.fixed r (hle.trans hr) hard)

end Babai.Alt
