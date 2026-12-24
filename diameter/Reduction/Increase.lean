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

lemma half_precision (hk : k+2 ≤ n) (pos : 1 ≤ k) : precision n k ≤ 1/2 := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have e : (2:ℝ) ≤ (n:ℝ)^(10*k) :=
    hn.trans (le_self_pow₀ (by linarith) (by omega))
  rw [precision,one_div]
  exact inv_anti₀ (by norm_num) e

end Babai.Alt
end
