import Reduction.Increase
/-!
# A prediction certificate with constant success probability

Only a constant fraction of correct labels is needed. The loss for
sampling them is exponential in the prefix length with a fixed base,
so it costs arbitrarily little in powers of n.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

/-- The auxiliary array and output symbols may depend on B and F. -/
structure PartialForecast (B : Finset (A n)) (F : Finset (Fin n)) (s H w : ℝ) where
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  good : Aux → Finset (Fin n)
  code : A n → A n × Aux → Symbol
  choices : A n → Symbol → Fin n → Finset (Fin n)
  sub : ∀ d ∈ pool, good d ⊆ F
  often : 1/256 ≤ (Law.uniform ready).prob (fun d => F.card ≤ 256*(good d).card)
  recover : ∀ V ∈ B, Report.Recovers (B ×ˢ pool) (code V)
  price : ∀ V ∈ B, ((B ×ˢ pool).image (code V)).card * H ≤ (B ×ˢ pool).card * s
  width : ∀ V ∈ B, ∀ r ∈ (B ×ˢ pool).image (code V), ∀ i, ((choices V r i).card:ℝ) ≤ w
  correct : ∀ V ∈ B, ∀ x ∈ B, ∀ d ∈ pool, ∀ i ∈ good d,
    (x⁻¹).val (V.val i) ∈ choices V (code V (x,d)) i


namespace PartialForecast
variable (r : PartialForecast B F s H w)

def ok (V : A n) (P : Tuples n p) (v : A n) (d : r.Aux) := pin (v⁻¹ • P) (r.good d) V

lemma reports (P : Tuples n p) {V : A n} (hv : V ∈ B) :
    Report.Lists (B ×ˢ r.pool) (r.code V) s H (r.ok V P) (observing P) (w^p) := by
  refine ⟨r.recover _ hv,r.price _ hv,?_⟩
  intro a ha v
  let z := V⁻¹ • (v⁻¹ • P)
  refine tuple_choices _ (fun j => r.choices V a (z j)) ?_ (fun _ => r.width V hv a ha _)
  intro y hy j
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hc,hg⟩ := mem_filter.mp h
  obtain ⟨mem,e⟩ := mem_filter.mp hc
  obtain ⟨hw,hd⟩ := mem_product.mp mem
  rw [observed P V,← e]
  exact r.correct V hv x hw d hd (z j) (hg j)

end PartialForecast
end Babai.Alt
end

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

namespace PartialForecast
open Rates
variable {x : ℝ} (r : PartialForecast B F s H w)

private lemma compare_price (hn : 1 ≤ n) (hp : 512*1024^p ≤ (n:ℝ)^x) :
    cost n (chargePins n F.card p) (-x) ≤
      (1/2:ℝ)*((F.card:ℝ)/(512*n))^p * (1/256) := by
  have gt : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [cost,rpow_neg gt.le]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hp)
    (chargePins_nn _ _ _)).trans_eq ?_
  have e : (2*(F.card:ℝ)/n) = (F.card/(512*(n:ℝ))) * 1024 := by ring
  rw [chargePins,e,mul_pow]
  field_simp
  ring

lemma lower (P : Tuples n p) (hn : 1 ≤ n) (hp : 512*1024^p ≤ (n:ℝ)^x) (lf : 512*p ≤ F.card)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) (v : A n) :
    cost n (chargePins n F.card p) (-x) ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(512*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 256*(r.good d).card) : a ≤ t d := by
    have g := pin_lower hn (v⁻¹ • P) (r.good d) (by omega) hm he
    refine le_trans ?_ g
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    have eq : (F.card:ℝ) ≤ 256*(r.good d).card := by exact_mod_cast hd
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right eq (Nat.cast_nonneg (α:=ℝ) n)])
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine (compare_price hn hp).trans
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))

include r in
theorem predicts (P : Tuples n p) (hn : 1 ≤ n) (hp : 512*1024^p ≤ (n:ℝ)^x)
    (lf : 512*p ≤ F.card) (lp : 2*p ≤ n)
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


end PartialForecast
end Babai.Alt
