import Reduction.ReadArrowPosterior
import Reduction.ReadFibre
import Reduction.ReadDamp
import Reduction.ReadPower
import Reduction.FourthBase

/-! Lemma 11.1. The good set is fixed before the auxiliary permutation
is applied. Sampling without replacement costs a single factor close to
one, independently of the word being decoded. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Direct Classical Overlap Rates

variable {n k i j p q : ℕ} {B D' : Finset (A n)} {μ : Law B}
  {F : Finset (Fin n)} {s w : ℝ}

/-- Compare the falling factorial with the full power without a loss
exponential in the block length. -/
lemma falling_lower {g : ℕ} (hg : 0 < (g:ℝ)) (pg : p ≤ g) :
    (1-(p:ℝ)^2/g)*(g:ℝ)^p ≤ slots g p := by
  let x := ((g:ℝ)-p)/g
  have sub : (p:ℝ) ≤ g := Nat.cast_le.mpr pg
  have xp : 0 ≤ x := div_nonneg (sub_nonneg.mpr sub) hg.le
  have e : 1-(p:ℝ)^2/g = 1+(p:ℝ)*(x-1) := by
    unfold x
    field_simp
    ring
  have bern := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [xp]) p
  rw [add_sub_cancel,← e] at bern
  refine (mul_le_mul_of_nonneg_right bern (pow_nonneg hg.le _)).trans ?_
  rw [← mul_pow,show x*g = (g:ℝ)-p from div_mul_cancel₀ _ hg.ne']
  have low : (g:ℝ)-p ≤ ((g+1-p:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show g ≤ (g+1-p)+p by omega)
  refine (pow_le_pow_left₀ (sub_nonneg.mpr sub) low p).trans ?_
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial g p

/-- A good subset with at least half the letters of F pays only 2^p.
The block probability includes the full relative error of the k-law. -/
lemma good_pin (hk : k+2 ≤ n) (hk1 : 200 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (hi : 2*p ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (P : Tuples n p) (G : Finset (Fin n)) (hd : F.card ≤ 2*G.card) :
    (1/2:ℝ)*((F.card:ℝ)/(2*n))^p ≤ μ.prob (pin P G) := by
  have kn : 200 ≤ (k:ℝ) := by exact_mod_cast hk1
  have pk : (p:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have half : (F.card:ℝ) ≤ 2*G.card := by exact_mod_cast hd
  have cube : (k:ℝ)^3 ≤ F.card := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans (le_trans ?_ hf)
    rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have budget : 4*(p:ℝ)^2 ≤ G.card := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) pk 2,half,cube,
      mul_le_mul_of_nonneg_right (show 8 ≤ (k:ℝ) by linarith only [kn]) (sq_nonneg (k:ℝ))]
  have gp : 0 < (G.card:ℝ) := by
    linarith only [half,cube,pow_pos (show 0 < (k:ℝ) by linarith only [kn]) 3]
  have pg : p ≤ G.card := by
    have b : 4*p^2 ≤ G.card := by exact_mod_cast budget
    nlinarith
  have keep : (3/4:ℝ)*(G.card:ℝ)^p ≤ slots G.card p := by
    refine le_trans ?_ (falling_lower gp pg)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have cost : (p:ℝ)^2/G.card ≤ 1/4 := (div_le_iff₀ gp).mpr (by linarith only [budget])
    linarith only [cost]
  have sp := slots_pos (show p ≤ n by omega)
  have he : precision n k ≤ 1/100 := precision_small (by omega) (by omega)
  have low : ((F.card:ℝ)/(2*n))^p ≤ (G.card:ℝ)^p * (slots n p)⁻¹ := by
    rw [← div_div,div_pow,div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [half]) p)
      (inv_anti₀ sp (slots_le n p)) (by positivity) (by positivity)
  refine le_trans ?_ (pin_cost P G (marginal hm hk (by omega))).1
  rw [mul_left_comm (slots G.card p)]
  refine (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right keep (inv_nonneg.mpr sp.le))
    (show 0 ≤ 1-precision n k by linarith only [he]))
  rw [mul_assoc (3/4:ℝ),← mul_assoc (1-precision n k)]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

/-- The event concerns only the fresh auxiliary data at each fixed v. -/
theorem lower_one (r : Forecast B F s (B.card:ℝ) w) (P : Tuples n p)
    (hk : k+2 ≤ n) (hk1 : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (hi : 2*p ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (v : A n) :
    (1/4:ℝ)*((F.card:ℝ)/(2*n))^p ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(2*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 2*(r.good d).card) : a ≤ t d :=
    good_pin hk hk1 small hf hi hm _ _ hd
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine le_trans ?_
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  · unfold a; exact le_of_eq (by ring)
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))

/-- Keep the law and event accessible by definition, also after merging. -/
def oneBatch (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk1 : 200 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (_lf : 4*k ≤ F.card)
    (r : Forecast B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hi : 2*p ≤ k) (P : Tuples n p) :
    Batch B P ((1/4:ℝ)*((F.card:ℝ)/(2*n))^p)
      (2*chargePins n F.card p) (2*(chargePins n F.card p)^2) s (w^p) where
  Index := A n
  D := B
  law := μ
  E V v := pin P (movedSet V F) v
  Aux := r.Aux
  Symbol := r.Symbol
  pool := r.pool
  ready := r.ready
  ok V := r.ok V P
  code := r.code
  lower := lower_one r P hk hk1 small hf hi hm
  upper v := by
    have eq : (fun V => pin P (movedSet V F) v) = pin (v⁻¹ • P) F :=
      funext fun V => propext (moved_pin V v F P)
    rw [eq]
    exact pin_upper (by omega) (by omega) _ _ (marginal hm hk (by omega))
      (by linarith [half_precision hk (by omega)])
  joint := pin_twice hk large hi hm F hf P
  valid V _ v d hd ok := (moved_pin V v F P).mpr fun z => r.sub d hd (ok z)
  reports _ hV := r.reports P hV
  pos := by
    unfold chargePins
    exact ⟨by positivity,by positivity,by positivity,hs,by positivity⟩

/-- The fixed-v probability in (11.1), before looking at either record. -/
theorem beta_lower (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk1 : 200 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (lf : 4*k ≤ F.card) (hb : B.Nonempty)
    (r : Forecast B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (P : Tuples n (i+j)) (v : A n) :
    (1/4:ℝ)^2*((F.card:ℝ)/(2*n))^(i+j) ≤
      (μ.independent μ).mean (fun V => (Law.uniform (r.ready.product r.ready)).prob
        (fun d => r.ok V.1 (cut i j P).1 v d.1 ∧ r.ok V.2 (cut i j P).2 v d.2)) := by
  let left := oneBatch hk large hk1 small hm hf lf r hs hw hi (cut i j P).1
  let right := oneBatch hk large hk1 small hm hf lf r hs hw hj (cut i j P).2
  rw [sq,pow_add,mul_mul_mul_comm]
  exact (merge (P:=P) hb left right).lower v

/-- Section 11. A single moment estimate for all posterior fibres.
No discarded-fibre term is required. -/
theorem random_layer {S : Finset (A n)} {r : ℝ} {μ : Law (ball S r)}
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hk : 200 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hr : 0 ≤ r) (sep : Separated S (36*r))
    (big : 4*k ≤ n) (enough : 4*k ≤ F.card)
    (many : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (hb : (ball S r).Nonempty)
    (len : ∀ v ∈ ball S r, ∀ x ∈ ball S r, v*x ∈ D')
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (rpt : Forecast (ball S r) F s ((ball S r).card:ℝ) w)
    (hw : 0 ≤ w) (hs : 0 ≤ s)
    (recip : s^2 / (ball S r).card ≤ exp (-(volume S r / 2)))
    (fin : w^(i+j)*(((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-(3*(q:ℝ)/1000))) ≤
      (1/4:ℝ)^2*((F.card:ℝ)/(2*n))^(i+j) * listFactor n (i+j) q) :
    OnLayer (μ.product (Law.uniform hb) len) (i+j+q) (listFactor n (i+j) q) := by
  have fpos : 0 < (F.card:ℝ) := by exact_mod_cast (show 0 < F.card by omega)
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have split (x y : ℝ) : x^2 * y^(i+j) = x*y^i*(x*y^j) := by
    rw [sq, pow_add, mul_mul_mul_comm]
  rw [pow_add w, split (1/4) ((F.card:ℝ)/(2*n))] at fin
  refine random_damp (U:=(2*(chargePins n F.card i)^2)*(2*(chargePins n F.card j)^2))
    (hi:=2*chargePins n F.card i * (2*chargePins n F.card j)) (s:=s*s)
    (c:=((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-(3*(q:ℝ)/1000)))
    hb len (by positivity) (by positivity) fin ?_
  intro P
  let left := oneBatch (by omega) (by omega) hk small hm many enough rpt hs hw
    hi (cut i j P).1
  let right := oneBatch (by omega) (by omega) hk small hm many enough rpt hs hw
    hj (cut i j P).2
  let b := merge (P:=P) hb left right
  refine ⟨b,?_⟩
  intro u hu off norm
  let H := fun (t : A n × A n) (z : A n × b.Aux) =>
    Report.words (ball S r ×ˢ b.pool) (b.code t) (b.code t z)
  refine Babai.Alt.Reading.Arrow.posterior_bound (P:=P) (u:=u) hk small hr sep hi hj hq hm many hu norm off
    (Law.uniform (hb.product b.ready)) H (fun _ _ => Report.words_subset) ?_ ?_
  · intro t z hz
    exact Fibre.words_ready (mem_image_of_mem (b.code t) hz)
  intro t ht
  rw [sq] at recip
  exact (Fibre.batch_reciprocal b hb (v:=t) ht).trans recip

end Babai.Alt.Reading.Insert
end

