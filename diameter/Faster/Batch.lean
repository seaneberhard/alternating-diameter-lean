import Thirteen.Forecast
import Reduction.OverlapPins
import Reduction.OverlapMerge
import Reduction.ReadFibre

/-! Section 5. Sample a block of the prefix before revealing either record.
The good set is determined by the auxiliary data alone. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Thirteen
open Classical Overlap

variable {n k p : ℕ} {B : Finset (A n)} {μ : Law B}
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

/-- A subset of at least a 4096th of F costs a factor of 4096^p.
The block probability includes the full relative error of the k-law. -/
lemma good_pin (hk : k+2 ≤ n) (hk1 : 100000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hi : 2*p ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (P : Tuples n p) (G : Finset (Fin n)) (hd : F.card ≤ 4096*G.card) :
    (1/2:ℝ)*((F.card:ℝ)/(4096*n))^p ≤ μ.prob (pin P G) := by
  have kn : 100000 ≤ (k:ℝ) := by exact_mod_cast hk1
  have pk : (p:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have fraction : (F.card:ℝ) ≤ 4096*G.card := by exact_mod_cast hd
  have cube : (k:ℝ)^3 ≤ F.card := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans (le_trans ?_ hf)
    rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have budget : 4*(p:ℝ)^2 ≤ G.card := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) pk 2,fraction,cube,
      mul_le_mul_of_nonneg_right (show 16384 ≤ (k:ℝ) by linarith only [kn]) (sq_nonneg (k:ℝ))]
  have gp : 0 < (G.card:ℝ) := by
    linarith only [fraction,cube,pow_pos (show 0 < (k:ℝ) by linarith only [kn]) 3]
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
  have low : ((F.card:ℝ)/(4096*n))^p ≤ (G.card:ℝ)^p * (slots n p)⁻¹ := by
    rw [← div_div,div_pow,div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [fraction]) p)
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
theorem lower_one (r : Forecast13 B F s (B.card:ℝ) w) (P : Tuples n p)
    (hk : k+2 ≤ n) (hk1 : 100000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (hi : 2*p ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (v : A n) :
    (1/8192:ℝ)*((F.card:ℝ)/(4096*n))^p ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(4096*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 4096*(r.good d).card) : a ≤ t d :=
    good_pin hk hk1 small hf hi hm _ _ hd
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine le_trans ?_
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  · unfold a; exact le_of_eq (by ring)
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))

/-- Keep the law and event accessible by definition, also after merging. -/
def oneBatch13 (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk1 : 100000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (_lf : 4*k ≤ F.card)
    (r : Forecast13 B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hi : 2*p ≤ k) (P : Tuples n p) :
    Batch B P ((1/8192:ℝ)*((F.card:ℝ)/(4096*n))^p)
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
  joint := by
    have many : (n:ℝ)^(47/100:ℝ) ≤ F.card :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ n))
        (by norm_num : (47/100:ℝ) ≤ 499/1000)).trans hf
    exact pin_twice hk large hi hm F many P
  valid V _ v d hd ok := (moved_pin V v F P).mpr fun z => r.sub d hd (ok z)
  reports _ hV := r.reports P hV
  pos := by
    unfold chargePins
    exact ⟨by positivity,by positivity,by positivity,hs,by positivity⟩

end Babai.Alt.Reading.Thirteen
end
