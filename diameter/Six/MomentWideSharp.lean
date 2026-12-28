import Six.MomentWideFibre
import Six.MomentSharp
import Six.MomentPrice
import Six.MomentGram

/-!
# The conditional fourth moment

Paper, lines 1066–1086, 2502–2505 and 3230. Group the expanded square by the size of the
set of common fixed letters and use the conditional law of their image.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
open Six.MomentArrow (loops)
open Six.MomentWideArrow Six.MomentDisintegrate Six.MomentSplit
open scoped Classical
namespace Six.MomentWideSharp

variable {n q p k : ℕ} {C : Finset (A n)} {ν : Law C}
  {P R : Tuples n p} {u : Tuples n q → ℝ} {T : Equiv.Perm (Fin n)}

theorem scale (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    {s : ℕ} (hs : s ≤ q) : Scale n (p+s) (q-s) := by
  refine ⟨hn,large,?_,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans hq⟩
  rw [Nat.cast_add]
  linarith only [hp,hq,Nat.cast_le (α:=ℝ) |>.mpr hs]


/-- Sum both placements and every possible ordered image of a fixed set D. -/
theorem fixed_set (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(524/1000:ℝ))
    (D : Finset (Fin n)) (hD : D ⊆ loops T univ) (hd : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card)) :
    fibre P R u T D ν ≤ ν.prob (fun v => v • R = P) *
      ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
      (n:ℝ)^(-(4756/10000:ℝ)*((q-D.card:ℕ):ℝ)) := by
  by_cases dis : ∀ i, R i ∉ D
  · rw [MomentSplit.split P R u T ν D dis]
    refine (sum_le_sum fun Y hY => MomentWideFibre.sum_joint exacts big (by omega) P R hu off T Y
      (mem_filter.mp hY).2 dis hD hd size hfix).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (placement_bound exacts P R D u (by omega) dis norm)
      (by positivity)
  rw [fibre_zero P R u T ν off D dis]
  exact mul_nonneg (mul_nonneg (ν.prob_nonneg _) (by positivity)) (by positivity)



theorem total {α : Type*} (A : Finset α) (f : Finset α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (hf : (A.card:ℝ) ≤ (n:ℝ)^(524/1000:ℝ))
    (vanish : ∀ D, q < D.card → f D = 0)
    (bound : ∀ D, D ⊆ A → D.card ≤ q → f D ≤
      b * ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
        (n:ℝ)^(-(4756/10000:ℝ)*((q-D.card:ℕ):ℝ))) :
    (∑ D ∈ A.powerset, f D) ≤ b * (n:ℝ)^(-0.4755*(q:ℝ)) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have small : 10 * (n:ℝ)^(524/1000:ℝ) ≤ n := by
    refine (mul_le_mul_of_nonneg_right large (by positivity)).trans ?_
    rw [← rpow_add np]
    exact rpow_le_self_of_one_le one (by norm_num)
  have ph : (p:ℝ) ≤ (n:ℝ)^(524/1000:ℝ) := hp.trans
    (rpow_le_rpow_of_exponent_le one (by norm_num))
  have pn : p ≤ n := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [np,small,ph])
  have den : (n:ℝ)/2 ≤ ((n-p:ℕ):ℝ) := by
    rw [Nat.cast_sub pn]
    linarith only [np,small,ph]
  have fits : A.card ≤ n-p := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [np,small,hf,den])
  have ratio : (A.card:ℝ) / (n-p:ℕ) ≤ 2 * (n:ℝ)^(-(476/1000:ℝ)) := by
    refine (div_le_div₀ (by positivity) hf (by positivity) den).trans_eq ?_
    rw [div_div_eq_mul_div,mul_comm (2:ℝ),← div_mul_eq_mul_div,
      ← rpow_sub_one np.ne',show (524/1000:ℝ)-1 = -(476/1000:ℝ) by norm_num]
  have comp : (A.card:ℝ) / (n-p:ℕ) + (n:ℝ)^(-(4756/10000:ℝ)) ≤ (n:ℝ)^(-0.4755:ℝ) := by
    have r := rpow_le_rpow_of_exponent_le one
      (show -(476/1000:ℝ) ≤ -(4756/10000:ℝ) by norm_num)
    have s := mul_le_mul_of_nonneg_right large
      (show 0 ≤ (n:ℝ)^(-(4756/10000:ℝ)) by positivity)
    rw [← rpow_add np] at s
    have z := rpow_le_rpow_of_exponent_le one
      (show 1/100000 + -(4756/10000:ℝ) ≤ -0.4755 by norm_num)
    linarith only [ratio,r,s,z,show 0 ≤ (n:ℝ)^(-(4756/10000:ℝ)) by positivity]
  let g (s : ℕ) := b * ((q.choose s:ℝ) / ((n-p).choose s:ℝ)) *
    (n:ℝ)^(-(4756/10000:ℝ)*((q-s:ℕ):ℝ))
  refine (MomentPrice.sum_by_card A f g vanish bound).trans ?_
  rw [rpow_mul_natCast np.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((MomentPrice.binomial fits (by positivity : 0 ≤ (n:ℝ)^(-(4756/10000:ℝ)))).trans
      (pow_le_pow_left₀ (by positivity) comp q)) hb)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold g; rw [rpow_mul_natCast np.le]; ring)
/-- The conditional fourth-moment bound, multiplied by the probability of the prefix. -/
theorem pair (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (P R : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(524/1000:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
      ν.prob (fun v => v • R = P) * ((n:ℝ)^(-0.4755*(q:ℝ))) := by
  rw [MomentSplit.expand]
  refine total _ _ (ν.prob_nonneg _) hn large hp hfix
    (fibre_large P R u T ν) ?_
  exact fun D sub hd => fixed_set exacts big room P R hu norm off T hfix D sub hd
    (scale hn large hp hq hd)

open Six.MomentSharp (exact_unif comparison comparison_prob)
open Six.MomentGram
/-- The exact input to the averaged-diagram argument follows from the fourth moment. -/
theorem sharpOnPrefixes (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes ν.weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.524 : ℝ))
      ((n : ℝ) ^ (-0.4755 * (q : ℝ))) := by
  intro R T hfix
  have eq : (loops T univ).card = MomentGram.fixed T := by
    unfold loops MomentGram.fixed
    rw [Fintype.card_subtype]
  have bound : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(524/1000:ℝ) := by
    rw [eq,show (524/1000:ℝ) = 0.524 by norm_num]
    exact hfix
  have ht := pair exacts big room hn large hp hq P R hu norm off T bound
  rw [comparison_prob,comparison ν P R
    (fun v => (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2)] at ht
  exact ht


/-- No exactness or parity hypothesis remains for the actual uniform alternating law. -/
theorem sharp_uniform
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes (Law.uniform (univ_nonempty (α:=A n))).weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.524 : ℝ))
      ((n : ℝ) ^ (-0.4755 * (q : ℝ))) := by
  let k := p+4*q+1
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have big : 4*k ≤ n := by
    let x := (n:ℝ)^(162/10000:ℝ)
    have xp : 1 ≤ x := one_le_rpow one (by norm_num)
    have width : 100 * x ≤ n := by
      have a : (100:ℝ) ≤ ((n:ℝ)^(1/100000:ℝ))^2 := by
        nlinarith only [large,sq_nonneg ((n:ℝ)^(1/100000:ℝ)-10)]
      refine (mul_le_mul_of_nonneg_right a (zero_le_one.trans xp)).trans ?_
      unfold x
      rw [sq,← rpow_add np,← rpow_add np]
      exact rpow_le_self_of_one_le one (by norm_num)
    have b : (4:ℝ) * ((p:ℝ) + 4*q+1) ≤ n := by linarith only [show (p:ℝ) ≤ x from hp,show (q:ℝ) ≤ x from hq,xp,width]
    unfold k
    exact_mod_cast b
  have hk : 1 ≤ k := by unfold k; omega
  exact sharpOnPrefixes (exact_unif (by omega : 2*k+2 ≤ n)) big (by unfold k; omega)
    hn large hp hq P hu norm off

#print axioms sharp_uniform
end Six.MomentWideSharp
end
