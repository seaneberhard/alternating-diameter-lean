import Six.MomentJoint
import Six.MomentPrice
import Six.MomentGram

/-!
# The conditional fourth moment

Paper, lines 391–438 and 840–865. Group the expanded square by the size of the
set of common fixed letters and use the conditional law of their image.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
open Six.MomentArrow Six.MomentDisintegrate Six.MomentSplit
open scoped Classical
namespace Six.MomentSharp

variable {n q p k : ℕ} {C : Finset (A n)} {ν : Law C}
  {P R : Tuples n p} {u : Tuples n q → ℝ} {T : Equiv.Perm (Fin n)}

theorem scale (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    {s : ℕ} (hs : s ≤ q) : Scale n (p+s) (q-s) := by
  refine ⟨hn,large,?_,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans hq⟩
  rw [Nat.cast_add]
  linarith only [hp,hq,Nat.cast_le (α:=ℝ) |>.mpr hs]


/-- Sum both placements and every possible ordered image of a fixed set D. -/
theorem fixed_set (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ))
    (D : Finset (Fin n)) (hD : D ⊆ loops T univ) (hd : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card)) :
    fibre P R u T D ν ≤ ν.prob (fun v => v • R = P) *
      ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
      (n:ℝ)^(-(43/100:ℝ)*((q-D.card:ℕ):ℝ)) := by
  by_cases dis : ∀ i, R i ∉ D
  · rw [MomentSplit.split P R u T ν D dis]
    refine (sum_le_sum fun Y hY => MomentJoint.sum_joint exacts big (by omega) P R hu off T Y
      (mem_filter.mp hY).2 dis hD hd size hfix).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (placement_bound exacts P R D u (by omega) dis norm)
      (by positivity)
  rw [fibre_zero P R u T ν off D dis]
  exact mul_nonneg (mul_nonneg (ν.prob_nonneg _) (by positivity)) (by positivity)

/-- The conditional fourth-moment bound, multiplied by the probability of the prefix. -/
theorem pair (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (P R : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
      ν.prob (fun v => v • R = P) * (2 * (n:ℝ)^(-0.32299*(q:ℝ))) := by
  rw [MomentSplit.expand]
  refine MomentPrice.total _ _ (ν.prob_nonneg _) hn large hp hq hfix
    (fibre_large P R u T ν) ?_
  exact fun D sub hd => fixed_set exacts big room P R hu norm off T hfix D sub hd
    (scale hn large hp hq hd)

open Vtlean.NonVN
private theorem uniform_orbit13 (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (tr : MulAction.IsPretransitive G X) :
    (Law.uniform (univ_nonempty (α := G))).Mixes X 0 := by
  intro f _ x
  change |unif (fun g : G => f (g • x)) - unif f| ≤ 0 * unif f
  rw [unif_orbit, sub_self, abs_zero, zero_mul]

/-- The uniform law on the alternating group has the requisite tuple marginals. -/
theorem exact_unif (room : 2*k+2 ≤ n) :
    ∀ h ≤ 2*k, (Law.uniform (univ_nonempty (α:=A n))).Mixes (Tuples n h) 0 := by
  intro h hh
  exact uniform_orbit13 (A n) (Tuples n h) (transitive (by omega))

open Six.MomentGram

theorem comparison (ν : Law C) (P R : Tuples n p) (f : A n → ℝ) :
    ν.mean (fun v => bit (v • R = P) * f v) =
      ∑ v with move v.val⁻¹ P = R, ν.weight v * f v := by
  rw [ν.weighted, sum_filter]
  have h (v : A n) : move v.val⁻¹ P = R ↔ v • R = P := by
    change v⁻¹ • P = R ↔ _
    exact inv_smul_eq_iff.trans eq_comm
  refine Eq.trans (b:=∑ v, ν.weight v * (bit (v • R = P) * f v)) ?_ ?_
  · exact sum_subset (subset_univ _) fun v _ hv => by rw [ν.weight_off hv, zero_mul]
  · refine sum_congr rfl fun v _ => ?_
    by_cases hv : v • R = P
    · rw [bit_yes hv,one_mul,ite_eq_left ((h v).mpr hv)]
    · rw [bit_no hv,zero_mul,mul_zero,ite_eq_right (mt (h v).mp hv)]

theorem comparison_prob (ν : Law C) (P R : Tuples n p) :
    ν.prob (fun v => v • R = P) = ∑ v with move v.val⁻¹ P = R, ν.weight v := by
  simpa only [Law.prob,mul_one] using comparison ν P R (fun _ => 1)

/-- The exact input to the averaged-diagram argument follows from the fourth moment. -/
theorem sharpOnPrefixes (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes ν.weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.677 : ℝ))
      (2 * (n : ℝ) ^ (-0.32299 * (q : ℝ))) := by
  intro R T hfix
  have eq : (loops T univ).card = MomentGram.fixed T := by
    unfold loops MomentGram.fixed
    rw [Fintype.card_subtype]
  have bound : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ) := by
    rw [eq,show (677/1000:ℝ) = 0.677 by norm_num]
    exact hfix
  have ht := pair exacts big room hn large hp hq P R hu norm off T bound
  rw [comparison_prob,comparison ν P R
    (fun v => (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2)] at ht
  exact ht


/-- No exactness or parity hypothesis remains for the actual uniform alternating law. -/
theorem sharp_uniform
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes (Law.uniform (univ_nonempty (α:=A n))).weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.677 : ℝ))
      (2 * (n : ℝ) ^ (-0.32299 * (q : ℝ))) := by
  let k := p+4*q+1
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have big : 4*k ≤ n := by
    let x := (n:ℝ)^(87/10000:ℝ)
    have xp : 1 ≤ x := one_le_rpow one (by norm_num)
    have width : 100 * x ≤ n := by
      have a : (100:ℝ) ≤ ((n:ℝ)^(1/100:ℝ))^2 := by
        nlinarith only [large,sq_nonneg ((n:ℝ)^(1/100:ℝ)-10)]
      refine (mul_le_mul_of_nonneg_right a (zero_le_one.trans xp)).trans ?_
      unfold x
      rw [sq,← rpow_add np,← rpow_add np]
      exact rpow_le_self_of_one_le one (by norm_num)
    have b : (4:ℝ) * ((p:ℝ) + 4*q+1) ≤ n := by linarith only [hp,hq,xp,width]
    unfold k
    exact_mod_cast b
  have hk : 1 ≤ k := by unfold k; omega
  exact sharpOnPrefixes (exact_unif (by omega : 2*k+2 ≤ n)) big (by unfold k; omega)
    hn large hp hq P hu norm off

end Six.MomentSharp
end
