import EdgeMain
import SoftBase
import SoftMarker
import SoftTail

/-! Joint marker and posterior bounds at relative error n^(-k).
The comparison on low-degree tests loses at most n^(0.501 k).
The trace estimate only uses the tuple count from SoftLevel.card. -/


noncomputable section
open Finset
namespace Babai.Alt.Reading
open Classical Direct

variable {n q k i j : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

/-- Bound the fourth tensor for the joint event by applying the harmonic
tail estimate to each pair of marked subsets. -/
theorem marker_difference_soft (hn : Diameter250.Room n) (big : 10000 ≤ k)
    (large : 2*k ≤ n) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hq : q = (146*k+999)/1000) (hi : 2*i ≤ k) (hj : 2*j ≤ k)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 *
        (14 * softError n k * ((n:ℝ)/F.card)^(i+j) +
          6 * (2:ℝ)^(i+j) * (n:ℝ)^(-(350/1000:ℝ)*k)) := by
  have hk : k+2 ≤ n := by omega
  have np := hn.pos
  have fp : 0 < (F.card:ℝ) := (Real.rpow_pos_of_pos np _).trans_le many
  have hf : 0 < F.card := Nat.cast_pos.mp fp
  obtain ⟨size,c,hc,mass,bound,error⟩ := marker_soft hk large (by omega) hi hj hm F hf
  have he : 0 ≤ softError n k := by unfold softError; positivity
  rw [mul_assoc (6:ℝ)]
  refine marker_compare (μ := μ) (ν := ν) (α := ((F.card:ℝ)/n)^(i+j))
    (M := ((n:ℝ)/F.card)^(i+j)) (R := (2:ℝ)^(i+j) * (n:ℝ)^(-(350/1000:ℝ)*k))
    (μ.independent μ) (jointEvent P F) norm
    (by positivity) he (by positivity) (by positivity) ?_
  intro w
  let Y := w⁻¹ • P
  let D := blockLabels i j Y
  let K (v : A n) := ∑ m, if positions m ⊆ meets P D v then c m else 0
  refine ⟨K,?_,?_⟩
  · intro v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 3*softError n k))
    unfold K D
    simp_rw [position_event]
    exact error P v.val w.val
  have count : (Fintype.card (Finset (Fin i) × Finset (Fin j)) : ℝ) = (2:ℝ)^(i+j) := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (marker_cutoff_fast (b := k-4*q) (x := (n:ℝ)/F.card)
    (R := (n:ℝ)^(-(350/1000:ℝ)*k)) (meets P D)
    (fun v => diff μ ν v * dot4 u v w) positions c he
    (by positivity) (by positivity) hc (mass.le.trans size) ?_ ?_ ?_) ?_
  · intro m
    rw [positions_card]
    exact bound m
  · intro I low
    exact Plain.low_test hk he hm hv P D I (by omega) norm off w
  · intro I high
    have card : (Overlap.labels Y).card ≤ i+j := by simp [Overlap.labels]
    exact tail_soft hn big large small hq (by omega : i+j ≤ k) hm hv F many P D _
      (block_subset i j Y) card I high hu norm off w
  · rw [count]

end Babai.Alt.Reading
end

noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Direct

variable {n k i j p q : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

private lemma two_price_soft (hn : Diameter250.Room n) :
    2 ≤ (n:ℝ)^(1/20000:ℝ) := by
  have h : 2 ≤ log (n:ℝ) := by linarith only [hn.L]
  have a : 2 ≤ log (n:ℝ)^10 :=
    (by norm_num : (2:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) h 10)
  exact (a.trans (Diameter250.Room.spare hn)).trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

private lemma difference_price_soft (hn : Diameter250.Room n) (hk : 10000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : p ≤ k) {f : ℝ} (many : (n:ℝ)^(499/1000:ℝ) ≤ f) :
    14 * softError n k * ((n:ℝ)/f)^p + 6 * (2:ℝ)^p * (n:ℝ)^(-(350/1000:ℝ)*k) ≤
      (n:ℝ)^(-(349/1000:ℝ)*k) := by
  have np := hn.pos
  have fp := (rpow_pos_of_pos np _).trans_le many
  have kr : 10000 ≤ (k:ℝ) := by exact_mod_cast hk
  have pr : (p:ℝ) ≤ k := Nat.cast_le.mpr hp
  let R := (n:ℝ)^(-(3495/10000:ℝ)*k)
  have r0 : 0 ≤ R := by unfold R; positivity
  have low : softError n k * ((n:ℝ)/f)^p ≤ R := by
    have step : (n:ℝ)/f ≤ (n:ℝ)^((1:ℝ)-499/1000) := by
      rw [rpow_sub np, rpow_one]
      exact div_le_div_of_nonneg_left np.le (rpow_pos_of_pos np _) many
    have he : 0 ≤ softError n k := by unfold softError; positivity
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step p) he).trans ?_
    unfold softError R
    rw [← rpow_natCast (n:ℝ) k, ← rpow_neg np.le, ← rpow_mul_natCast np.le,
      ← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    linarith only [pr,kr]
  have high : (2:ℝ)^p * (n:ℝ)^(-(350/1000:ℝ)*k) ≤ R := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (two_price_soft hn) p)
      (by positivity : 0 ≤ (n:ℝ)^(-(350/1000:ℝ)*k))).trans ?_
    unfold R
    rw [← rpow_mul_natCast np.le, ← rpow_add np]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [pr,kr])
  have c : 20 ≤ (n:ℝ)^(2/1000:ℝ) := (show 20 ≤ (k:ℝ) by linarith only [kr]).trans small
  rw [mul_assoc (14:ℝ), mul_assoc (6:ℝ)]
  calc
    _ ≤ 14*R + 6*R := add_le_add (mul_le_mul_of_nonneg_left low (by norm_num))
      (mul_le_mul_of_nonneg_left high (by norm_num))
    _ = 20*R := by ring
    _ ≤ (n:ℝ)^(2/1000:ℝ)*R := mul_le_mul_of_nonneg_right c r0
    _ ≤ _ := by
      unfold R
      rw [← rpow_add np]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [kr])

/-- The signed fourth tensor for the joint event, with the indicator
left unnormalised for comparison with the Gram matrix. -/
theorem positive_difference_soft (hn : Diameter250.Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hq : q = (146*k+999)/1000)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^(-(349/1000:ℝ)*k) := by
  have big := hn.start_low.trans hk
  have fit : 2*k ≤ F.card := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    refine (mul_le_mul (two_price_soft hn) small (by positivity) (by positivity)).trans
      (le_trans ?_ many)
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have large := fit.trans (card_finset_fin_le F)
  have bound := marker_difference_soft hn big large small hq hi hj hm hv F many P hu norm off
  exact bound.trans (mul_le_mul_of_nonneg_left
    (difference_price_soft (p:=i+j) hn big small (by omega) many) (sq_nonneg _))

end Babai.Alt.Reading
end

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.XIII

variable {n k : ℕ} {S : Finset (A n)} {r : ℝ}

theorem soft_level_volume (hn : Room n) (level : SoftLevel S r k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) :
    99/100 * (k:ℝ) * log (n:ℝ) ≤ volume S r := by
  have np := hn.pos
  have half : (k:ℝ) ≤ (n:ℝ)/2 := by
    apply small.trans
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow np,
      Real.log_div np.ne' (by norm_num)]
    linarith only [hn.long,log_two_le]
  have left : (n:ℝ) ≤ ((n+1-k:ℕ):ℝ) + k := by
    exact_mod_cast (by omega : n ≤ n+1-k+k)
  have count : ((n:ℝ)/2)^k ≤ ((ball S r).card:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity)
      (show (n:ℝ)/2 ≤ ((n+1-k:ℕ):ℝ) by linarith only [half,left]) k).trans
    exact_mod_cast (Nat.pow_sub_le_descFactorial n k).trans level.card
  have bound := Real.log_le_log (by positivity) count
  rw [Real.log_pow,Real.log_div np.ne' (by norm_num)] at bound
  have per : 99/100 * log (n:ℝ) ≤ log (n:ℝ) - log 2 := by
    linarith only [hn.long,log_two_le]
  unfold volume
  linarith only [bound,mul_le_mul_of_nonneg_left per (Nat.cast_nonneg (α:=ℝ) k)]

end Diameter250.XIII
end

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.XIII

variable {n k q : ℕ} {S : Finset (A n)} {r : ℝ}

theorem transfer_price_soft (hn : Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hq : q = (146*k+999)/1000)
    (lev : SoftLevel S r k) :
    4 * (exp (-(29/1000:ℝ)*volume S r) + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) +
        (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) ≤ (n:ℝ)^(-(1886/10000:ℝ)*q) := by
  have large := hn.start_low.trans hk
  have upper : 10000 * (q:ℝ) ≤ 1461 * (k:ℝ) := by
    exact_mod_cast (show 10000*q ≤ 1461*k by omega)
  have lower : 1100 ≤ (q:ℝ) := by
    exact_mod_cast (show 1100 ≤ q by omega)
  have diag : exp (-(29/1000:ℝ)*volume S r) ≤ (n:ℝ)^(-(1896/10000:ℝ)*q) := by
    rw [Real.rpow_def_of_pos hn.pos, Real.exp_le_exp]
    linarith only [soft_level_volume hn lev small,
      mul_le_mul_of_nonneg_right upper hn.plus.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le]
  have err : (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) ≤ (n:ℝ)^(-(1896/10000:ℝ)*q) := by
    apply Real.rpow_le_rpow_of_exponent_le hn.one.le
    linarith only [upper, Nat.cast_nonneg (α:=ℝ) k]
  have factor : 13 ≤ (n:ℝ)^((1/1000:ℝ)*q) := by
    have big : 10000 ≤ (n:ℝ) := by exact_mod_cast hn.size
    have h := Real.rpow_le_rpow_of_exponent_le hn.one.le
      (show (1:ℝ) ≤ (1/1000:ℝ)*q by linarith only [lower])
    rw [Real.rpow_one] at h
    linarith only [big,h]
  calc
    _ ≤ 13 * (n:ℝ)^(-(1896/10000:ℝ)*q) := by linarith only [diag,err]
    _ ≤ (n:ℝ)^((1/1000:ℝ)*q) * (n:ℝ)^(-(1896/10000:ℝ)*q) :=
      mul_le_mul_of_nonneg_right factor (Real.rpow_pos_of_pos hn.pos _).le
    _ = _ := by rw [← Real.rpow_add hn.pos]; congr 1; ring

end Diameter250.XIII

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Direct Diameter250.XIII

theorem trace_bound_soft {n k i j q : ℕ} {S C : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {ν : Law C}
    {P : Tuples n (i+j)} {F : Finset (Fin n)} {u : Tuples n q → ℝ}
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hq : q = (146*k+999)/1000) (hp : i+j ≤ k)
    (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (diff : (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^(-(349/1000:ℝ)*k))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r)) (lev : SoftLevel S r k)
    {T : Type} {R : A n × A n → Finset T} (ρ : ∀ t, Law (R t))
    (J : A n × A n → T → Finset (A n))
    (sub : ∀ t, ∀ z ∈ R t, J t z ⊆ ball S r) (hj : ∀ t z, (J t z).Nonempty)
    (recip : ∀ t, (ρ t).mean (fun z => ((J t z).card:ℝ)⁻¹) ≤ exp (-(29/1000:ℝ)*volume S r)) :
    (μ.independent μ).mean (fun t => (ρ t).mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v))))) ≤
      ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1886/10000:ℝ)*q) := by
  let π₀ := μ.independent μ
  let D (t : A n × A n) := energy (delta μ ν (jointEvent P F t) u)
  let a := ((F.card:ℝ)/n)^(i+j)
  have ha : 0 ≤ a := by unfold a; positivity
  have bound : π₀.mean (fun t => √(D t)) ≤ √(a^2 * (n:ℝ)^(-(349/1000:ℝ)*k)) := by
    apply Real.le_sqrt_of_sq_le
    have av := π₀.jensen (fun t => √(D t))
    have nn (t) : 0 ≤ D t := energy_nonneg _
    simp only [sq_sqrt (nn _)] at av
    exact av.trans diff
  have cost : slots n q * π₀.mean (fun t => √(D t)) ≤
      a * (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) := by
    have pos := hn.pos
    refine (mul_le_mul_of_nonneg_left bound (by unfold slots; positivity : 0 ≤ slots n q)).trans ?_
    refine (mul_le_mul_of_nonneg_right (slots_le n q) (sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, mul_left_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul pos.le, ← Real.rpow_natCast, ← Real.rpow_add pos]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn.one.le (le_of_eq (by ring))) ha
  let noise := exp (-(29/1000:ℝ)*volume S r) + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)
  have transfer (t : A n × A n) :
      (ρ t).mean (fun z => μ.mean (fun v =>
        bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v)))) ≤
        4 * a * noise + slots n q * √(D t) := by
    refine ((ρ t).mono (fun z _ => gram_transfer μ ν (jointEvent P F t) u
      (Law.uniform (hj t z)))).trans ?_
    rw [(ρ t).mean_add, (ρ t).const]
    exact add_le_add (base_sharp13 exacts hn hk small hp hq P F t hu norm off sep hr
      (ρ t) (J t) (sub t) (hj t) (recip t)) le_rfl
  refine (π₀.mono (fun t _ => transfer t)).trans ?_
  rw [π₀.mean_add, π₀.const, π₀.scale]
  refine (add_le_add le_rfl cost).trans ?_
  rw [mul_comm 4 a, mul_assoc a 4, ← mul_add]
  exact mul_le_mul_of_nonneg_left (transfer_price_soft hn hk small hq lev) ha

end Babai.Alt.Reading.Arrow
end

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Classical Direct Overlap Thirteen Diameter250.XIII

private theorem uniform_orbit_soft (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (tr : MulAction.IsPretransitive G X) :
    (Law.uniform (univ_nonempty (α := G))).Mixes X 0 := by
  intro f _ x
  change |unif (fun g : G => f (g • x)) - unif f| ≤ 0 * unif f
  rw [unif_orbit, sub_self, abs_zero, zero_mul]

/-- The same uniform law supplies every tuple prescription in the comparison. -/
private theorem posterior_comparison_soft {n k : ℕ} (room : 2*k+2 ≤ n) :
    ∃ C : Finset (A n), ∃ ν : Law C, ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0 := by
  refine ⟨univ, Law.uniform (univ_nonempty (α:=A n)), ?_⟩
  intro h hh
  exact uniform_orbit_soft (A n) (Tuples n h) (transitive (by omega))

/-- A nonempty fibre is needed only on the support of the record law.
Off the support of the two masks we use the full ball. -/
theorem posterior_soft {n k i j q : ℕ} {S : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {F : Finset (Fin n)}
    {P : Tuples n (i+j)} {u : Tuples n q → ℝ}
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r))
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hq : q = (146*k+999)/1000)
    (hm : μ.Mixes (Tuples n k) (softError n k))
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    {T : Type} {R : Finset T} (ρ : Law R)
    (H : A n × A n → T → Finset (A n))
    (sub : ∀ t z, H t z ⊆ ball S r)
    (ne : ∀ t, ∀ z ∈ R, (H t z).Nonempty)
    (recip : ∀ t ∈ ball S r ×ˢ ball S r,
      ρ.mean (fun z => ((H t z).card:ℝ)⁻¹) ≤ exp (-(29/1000:ℝ)*volume S r)) :
    (μ.independent μ).mean (fun t => ρ.mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * posteriorHS (H t z) (shifted u v) ^ 2))) ≤
        ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1886/10000:ℝ)*q) := by
  have big : 4*k ≤ n := by
    have hlog : 2 ≤ log (n:ℝ) := by linarith only [hn.long]
    have h : 4 ≤ log (n:ℝ)^10 :=
      (by norm_num : (4:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) hlog 10)
    have b := hn.power (by norm_num : (2:ℝ)/1000 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    exact_mod_cast (mul_le_mul h small (Nat.cast_nonneg _) (by positivity)).trans b
  have hk₀ := hn.start_low.trans hk
  have lev : SoftLevel S r k := ⟨by omega, μ, hm⟩
  obtain ⟨_, ν, exacts⟩ := posterior_comparison_soft (n:=n) (k:=k) (by omega)
  have err := positive_difference_soft hn hk small hq hi hj hm (exacts k (by omega))
    F many P hu norm off
  let B := ball S r
  let J := fun (t : A n × A n) (z : T) =>
    if t ∈ B ×ˢ B ∧ z ∈ R then H t z else B
  have js : ∀ t, ∀ z ∈ R, J t z ⊆ ball S r := by
    intro t z _
    unfold J
    split
    · exact sub t z
    exact Subset.refl _
  have jn : ∀ t z, (J t z).Nonempty := by
    intro t z
    unfold J
    split
    · rename_i h
      exact ne t z h.2
    exact ⟨1, one_ball _ _⟩
  have av : ∀ t, ρ.mean (fun z => ((J t z).card:ℝ)⁻¹) ≤
      exp (-(29/1000:ℝ)*volume S r) := by
    intro t
    by_cases ht : t ∈ B ×ˢ B
    · refine le_trans (le_of_eq ?_) (recip t ht)
      exact ρ.congr fun z hz => by rw [show J t z = H t z from ite_eq_left ⟨ht,hz⟩]
    refine ρ.cap _ _ ?_
    intro z _
    rw [show J t z = B from ite_eq_right (fun h => ht h.1)]
    have h : 0 < (B.card:ℝ) := Vtlean.NonVN.card_pos _ _
    rw [← Real.exp_log h, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    change -volume S r ≤ _
    linarith only [volume_nonneg S r]
  have main := trace_bound_soft hn hk small hq (show i+j ≤ k by omega) exacts
    hu norm off err hr sep lev (R:=fun _ => R) (fun _ => ρ) J js jn av
  refine le_trans (le_of_eq ?_) main
  apply Law.congr
  intro t ht
  apply ρ.congr
  intro z hz
  apply μ.congr
  intro v _
  have e : J t z = H t z := ite_eq_left ⟨ht,hz⟩
  rw [← e, posteriorHS_sq_of_nonempty (jn t z)]

end Babai.Alt.Reading.Arrow
end
