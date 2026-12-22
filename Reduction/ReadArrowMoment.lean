import Reduction.ReadArrowAverage
import Reduction.ReadRandomPrice
import Reduction.DirectNorm
import Reduction.ReadPlainDifference
import Reduction.ReadArrowMass
import Reduction.DirectTransfer

/-! Proposition 10.1. Use the uniform estimate obtained by counting arrows.
For fixed auxiliary permutations the cost of replacing the outer law is
independent of the record, so its square is averaged only over that pair. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Direct

/-- One uniform comparison law simultaneously gives exact prescriptions
for every length needed by the signed sums and the overlap calculation. -/
private theorem comparison_law {n k : ℕ} (big : 4*k ≤ n) (hk : 200 ≤ k) :
    ∃ B : Finset (A n), ∃ ν : Law B, ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0 := by
  classical
  refine ⟨univ, Law.uniform (univ_nonempty (α:=A n)), ?_⟩
  intro h hh f _ x
  have room : h+2 ≤ n := by omega
  change |unif (fun g : A n => f (g • x)) - unif f| ≤ _
  erw [@unif_orbit (A n) (Tuples n h) _ _ _ _ (transitive room) f x,
    sub_self, abs_zero, zero_mul]

/-- Transfer the sum of the squared matrix entries from the uniform law.
Each law ρ t may choose a different distribution of nonempty fibres. -/
theorem trace_bound {n k i j q : ℕ} {S C : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {ν : Law C}
    {P : Tuples n (i+j)} {F : Finset (Fin n)} {u : Tuples n q → ℝ}
    (big : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hq : q = k/25) (hp : i+j ≤ k)
    (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (diff : (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^(-(k:ℝ)/4))
    (hr : 0 ≤ r) (sep : Separated S (36*r)) (lev : Level S r k)
    {T : Type} {R : A n × A n → Finset T} (ρ : ∀ t, Law (R t))
    (J : A n × A n → T → Finset (A n))
    (sub : ∀ t, ∀ z ∈ R t, J t z ⊆ ball S r) (hj : ∀ t z, (J t z).Nonempty)
    (recip : ∀ t, (ρ t).mean (fun z => ((J t z).card:ℝ)⁻¹) ≤ exp (-(volume S r / 2))) :
    (μ.independent μ).mean (fun t => (ρ t).mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v))))) ≤
      ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-((q:ℝ)/125)) := by
  have hn : 1 ≤ n := by omega
  let π₀ := μ.independent μ
  let D (t : A n × A n) := energy (delta μ ν (jointEvent P F t) u)
  let a := ((F.card:ℝ)/n)^(i+j)
  have ha : 0 ≤ a := by unfold a; positivity
  have bound : π₀.mean (fun t => √(D t)) ≤ √(a^2 * (n:ℝ)^(-(k:ℝ)/4)) := by
    apply Real.le_sqrt_of_sq_le
    have av := π₀.jensen (fun t => √(D t))
    have nn (t) : 0 ≤ D t := energy_nonneg _
    simp only [sq_sqrt (nn _)] at av
    exact av.trans diff
  have cost : slots n q * π₀.mean (fun t => √(D t)) ≤
      a * (n:ℝ)^((q:ℝ) - (k:ℝ)/8) := by
    have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    refine (mul_le_mul_of_nonneg_left bound (by unfold slots; positivity : 0 ≤ slots n q)).trans ?_
    refine (mul_le_mul_of_nonneg_right (slots_le n q) (sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, mul_left_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul pos.le, ← Real.rpow_natCast, ← Real.rpow_add pos]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith)) ha
  let noise := exp (-(volume S r / 2)) + (n:ℝ)^(-(9/1000:ℝ)*q)
  have transfer (t : A n × A n) :
      (ρ t).mean (fun z => μ.mean (fun v =>
        bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v)))) ≤
        4 * a * noise + slots n q * √(D t) := by
    refine ((ρ t).mono (fun z _ => gram_transfer μ ν (jointEvent P F t) u
      (Law.uniform (hj t z)))).trans ?_
    rw [(ρ t).mean_add, (ρ t).const]
    exact add_le_add (base_sharp exacts big hk small hp hq P F t hu norm off sep hr
      (ρ t) (J t) (sub t) (hj t) (recip t)) le_rfl
  refine (π₀.mono (fun t _ => transfer t)).trans ?_
  rw [π₀.mean_add, π₀.const, π₀.scale]
  refine (add_le_add le_rfl cost).trans ?_
  rw [mul_comm 4 a, mul_assoc a 4, ← mul_add]
  exact mul_le_mul_of_nonneg_left (transfer_price hk small hq lev) ha

/-- Integrate a random array after the outer word. The change of order
holds at each fixed pair of auxiliary permutations. -/
private lemma record_swap {G T : Type} {B : Finset G} {R : Finset T}
    (μ : Law B) («π» : Law R) (E : G → Prop) (a : T → G → ℝ) :
    «π».mean (fun z => μ.mean (fun v => bit (E v) * a z v)) =
    μ.mean (fun v => bit (E v) * «π».mean (fun z => a z v)) := by
  rw [«π».swap μ (fun z v => bit (E v) * a z v)]
  exact μ.congr fun v _ => «π».scale _ _

/-- The mass factor four is absorbed by the difference between the
trace exponent 0.008 and twice the target norm exponent 0.003. -/
private lemma norm_price {n k q : ℕ}
    (hn : 1 ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hq : q = k/25) (α : ℝ) :
    4*α * (α*(n:ℝ)^(-((q:ℝ)/125))) ≤ (α*(n:ℝ)^(-(3*(q:ℝ)/1000)))^2 := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have pos := zero_lt_one.trans_le one
  have four : 4 ≤ (n:ℝ)^(1/1000000:ℝ) :=
    le_trans (by exact_mod_cast (show 4 ≤ k by omega)) small
  have qp : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr (by omega)
  rw [mul_pow]
  calc
    _ = α^2 * (4 * (n:ℝ)^(-((q:ℝ)/125))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_right four (by positivity)).trans ?_
      rw [sq, ← Real.rpow_add pos, ← Real.rpow_add pos]
      exact Real.rpow_le_rpow_of_exponent_le one (by linarith only [qp])

/-- The joint moment bound with conditionally sampled records. Jensen
bounds the conditional mean of the norm before weighted Cauchy–Schwarz. -/
private theorem weighted_norm {n k i j q : ℕ} {B : Finset (A n)} {μ : Law B}
    {P : Tuples n (i+j)} {F : Finset (Fin n)}
    (hn : 1 ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hq : q = k/25)
    {T : Type} {R : A n × A n → Finset T} («π» : ∀ t, Law (R t))
    (C : A n × A n → T → A n → Tuples n q × Tuples n q → ℝ)
    (pay : ∀ v, (μ.independent μ).prob (fun t => jointEvent P F t v) ≤
      4*((F.card:ℝ)/n)^(i+j))
    (avg : (μ.independent μ).mean (fun t => («π» t).mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * energy (C t z v)))) ≤
      ((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-((q:ℝ)/125))) :
    (μ.independent μ).mean (fun t => («π» t).mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * gramNorm (C t z v)))) ≤
      ((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-(3*(q:ℝ)/1000)) := by
  let ρ := (μ.independent μ).independent μ
  let E := fun x : (A n × A n) × A n => jointEvent P F x.1 x.2
  let H := fun x : (A n × A n) × A n => («π» x.1).mean (fun z => energy (C x.1 z x.2))
  have mass : ρ.prob E ≤ 4*((F.card:ℝ)/n)^(i+j) := by
    unfold ρ
    rw [Law.independent_swap, Law.independent_prob]
    exact μ.cap _ _ (fun v _ => pay v)
  have nn (x) : 0 ≤ H x := («π» x.1).lower _ _ fun _ _ => energy_nonneg _
  have h0 : 0 ≤ ρ.mean (fun x => bit (E x)*H x) :=
    ρ.lower _ _ (fun x _ => mul_nonneg (bit_pos _) (nn x))
  have h1 : ρ.mean (fun x => bit (E x)*H x) ≤
      ((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-((q:ℝ)/125)) := by
    refine le_trans (le_of_eq ?_) avg
    change (μ.independent μ).mean (fun t => μ.mean (fun v =>
      bit (jointEvent P F t v) * («π» t).mean (fun z => energy (C t z v)))) = _
    exact (μ.independent μ).congr fun t _ =>
      (record_swap μ («π» t) (jointEvent P F t) (fun z v => energy (C t z v))).symm
  have bound := (ρ.restricted_root E H nn).trans
    ((mul_le_mul mass h1 h0 ((ρ.prob_nonneg E).trans mass)).trans
      (norm_price hn hk small hq _))
  refine le_trans ?_ (le_of_sq_le_sq bound (by positivity))
  change _ ≤ (μ.independent μ).mean (fun t => μ.mean (fun v =>
    bit (jointEvent P F t v) * √((«π» t).mean (fun z => energy (C t z v)))))
  apply (μ.independent μ).mono
  intro t _
  rw [record_swap μ («π» t) (jointEvent P F t) (fun z v => gramNorm (C t z v))]
  apply μ.mono
  intro v _
  apply mul_le_mul_of_nonneg_left _ (bit_pos _)
  apply Real.le_sqrt_of_sq_le
  exact ((«π» t).jensen (fun z => gramNorm (C t z v))).trans
    ((«π» t).mono fun z _ => gramNorm_sq (C t z v))

/-- Proposition 10.1 for the random fibre J. The outer permutation is
independent of the joint draw of the auxiliaries and the record. -/
theorem lemma10_1 {n k i j q : ℕ} {S : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {F : Finset (Fin n)}
    {P : Tuples n (i+j)} {u : Tuples n q → ℝ}
    (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hr : 0 ≤ r) (sep : Separated S (36*r))
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hq : q = k/25)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (many : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    {T : Type} {R : A n × A n → Finset T} (ρ : ∀ t, Law (R t))
    (J : A n × A n → T → Finset (A n))
    (sub : ∀ t, ∀ z ∈ R t, J t z ⊆ ball S r) (hj' : ∀ t z, (J t z).Nonempty)
    (recip : ∀ t, (ρ t).mean (fun z => ((J t z).card:ℝ)⁻¹) ≤ exp (-(volume S r / 2))) :
    let α := ((F.card:ℝ)/n)^(i+j)
    (μ.independent μ).mean (fun t => (ρ t).mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) / α *
        gramNorm (gram (Law.uniform (hj' t z)) (shifted u v))))) ≤
          (n:ℝ)^(-(3*(q:ℝ)/1000)) := by
  intro α
  have kr : (200:ℝ) ≤ k := by exact_mod_cast hk
  have np : 0 < (n:ℝ) := by
    by_contra! bad
    have z := le_antisymm bad (Nat.cast_nonneg (α:=ℝ) n)
    rw [z, zero_rpow (by norm_num : (1:ℝ)/1000000 ≠ 0)] at small
    linarith
  have hn : 1 ≤ n := Nat.cast_pos.mp np
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have fp : 0 < (F.card:ℝ) := lt_of_lt_of_le (rpow_pos_of_pos np _) many
  have ap : 0 < α := by unfold α; positivity
  have room : 16*(k:ℝ) ≤ (n:ℝ)^(1/100000:ℝ) := by
    refine le_trans (show 16*(k:ℝ) ≤ (k:ℝ)^2 by nlinarith)
      ((pow_le_pow_left₀ (by positivity) small 2).trans ?_)
    rw [← rpow_mul_natCast np.le]
    exact rpow_le_rpow_of_exponent_le one (by norm_num)
  have space : 4*(k:ℝ) ≤ (n:ℝ)^(1/100:ℝ) :=
    le_trans (by linarith) (room.trans (rpow_le_rpow_of_exponent_le one (by norm_num)))
  have big : 4*k ≤ n := by
    have bound := space.trans (rpow_le_rpow_of_exponent_le one (show (1:ℝ)/100 ≤ 1 by norm_num))
    rw [rpow_one] at bound
    exact_mod_cast bound
  have hp : i+j ≤ k := by omega
  have lev : Level S r k := ⟨by omega, μ, hm⟩
  obtain ⟨_, ν, exacts⟩ := comparison_law big hk
  have err := Plain.positive_difference (by omega) (by omega) hk hi hj hq space hm
    (exacts k (by omega)) F many P norm off
  have trace := trace_bound big hk small hq hp exacts hu norm off err hr sep lev
    ρ J sub hj' recip
  have main := weighted_norm hn hk small hq ρ
    (fun t z v => gram (Law.uniform (hj' t z)) (shifted u v))
    (pair_mass (by omega) (by omega) (by omega) hi hj hm F P) trace
  refine le_trans (le_of_eq ?_) ((inv_mul_le_iff₀ ap).mpr main)
  rw [← Law.scale]
  apply Law.congr
  intro t _
  rw [← Law.scale]
  apply Law.congr
  intro z _
  rw [← Law.scale]
  exact μ.congr fun _ _ => by ring

#print axioms lemma10_1

end Babai.Alt.Reading.Arrow
end
