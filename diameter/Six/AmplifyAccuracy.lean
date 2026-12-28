import Six.AmplifyPower

/-! Restoring tuple accuracy after promotion. See paper.tex, lines 1246–1259
and 1517–1537. The two copies of the old walk bound the row and column
norms at the new tuple length. Only the middle walk needs to damp there. -/

noncomputable section
namespace Six.AmplifyAccuracy
open Real Finset GroupDiameter Babai.Alt RouteExitKernel.RandomPrefix
open Babai (pairing energy centered energy_nonneg pairing_sq)

section Sandwich
variable {G X : Type*} [Group G] [MulAction G X]

variable [Fintype X]

private theorem energy_le_cap {f : X → ℝ} {B : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ B) (hs : ∑ x, f x = 1) :
    energy f ≤ B := by
  calc
    energy f ≤ ∑ x, B * f x := sum_le_sum fun x _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hb x) (hf x)
    _ = B := by rw [← mul_sum, hs, mul_one]

private theorem centered_column [Nonempty X] {f : X → ℝ} (hs : ∑ x, f x = 1) :
    let q := (Fintype.card X : ℝ)⁻¹
    centered (fun x => f x - q) ∧ energy (fun x => f x - q) ≤ energy f := by
  let q := (Fintype.card X : ℝ)⁻¹
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : (Fintype.card X : ℝ) * q = 1 := mul_inv_cancel₀ hp.ne'
  constructor
  · change ∑ x, (f x - q) = 0
    rw [sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, he, sub_self]
  · change ∑ x, (f x - q)^2 ≤ ∑ x, f x ^ 2
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs,
      sum_const, card_univ, nsmul_eq_mul]
    have hq : 0 ≤ q := inv_nonneg.mpr hp.le
    linarith only [hq, congrArg (· * q) he]

/-- The end kernels may be nonsymmetric. Their entries are bounded by B,
so Cauchy–Schwarz costs only B in absolute entry error. -/
theorem sandwich {μ ν : Law G} {a B : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hcap : ∀ x y : X, μ.pr (fun g => g • x = y) ≤ B)
    (hd : (asMean ν).Damps X (a^2)) :
    (asMean (μ * ν * μ)).Mixes X ((Fintype.card X : ℝ) * B * a) := by
  classical
  apply Babai.Law.mixes_iff.mpr
  intro x y
  have : Nonempty X := ⟨x⟩
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let q := (Fintype.card X : ℝ)⁻¹
  let p (u v : X) := (asMean μ).mean (fun g => if g • u = v then 1 else 0)
  have pe (u v : X) : p u v = μ.pr (fun g => g • u = v) := (μ.pr_eq _).symm
  have pos (u v : X) : 0 ≤ p u v := (pe u v).symm ▸ μ.pr_nonneg _
  have cap (u v : X) : p u v ≤ B := (pe u v).symm ▸ hcap u v
  have rowsum : ∑ v, p x v = 1 := by
    simp_rw [pe]
    exact (μ.map (fun g => g • x)).sum_pr
  have colsum : ∑ u, p u y = 1 := by
    change ∑ u, (asMean μ).act (fun v => if v = y then 1 else 0) u = 1
    rw [Babai.Law.act_sum]
    simp
  have hr := energy_le_cap (pos x) (cap x) rowsum
  have hc := energy_le_cap (fun u => pos u y) (fun u => cap u y) colsum
  let f := fun u => p u y - q
  obtain ⟨hf, hE⟩ := centered_column colsum
  have hmid : energy ((asMean ν).act f) ≤ a^2 * B :=
    (hd f hf).trans (mul_le_mul_of_nonneg_left (hE.trans hc) (sq_nonneg _))
  have hpair : |pairing (p x) ((asMean ν).act f)| ≤ B * a := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    exact (pairing_sq _ _).trans ((mul_le_mul hr hmid (energy_nonneg _) hB).trans_eq
      (by ring))
  let point := fun v => (if v = y then (1:ℝ) else 0) - q
  have first : (asMean μ).act point = f := by
    funext u
    unfold Babai.Law.act point
    rw [Babai.Law.mean_sub, Babai.Law.const]
  have end_eq : (asMean (μ * ν * μ)).act point x =
      (asMean (μ * ν * μ)).mean (fun g => if g • x = y then 1 else 0) - q := by
    unfold Babai.Law.act point
    rw [Babai.Law.mean_sub, Babai.Law.const]
  rw [← end_eq, AmplifyPower.act_mul, AmplifyPower.act_mul, first, Babai.Law.act_matrix]
  exact hpair.trans_eq (by field_simp)

end Sandwich

variable {n k t : ℕ} {μ C : Law (A n)} {γ : ℝ}

/-- Keep just the first k prescriptions of the t prescribed images. -/
theorem entry (hk : k ≤ t) (ht : t + 2 ≤ n)
    (mix : (asMean μ).Mixes (Tuples n k) ((n:ℝ)^(-0.105*(k:ℝ))))
    (x y : Tuples n t) :
    μ.pr (fun g => g • x = y) ≤ 2 / (n.descFactorial k : ℝ) := by
  classical
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have he : (n:ℝ)^(-0.105*(k:ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hn
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  let P := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hk)
  have hle : μ.pr (fun g => g • x = y) ≤ μ.pr (fun g => g • P x = P y) := by
    apply μ.pr_mono
    intro g hg
    rw [← P.map_smul, hg]
  refine hle.trans ?_
  have hu := (abs_le.mp (Babai.Law.mixes_iff.mp (mix.weaken he) (P x) (P y))).2
  rw [Law.pr_eq]
  change (asMean μ).mean (fun g => if g • P x = P y then 1 else 0) ≤ _
  rw [tuple_card, one_mul] at hu
  rw [div_eq_mul_inv, two_mul]
  exact sub_le_iff_le_add.mp hu

/-- The factorial ratio counts the choices of the t-k remaining images. -/
theorem price (hk : k ≤ t) (ht : t + 2 ≤ n) (γ : ℝ) (h : ℕ) :
    (Fintype.card (Tuples n t) : ℝ) * (2 / (n.descFactorial k : ℝ)) *
      ((n:ℝ)^(-γ*(k:ℝ)))^h ≤ 2 * (n:ℝ)^((t:ℝ)-k-γ*k*h) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk' : 0 < (n.descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hfac : ((n-k).descFactorial (t-k) : ℝ) ≤ (n:ℝ)^(t-k) := by
    exact_mod_cast (Nat.descFactorial_le_pow (n-k) (t-k)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  rw [tuple_card, ← Nat.descFactorial_mul_descFactorial hk, Nat.cast_mul]
  rw [show (t:ℝ)-k-γ*k*h = ((t-k : ℕ) : ℝ) + (-γ*(k:ℝ))*(h:ℝ) by
    rw [Nat.cast_sub hk]; ring, Real.rpow_add hn, Real.rpow_natCast,
    Real.rpow_mul_natCast hn.le (-γ*(k:ℝ)) h, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  convert mul_le_mul_of_nonneg_left hfac (by norm_num : (0:ℝ) ≤ 2) using 1
  field_simp

/-- The amplified law in the symmetric construction. The exponent counts
the h pairs of forward and reversed steps. -/
theorem bound (hk : k ≤ t) (ht : t + 2 ≤ n)
    (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (mix : (asMean μ).Mixes (Tuples n k) ((n:ℝ)^(-0.105*(k:ℝ))))
    (hd : (asMean (μ*C)).Damps (Tuples n t) (rate n k γ)) (h : ℕ) :
    (asMean (μ * (((μ*C)*(C*μ))^h) * μ)).Mixes (Tuples n t)
      (2 * (n:ℝ)^((t:ℝ)-k-γ*k*h)) := by
  have hm := AmplifyPower.damps_rate hμ hC hd h
  have hr : rate n k γ = (n:ℝ)^(-γ*(k:ℝ)) := by
    rw [rate, neg_mul, Real.rpow_neg (by positivity)]
  rw [hr, Nat.mul_comm 2 h, pow_mul] at hm
  exact (sandwich (by positivity) (by positivity) (entry hk ht mix) hm).weaken
    (price hk ht γ h)

end Six.AmplifyAccuracy
