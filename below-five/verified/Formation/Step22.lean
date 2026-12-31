import Formation.Step21
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Rify
import Six.TraceTest

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/TraceQuotients.lean -/
/-!
# Many short quotients from one element

In paper.tex, lines 1396–1407 and 1472, a ball imposes both a displacement bound
and a quadratic word length bound. The two orders of quotients occur separately
in the orbit and centraliser estimates at lines 1478–1485.
-/

namespace Six.TraceQuotients

open Finset TraceShort

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ρ : G →* (E →ₗᵢ[ℝ] E)) (z : E) (L : G → ℝ)

theorem quotient_norm (g u : G) : ‖ρ (g⁻¹ * u) z - z‖ = ‖ρ g z - ρ u z‖ := by
  rw [← (ρ g).norm_map (ρ (g⁻¹ * u) z - z), map_sub]
  change ‖(ρ g * ρ (g⁻¹ * u)) z - ρ g z‖ = _
  rw [← map_mul, mul_inv_cancel_left, norm_sub_rev]

variable {R s a : ℝ} (hsub : ∀ g u, L (g * u) ≤ L g + L u) (hinv : ∀ g, L g⁻¹ = L g)

include hinv in
theorem ell_inv (g : G) : ell ρ z L R g⁻¹ = ell ρ z L R g := by
  have h := quotient_norm ρ z g 1
  rw [mul_one, map_one] at h
  rw [ell, ell, h, hinv]
  rfl

include hsub hinv in
theorem many_quotients (hR : 0 < R) (hs : 0 < s) (ha : 0 < a) (ha₂ : 2 ≤ a ^ 2)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s) :
    ∃ g ∈ A, ∃ B : Finset G, (1 - 2 / a ^ 2) * (A.card : ℝ) ≤ B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ a * s ∧ g * u ∈ A := by
  let _ : Nonempty A := hne.to_subtype
  let v : A → E := fun g => ρ g.val z - z
  have hv (g : A) : ‖v g‖ ≤ s := (max_le_iff.mp (hA _ g.property)).1
  have hw (g : A) : L g.val / R ≤ s ^ 2 :=
    (Real.sqrt_le_iff.mp (max_le_iff.mp (hA _ g.property)).2).2
  obtain ⟨g, hcount⟩ := TracePair.many_from_one v ha hs hv
  let f : A ↪ G := ⟨fun h => g.val⁻¹ * h.val, fun _ _ h => Subtype.ext (mul_left_cancel h)⟩
  let S := univ.filter fun h : A => ‖v g - v h‖ ≤ a * s
  refine ⟨g.val, g.property, S.map f, ?_, ?_⟩
  · rw [card_map]
    rw [Fintype.card_coe] at hcount
    exact hcount
  · intro u hu
    obtain ⟨h, hh, rfl⟩ := mem_map.mp hu
    change ell ρ z L R (g.val⁻¹ * h.val) ≤ a * s ∧ g.val * (g.val⁻¹ * h.val) ∈ A
    rw [mul_inv_cancel_left]
    refine ⟨max_le ?_ ?_, h.property⟩
    · rw [quotient_norm]
      simpa only [v, sub_sub_sub_cancel_right] using (mem_filter.mp hh).2
    · refine Real.sqrt_le_iff.mpr ⟨mul_pos ha hs |>.le, ?_⟩
      calc
        _ ≤ (L g.val⁻¹ + L h.val) / R := div_le_div_of_nonneg_right (hsub _ _) hR.le
        _ ≤ s ^ 2 + s ^ 2 := by rw [hinv, add_div]; exact add_le_add (hw g) (hw h)
        _ = 2 * s ^ 2 := (two_mul _).symm
        _ ≤ (a * s) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right ha₂ (sq_nonneg s)

include hsub hinv in
theorem many_reverse_quotients (hR : 0 < R) (hs : 0 < s) (ha : 0 < a) (ha₂ : 2 ≤ a ^ 2)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s) :
    ∃ g ∈ A, ∃ B : Finset G, (1 - 2 / a ^ 2) * (A.card : ℝ) ≤ B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ a * s ∧ u⁻¹ * g ∈ A := by
  classical
  obtain ⟨gi, hgi, B, hB, hu⟩ := many_quotients ρ z L hsub hinv hR hs ha ha₂
    (A.image Inv.inv) (hne.image _) (by
      intro h hh
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hh
      exact (ell_inv ρ z L hinv g).trans_le (hA _ hg))
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hgi
  rw [card_image_of_injective _ inv_injective] at hB
  refine ⟨g, hg, B, hB, fun u h => ⟨(hu u h).1, ?_⟩⟩
  obtain ⟨w, hw, he⟩ := mem_image.mp (hu u h).2
  have hw' : w = u⁻¹ * g := by simpa using congrArg Inv.inv he
  exact hw' ▸ hw

/-- The factor 1.415 in the paper leaves more than one in a thousand. -/
theorem factor_margin :
    2 < (1.415 : ℝ) ^ 2 ∧ 1 / 1000 < 1 - 2 / (1.415 : ℝ) ^ 2 := by norm_num

private theorem card_bound {m n : ℕ} (h : (1 - 2 / (1.415 : ℝ) ^ 2) * m ≤ n) :
    m ≤ 1000 * n := by
  have h' := (mul_le_mul_of_nonneg_right factor_margin.2.le
    (Nat.cast_nonneg (α := ℝ) m)).trans h
  rw [one_div, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 1000)] at h'
  exact_mod_cast h'

include hsub hinv in
/-- Applying the first order of differences to a fibre of the orbit map. -/
theorem stabiliser_fibre {X : Type*} [MulAction G X] (x : X) (hR : 0 < R) (hs : 0 < s)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s)
    (hf : ∀ g ∈ A, ∀ h ∈ A, g • x = h • x) :
    ∃ B : Finset G, A.card ≤ 1000 * B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ 1.415 * s ∧ u • x = x := by
  obtain ⟨g, hg, B, hB, hu⟩ := many_quotients ρ z L hsub hinv hR hs
    (by norm_num : 0 < (1.415 : ℝ)) factor_margin.1.le A hne hA
  refine ⟨B, ?_, fun u h => ⟨(hu u h).1, ?_⟩⟩
  · exact card_bound hB
  · have h' := hf _ (hu u h).2 _ hg
    rw [mul_smul] at h'
    exact MulAction.injective g h'

include hsub hinv in
/-- Applying the other order to a fibre of the conjugation map. -/
theorem centraliser_fibre (w : G) (hR : 0 < R) (hs : 0 < s)
    (A : Finset G) (hne : A.Nonempty) (hA : ∀ g ∈ A, ell ρ z L R g ≤ s)
    (hf : ∀ g ∈ A, ∀ h ∈ A, g⁻¹ * w * g = h⁻¹ * w * h) :
    ∃ B : Finset G, A.card ≤ 1000 * B.card ∧
      ∀ u ∈ B, ell ρ z L R u ≤ 1.415 * s ∧ Commute u w := by
  obtain ⟨g, hg, B, hB, hu⟩ := many_reverse_quotients ρ z L hsub hinv hR hs
    (by norm_num : 0 < (1.415 : ℝ)) factor_margin.1.le A hne hA
  refine ⟨B, ?_, fun u h => ⟨(hu u h).1, ?_⟩⟩
  · exact card_bound hB
  · have h' := hf _ (hu u h).2 _ hg
    change u * w = w * u
    simpa [mul_assoc] using congrArg (fun a => g * a * (g⁻¹ * u)) h'

end Six.TraceQuotients
end

section
/- Six/TraceFinal.lean -/
/-!
# The regular representation test at exponent 6.22

Paper.tex lines 2078–2104, with the parameters of line 3228. For a walk
of radius at most n^1.626 on a finite group, a pair farther apart than
n^6.22 gives a single test vector. Some group element displaces it by
more than n^3.59, and the same vector tests every subsequent positive walk.
-/

noncomputable section

namespace Six.TraceFinal

open TraceCommon TraceRegular TraceLog TraceTest Filter WithLp

variable {G : Type*} [Group G] [Fintype G] {n k : ℕ}

/-- The action on the Hilbert direct sum of k copies. -/
abbrev Space (G : Type*) (k : ℕ) := PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ G)

def copies (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    G →* (Space G k →ₗᵢ[ℝ] Space G k) where
  toFun g := (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin k =>
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g))).toLinearIsometry
  map_one' := by
    ext v i j
    change v i ((1 : G)⁻¹ * j) = v i j
    simp
  map_mul' g h := by
    ext v i j
    change v i ((g * h)⁻¹ * j) = v i (h⁻¹ * (g⁻¹ * j))
    simp [mul_assoc]

def D (z : Fin k → EuclideanSpace ℝ G) (g : G) : ℝ :=
  ‖copies G k g (toLp 2 z) - toLp 2 z‖

theorem energy_eq (q : G → ℝ) (z : Fin k → EuclideanSpace ℝ G) :
    energy ρ q z = ∑ g, q g * D z g ^ 2 := by
  simp only [energy, D, PiLp.norm_sq_eq_of_L2]
  rfl

theorem D_mul (z : Fin k → EuclideanSpace ℝ G) (g h : G) :
    D z (g * h) ≤ D z g + D z h := by
  let A := copies G k
  let v : Space G k := toLp 2 z
  change ‖A (g * h) v - v‖ ≤ ‖A g v - v‖ + ‖A h v - v‖
  rw [map_mul, add_comm, ← (A g).norm_map (A h v - v), map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem D_inv (z : Fin k → EuclideanSpace ℝ G) (g : G) :
    D z g⁻¹ = D z g := by
  have h := TraceQuotients.quotient_norm (copies G k) (toLp 2 z) g 1
  rw [mul_one, map_one] at h
  exact h

/-- The size condition for the power comparison, also valid for k equal to
the group order. -/
theorem log_card (hn : 2 ≤ n) (hk : 0 < k) (hcard : (k : ℝ) ≤ (n : ℝ) ^ n) :
    Real.log (2 * (k : ℝ)) ≤ 2 * ((n : ℝ) * Real.log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hnon := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hm := Real.log_le_log (by positivity : (0 : ℝ) < k) hcard
  rw [Real.log_pow] at hm
  linarith only [hm, hlog, mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) hnon]

private theorem movement_bound {N : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hcard : (k : ℝ) ≤ (n : ℝ) ^ n)
    (hl : Real.log n ≤ 1 / 72 * (n : ℝ) ^ (0.001 : ℝ))
    (hN : (n : ℝ) ^ (8.187 : ℝ) ≤ N) :
    scale k N * ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 < 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by linarith
  have h0 : (0 : ℝ) < n := by linarith
  have hN' : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  rw [scale, div_mul_eq_mul_div, div_lt_iff₀ hN']
  calc
    _ ≤ 4 * (2 * ((n : ℝ) * (1 / 72 * (n : ℝ) ^ (0.001 : ℝ)))) *
        ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (log_card hn hk hcard).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl h0.le) (by norm_num))
    _ = 1 / 9 * (n : ℝ) ^ (8.181 : ℝ) := by
      rw [show (8.181 : ℝ) = (0.001 + 1) + 3.59 * (2 : ℕ) by norm_num,
          Real.rpow_add h0, Real.rpow_add_one h0.ne', Real.rpow_mul_natCast h0.le]
      ring
    _ < 2 * (N : ℝ) := by
      have hle := (Real.rpow_le_rpow_of_exponent_le h1
        (by norm_num : (8.181 : ℝ) ≤ 8.187)).trans hN
      linarith only [hle, hN']

theorem large_displacement {N : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hcard : (k : ℝ) ≤ (n : ℝ) ^ n)
    (hl : Real.log n ≤ 1 / 72 * (n : ℝ) ^ (0.001 : ℝ))
    (hN : (n : ℝ) ^ (8.187 : ℝ) ≤ N)
    (z : Fin k → EuclideanSpace ℝ G) (hu : scale k N * energy ρ (uniform G) z = 2) :
    ∃ g : G, (n : ℝ) ^ (3.59 : ℝ) < D z g := by
  by_contra! h
  have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN' : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN)
  have he : energy ρ (uniform G) z ≤ ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 := by
    rw [energy_eq]
    calc
      _ ≤ ∑ g : G, uniform G g * ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (show 0 ≤ D z g from norm_nonneg _) (h g) 2)
          (by unfold uniform; positivity)
      _ = _ := by rw [← Finset.sum_mul, mass_uniform, one_mul]
  have hlt := (mul_le_mul_of_nonneg_left he (scale_pos hk hN').le).trans_lt
    (movement_bound hn hk hcard hl hN)
  exact hlt.ne hu


private theorem eventually_log : ∀ᶠ n : ℕ in atTop,
    Real.log n ≤ 1 / 72 * (n : ℝ) ^ (0.001 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).bound
    (by norm_num : (0 : ℝ) < 1 / 72)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (0.001 : ℝ))] at hn
  exact (le_abs_self _).trans hn

/-- A single z detects every subsequent walk meeting the return bound. -/
theorem eventually_test : ∀ᶠ n : ℕ in atTop,
    ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G],
    (Fintype.card G : ℝ) ≤ (n : ℝ) ^ n →
    ∀ (p : G → ℝ), (∑ g, p g) = 1 → (K p).PosSemidef → (∀ g, 0 ≤ p g) →
    ∀ (d : G → G → ℝ), (∀ i, d i i = 0) → (∀ i j l, d i l ≤ d i j + d j l) →
    (∀ i j, p (i * j⁻¹) ≠ 0 → d i j ≤ (n : ℝ) ^ (1.626 : ℝ)) →
    (∃ i j, (n : ℝ) ^ (6.22 : ℝ) < d i j) →
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card G ∧ ∃ z : Fin k → EuclideanSpace ℝ G,
      energy ρ p z ≤ 1 ∧ (∃ g : G, (n : ℝ) ^ (3.59 : ℝ) < D z g) ∧
      ∀ (q : G → ℝ) (M : ℕ) (s : ℝ), (∑ g, q g) = 1 → (K q).PosSemidef →
        (n : ℝ) * Real.log n ≤ M → (Fintype.card G : ℝ) * (K q ^ M) 1 1 ≤ 3 / 2 →
        energy ρ q z ≤ s ^ 2 → (n : ℝ) ^ (8.187 : ℝ) ≤ 6 * s ^ 2 * M := by
  filter_upwards [eventually_ge_atTop 2, eventually_log] with n hn hl
  intro G _ _ _ hcard p hp hW hpos d hd ht hstep hfar
  let N := ⌈(n : ℝ) ^ (8.187 : ℝ)⌉₊
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < n := by linarith only [hn']
  have hN : (n : ℝ) ^ (8.187 : ℝ) ≤ N := Nat.le_ceil _
  have hN' : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN)
  obtain ⟨i, j, hij⟩ := hfar
  have hlarge := trace_of_far_pair p hp hW hn hN' hcard hpos hd ht hstep (by positivity)
    ⟨i, j, (TraceCutoff.cutoff_lt hn' hl).trans hij⟩
  obtain ⟨k, hk, hk', z, hz, hu, htest⟩ := regular_test p hp hW hN' hlarge
  refine ⟨k, hk, hk', z, hz, large_displacement hn hk
    ((Nat.cast_le.mpr hk').trans hcard) hl hN z hu, ?_⟩
  intro q M s hq hY hM hret hs
  have hM' : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le
    (mul_pos hp' (Real.log_pos (by linarith only [hn']))) hM)
  exact hN.trans (htest q M s hq hY hM' hret hs ((log_card hn Fintype.card_pos hcard).trans
    (mul_le_mul_of_nonneg_left hM (by norm_num))))

end Six.TraceFinal
end
end

section
/- Six/Obstruction.lean -/
/-! The two obstructions of §17 for an arbitrary symmetric generating alphabet.
The scale, displacement, and collision estimates all refer to the same vector.
The Cayley distance on inverses makes the kernel convention agree with the
right-invariant word distance. -/
noncomputable section
open Equiv Real GroupDiameter Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple Filter
namespace Six.OnAlt
open PowerPrice TraceRegular TraceCommon TraceFinal
variable {n k : ℕ}

abbrev Vector (n k : ℕ) := Fin k → EuclideanSpace ℝ (A n)
def Energy (z : Vector n k) (μ : Law (A n)) : ℝ := energy ρ μ.mass z

/-- The same functional tests every later walk, whether or not the laws commute. -/
structure Barrier (p : Law (A n)) (z : Vector n k) : Prop where
  small : Energy z p ≤ 1
  large : ∃ g : A n, (n:ℝ) ^ (3.59:ℝ) < D z g
  test : ∀ {μ : Law (A n)} {x a d : ℝ}, Test (extend μ) x a →
    (K μ.mass).PosSemidef → Energy z μ ≤ ((n:ℝ)^(d+0.0001))^2 →
    6.219 ≤ 1.626 + d + CostOpening.P x + (a-x)/2

def Obstruction (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(6.22:ℝ) < diam S →
    ∀ (p : Law (A n)), (K p.mass).PosSemidef →
      (∀ g, p.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(1.626:ℝ))) →
      ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card (A n) ∧ ∃ z : Vector n k, Barrier p z

theorem obstruction : ∀ᶠ n : ℕ in atTop, Obstruction n := by
  filter_upwards [Diameter250.eventually_room, returns, eventually_test] with n hn rates test
  intro S gen bad p hp support
  cases subsingleton_or_nontrivial (A n) with
  | inl trivialG =>
    rw [diam, SimpleGraph.diam_eq_zero.mpr (.inr trivialG), Nat.cast_zero] at bad
    exact ((rpow_nonneg (Nat.cast_nonneg _) _).not_gt bad).elim
  | inr nt =>
    let Γ := SimpleGraph.mulCayley (S : Set (A n))
    let d := fun i j : A n => (Γ.dist i⁻¹ j⁻¹ : ℝ)
    have hc : Γ.Connected := Vtlean.FiniteSimple.connected gen
    have diag : ∀ i, d i i = 0 := by intro i; simp [d]
    have tri : ∀ i j l, d i l ≤ d i j + d j l := by
      intro i j l
      unfold d
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr hc.dist_triangle
    have step : ∀ i j, p.mass (i * j⁻¹) ≠ 0 → d i j ≤ (n:ℝ)^(1.626:ℝ) := by
      intro i j h
      apply (dist_iff gen i⁻¹ j⁻¹ (by positivity : 0 ≤ (n:ℝ)^(1.626:ℝ))).mpr
      rw [inv_inv]
      exact support _ h
    have far : ∃ i j, (n:ℝ)^(6.22:ℝ) < d i j := by
      obtain ⟨i,j,h⟩ := SimpleGraph.exists_dist_eq_diam (G := Γ)
      refine ⟨i⁻¹,j⁻¹,?_⟩
      unfold d
      rw [inv_inv, inv_inv,h]
      exact bad
    have hn2 : 2 ≤ n := by have := hn.size; omega
    have card : (Fintype.card (A n):ℝ) ≤ (n:ℝ)^n := by
      have h : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast (Nat.factorial_le_pow n)
      linarith only [h,twice hn2,Nat.cast_nonneg (α := ℝ) (Fintype.card (A n))]
    obtain ⟨k,hk,hd,z,lo,hi,estimate⟩ := test card p.mass p.sum_mass hp
      p.mass_nonneg d diag tri step far
    refine ⟨k,hk,hd,z,lo,hi,?_⟩
    intro μ x a b hit psd h
    obtain ⟨M,_,long,short,small⟩ := small_return hn2 rates hit
    exact obstruct hn short (estimate μ.mass M _ μ.sum_mass psd long small h)

end Six.OnAlt
#print axioms Six.OnAlt.obstruction
end
end

section
/- Six/BlockNext.lean -/
/-! Starting a power block partway through. The parameters are from paper.tex
2741–2759, with the fourth interval extended to 0.125 as in 3244–3246. -/

namespace Six.BlockNext

noncomputable section

def d : Fin 4 → ℕ := ![128, 32, 8, 4]
def M : Fin 4 → ℕ := ![131072, 512, 64, 24]
def S : Fin 4 → ℝ := ![32.22, 4.04, 2.9, 2.55]
def D : Fin 4 → ℝ := ![15, 14, 7.5, 5.75]
def B : Fin 4 → ℝ := ![0.0482, 0.056, 0.0631, 0.0696]
def a : Fin 4 → ℝ := ![0.0964, 0.111, 0.1205, 0.126]
def C : Fin 4 → ℝ := ![1.005, 1.015, 1.055, 1.113]
def nu : Fin 4 → ℝ := ![1.42, 1.168, 1.14, 1.126]

def scale (i j : Fin 4) : ℝ := if i = j then S i else 2 * S i
def copies (i j : Fin 4) : ℕ := M i / (2 * d j)

theorem d_pos (i : Fin 4) : 0 < d i := by fin_cases i <;> decide
theorem d_le (i : Fin 4) : d i ≤ 128 := by fin_cases i <;> decide
theorem d_lt_M (i : Fin 4) : d i < M i := by fin_cases i <;> decide
theorem M_le (i : Fin 4) : M i ≤ 131072 := by fin_cases i <;> decide
theorem S_pos (i : Fin 4) : 0 < S i := by fin_cases i <;> norm_num [S]
theorem D_pos (i : Fin 4) : 0 < D i := by fin_cases i <;> norm_num [D]
theorem B_pos (i : Fin 4) : 0 < B i := by fin_cases i <;> norm_num [B]
theorem C_pos (i : Fin 4) : 0 < C i := by fin_cases i <;> norm_num [C]
theorem scale_pos (i j : Fin 4) : 0 < scale i j := by
  have hs := S_pos i
  unfold scale
  split <;> positivity

variable {i j : Fin 4}

/-- Every nondecreasing pair of rows works, even if a row is skipped. -/
theorem copies_exact (hij : i ≤ j) : copies i j * (2 * d j) = M i := by
  fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)

theorem cost_lt (hij : i ≤ j) :
    (M i : ℝ) / (d i * scale i j ^ 2) + 2.415 / D j ^ 2 < 0.999 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | norm_num [M, d, scale, S, D]

/-- Lines 2785–2796. There are two copies of the previous walk raised to
`copies i j`. Use `k = 2.415` for the quadratic form and `k = 2` for length. -/
theorem scaled_cost (hij : i ≤ j) {s k : ℝ} (hs : 0 < s) (hk : k ≤ 2.415) :
    2 * (copies i j : ℝ) * (s ^ 2 / d i) +
      k * ((scale i j * s) ^ 2 / (D j ^ 2 * d j)) <
        0.999 * ((scale i j * s) ^ 2 / d j) := by
  have hdi : 0 < (d i : ℝ) := by exact_mod_cast d_pos i
  have hdj : 0 < (d j : ℝ) := by exact_mod_cast d_pos j
  have hD := D_pos j
  have hS := scale_pos i j
  have hM : (copies i j : ℝ) * (2 * (d j : ℝ)) = M i := by
    exact_mod_cast copies_exact hij
  have hcost : (M i : ℝ) / (d i * scale i j ^ 2) + k / D j ^ 2 < 0.999 :=
    lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right hk (sq_nonneg _))) (cost_lt hij)
  have hmul := mul_lt_mul_of_pos_right hcost
    (show 0 < (scale i j * s) ^ 2 / d j by positivity)
  rw [← hM] at hmul
  convert hmul using 1
  field_simp

/-- Ordinary length allows the smaller coefficient 2 in the uniform term. -/
theorem ordinary_length (hij : i ≤ j) {s R prev nxt : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hprev : prev ≤ R * (s ^ 2 / d i))
    (hadd : nxt ≤ 2 * (copies i j : ℝ) * prev +
      2 * R * ((scale i j * s) ^ 2 / (D j ^ 2 * d j))) :
    nxt ≤ R * ((scale i j * s) ^ 2 / d j) := by
  have hz : 0 ≤ (scale i j * s) ^ 2 / d j := by positivity
  have hk := scaled_cost hij hs (show (2 : ℝ) ≤ 2.415 by norm_num)
  have hk' := mul_le_mul_of_nonneg_left
    (show 2 * (copies i j : ℝ) * (s ^ 2 / d i) +
      2 * ((scale i j * s) ^ 2 / (D j ^ 2 * d j)) ≤ (scale i j * s) ^ 2 / d j
      by linarith only [hk, hz]) hR
  have hm := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 2 * (copies i j : ℝ) by positivity)
  linarith only [hadd, hk', hm]

/-- Lines 2789–2791. The displacement cutoff on individual words suffices
through the last of the tested powers, taking `k = n^0.001`. -/
theorem support_radius (i : Fin 4) {s k : ℝ} (hs : 0 ≤ s) (hk : 262144 ≤ k) :
    2 * (M i : ℝ) * (s * k / Real.sqrt (d i)) ≤ s * k ^ 2 := by
  have hk0 : 0 ≤ k := by linarith
  have hd : (1 : ℝ) ≤ d i := by exact_mod_cast d_pos i
  have hsq : 1 ≤ Real.sqrt (d i) := by simpa using Real.sqrt_le_sqrt hd
  have hM : (M i : ℝ) ≤ 131072 := by exact_mod_cast M_le i
  calc
    _ ≤ k * (s * k) := mul_le_mul (by linarith only [hk, hM])
      (div_le_self (by positivity) hsq) (by positivity) hk0
    _ = _ := by ring

/-- Lines 2797–2803. Bernoulli's inequality absorbs the loss from conditioning
a product of `2 * d i` laws, uniformly over the four rows. -/
theorem conditioned_trace (i : Fin 4) {p F η : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hη : 384 * (1 - p) ≤ η)
    (hcount : p ^ (2 * d i) * F ≤ 3 / 2 - η) : F ≤ 3 / 2 := by
  have hbern := one_add_mul_sub_le_pow (show -1 ≤ p from by linarith) (2 * d i)
  have hd : ((2 * d i : ℕ) : ℝ) ≤ 256 := by
    exact_mod_cast (show 2 * d i ≤ 256 from by have := d_le i; omega)
  apply le_of_mul_le_mul_left _ (pow_pos hp (2 * d i))
  linarith only [hη, hcount, hbern, mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hp1)]

/-- The volume surplus from line 2783 absorbs the normalization of the
conditioned law. Here `T = t_j * log n`, and the left side is its squared mass
at the identity after convolution with its reverse. -/
theorem conditioned_atom (i : Fin 4) {α : Type*} [Fintype α]
    {p E T : ℝ} (hp : 0.9999 ≤ p) (hT : 2 ≤ T)
    (hE : (nu i + 0.0001) * T ≤ E)
    (Z : α → ℝ) (hz : ∀ x, 0 ≤ Z x) (hz1 : ∑ x, Z x = 1)
    (he : ∀ x, p * Z x ≤ Real.exp (-E)) :
    ∑ x, Z x ^ 2 ≤ Real.exp (-(nu i * T)) := by
  have hvol : 1 ≤ p * Real.exp (E - nu i * T) := by
    have ht := Real.add_one_le_exp (E - nu i * T)
    have hu : 1.0002 ≤ Real.exp (E - nu i * T) := by linarith
    have := mul_le_mul hp hu (by norm_num : (0 : ℝ) ≤ 1.0002)
      (by linarith : 0 ≤ p)
    linarith
  have hbound (x : α) : Z x ≤ Real.exp (-(nu i * T)) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < p)
    refine (he x).trans ?_
    have h := mul_le_mul_of_nonneg_right hvol (Real.exp_pos (-E)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, show E - nu i * T + -E = -(nu i * T) by ring] at h
    exact h
  calc
    ∑ x, Z x ^ 2 ≤ ∑ x, Z x * Real.exp (-(nu i * T)) := by
      apply Finset.sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hbound x) (hz x)
    _ = _ := by rw [← Finset.sum_mul, hz1, one_mul]

end

end Six.BlockNext
end

section
/- Six/BlockHarm.lean -/
/-!
# Logarithmic gain from the tuple recursion

The recurrence in lines 2751–2756 of the paper starts at power `d`.  The sum
in lines 2772–2778 is a lower bound for the logarithmic gain, after scaling
by the parameter β.  Rounding each tuple size upwards preserves the bound.
-/

namespace Six.BlockHarm

open Finset

noncomputable def gain (d M : ℕ) (B : ℝ) : ℝ :=
  ∑ i ∈ Ioc d M, (1 / (i : ℝ) - B / (2 * (i : ℝ) ^ 2))

theorem gain_succ {d i : ℕ} (hdi : d ≤ i) (B : ℝ) :
    gain d (i + 1) B = gain d i B +
      (1 / ((i : ℝ) + 1) - B / (2 * ((i : ℝ) + 1) ^ 2)) := by
  unfold gain
  rw [sum_Ioc_succ_top hdi, Nat.cast_succ]

/-- The quadratic logarithm estimate of Shared/LinearAlgebra/Estimates.lean,
deduced directly from Mathlib's rational lower bound. -/
theorem log_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_nonneg hx 3]

theorem step_gain {B β r : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B) (hr : 0 < r) :
    β * (1 / r - B / (2 * r ^ 2)) ≤ Real.log (1 + β / r) := by
  refine le_trans ?_ (log_lower (div_nonneg hb hr.le))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hbB hb]

theorem block_growth {d M : ℕ} {B β : ℝ} {t : ℕ → ℝ}
    (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B) (ht : 0 < t d)
    (hstep : ∀ i, d ≤ i → i < M → (1 + β / ((i : ℝ) + 1)) * t i ≤ t (i + 1)) :
    β * gain d M B ≤ Real.log (t M) - Real.log (t d) := by
  suffices ∀ k, d ≤ k → k ≤ M → 0 < t k ∧
      β * gain d k B ≤ Real.log (t k) - Real.log (t d) from
    (this M hdM le_rfl).2
  intro k hdk
  induction hdk with
  | refl =>
    intro _
    exact ⟨ht, by simp [gain]⟩
  | @step i hdi ih =>
    intro hi
    obtain ⟨hip, hig⟩ := ih ((Nat.le_succ i).trans hi)
    have hp : 0 < 1 + β / ((i : ℝ) + 1) := by positivity
    have hnext := hstep i hdi hi
    refine ⟨lt_of_lt_of_le (mul_pos hp hip) hnext, ?_⟩
    have hlog := Real.log_le_log (mul_pos hp hip) hnext
    rw [Real.log_mul hp.ne' hip.ne'] at hlog
    rw [gain_succ hdi, mul_add]
    linarith only [hig, hlog, step_gain hb hbB (show 0 < (i : ℝ) + 1 by positivity)]

theorem block_growth_ceil {d M : ℕ} {B β : ℝ} {t : ℕ → ℕ}
    (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B) (ht : 0 < t d)
    (hstep : ∀ i, d ≤ i → i < M →
      t (i + 1) = ⌈(1 + β / ((i : ℝ) + 1)) * (t i : ℝ)⌉₊) :
    β * gain d M B ≤ Real.log (t M) - Real.log (t d) := by
  apply block_growth (t := fun i => (t i : ℝ)) hdM hb hbB (Nat.cast_pos.mpr ht)
  intro i hdi hi
  rw [hstep i hdi hi]
  exact Nat.le_ceil _

end Six.BlockHarm
end

section
/- Six/BlockGain.lean -/
/-!
# Lower bounds for the four block gains

The inequality at lines 2775–2778 of the paper uses the four rows of lines
2742–2749.  The trapezoidal bound for `1/x` controls the longer blocks.
On the two shorter blocks we evaluate only small rational sums.
-/

namespace Six.BlockGain

open Finset Six.BlockHarm

/-- The logarithm estimate from Shared/LinearAlgebra/Estimates.lean. -/
private theorem log_trapezoid {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 :=
  (Real.self_le_sinh_iff.2 (Real.log_nonneg hx)).trans (Real.sinh_log (by linarith)).le

theorem gain_step_lower {x B : ℝ} (hx : 0 < x) (hB : 0 ≤ B) :
    Real.log (x + 1) - Real.log x - ((1 + B) / 2) * (1 / x - 1 / (x + 1)) ≤
      1 / (x + 1) - B / (2 * (x + 1) ^ 2) := by
  rw [← Real.log_div (by positivity) hx.ne']
  have h := log_trapezoid (x := (x + 1) / x) ((le_div_iff₀ hx).mpr (by linarith))
  refine le_trans (sub_le_sub_right h _) ?_
  rw [inv_div]
  field_simp
  linarith

theorem gain_lower {d M : ℕ} {B : ℝ} (hd : 0 < d) (hdM : d ≤ M) (hB : 0 ≤ B) :
    Real.log ((M : ℝ) / d) - ((1 + B) / 2) * (1 / (d : ℝ) - 1 / (M : ℝ)) ≤
      gain d M B := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  induction hdM with
  | refl => simp [div_self hd'.ne', gain]
  | @step i hdi ih =>
    have hi : 0 < (i : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdi)
    rw [Real.log_div hi.ne' hd'.ne'] at ih
    rw [gain_succ hdi, Nat.cast_succ, Real.log_div (by positivity) hd'.ne']
    linarith only [ih, gain_step_lower hi hB]

theorem gain_third : Real.log 2 + 1.3295 ≤ gain 8 64 0.0631 := by
  have split : gain 8 64 0.0631 = gain 8 32 0.0631 + gain 32 64 0.0631 :=
    (sum_Ioc_consecutive _ (show 8 ≤ 32 by decide) (show 32 ≤ 64 by decide)).symm
  have first : (1.3379 : ℝ) ≤ gain 8 32 0.0631 := by
    unfold gain
    rw [show Ioc 8 32 = Ico 9 33 from rfl, sum_Ico_eq_sum_range]
    norm_num
  have last := gain_lower (d := 32) (M := 64) (B := 0.0631)
    (by decide) (by decide) (by norm_num)
  rw [split]
  norm_num at last
  linarith only [first, last]

theorem gain_fourth : (1.6863 : ℝ) ≤ gain 4 24 0.0696 := by
  unfold gain
  rw [show Ioc 4 24 = Ico 5 25 from rfl, sum_Ico_eq_sum_range]
  norm_num

end Six.BlockGain
end

section
/- Six/BlockPhi.lean -/
/-! Finite increments of the radius potential, paper.tex 1749–1761 and 3264–3267. -/

namespace Six.BlockPhi

/-- The potential follows the logarithm up to the cutoff, then its tangent. -/
noncomputable def phi (c x : ℝ) : ℝ :=
  Real.log (min x c) + max (x / c - 1) 0

variable {c x y : ℝ}

theorem phi_eq_log (hc : 0 < c) (hxc : x ≤ c) : phi c x = Real.log x := by
  have h : x / c ≤ 1 := (div_le_iff₀ hc).2 (by rwa [one_mul])
  rw [phi, min_eq_left hxc, max_eq_right (sub_nonpos.mpr h), add_zero]

theorem phi_eq_linear (hc : 0 < c) (hcx : c ≤ x) :
    phi c x = Real.log c + (x / c - 1) := by
  have h : 1 ≤ x / c := (le_div_iff₀ hc).2 (by rwa [one_mul])
  rw [phi, min_eq_right hcx, max_eq_left (sub_nonneg.mpr h)]

private theorem log_bounds (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x ∧
    Real.log y - Real.log x ≤ (y - x) / x := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    rw [sub_div, div_self hy.ne']
    linarith only [h]
  · rw [← Real.log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)

/-- The two endpoint rectangles bound every increment, even across the cutoff. -/
theorem phi_bounds (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / min y c ≤ phi c y - phi c x ∧
    phi c y - phi c x ≤ (y - x) / min x c := by
  rcases le_total y c with hyc | hcy
  · have hxc := hxy.trans hyc
    rw [min_eq_left hyc, min_eq_left hxc, phi_eq_log hc hyc, phi_eq_log hc hxc]
    exact log_bounds hx (hx.trans_le hxy)
  rw [min_eq_right hcy, phi_eq_linear hc hcy]
  rcases le_total c x with hcx | hxc
  · rw [min_eq_right hcx, phi_eq_linear hc hcx, sub_div]
    constructor <;> linarith
  rw [min_eq_left hxc, phi_eq_log hc hxc]
  obtain ⟨hl, hu⟩ := log_bounds hx hc
  have hr := div_le_div_of_nonneg_left (sub_nonneg.mpr hcy) hx hxc
  rw [sub_div, div_self hc.ne'] at hl
  rw [sub_div, div_self hx.ne'] at hu
  simp only [sub_div, div_self hc.ne'] at hr
  constructor
  · rw [sub_div]
    linarith only [hl]
  · rw [sub_div, div_self hx.ne']
    linarith only [hu, hr]

theorem phi_lower (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / min y c ≤ phi c y - phi c x :=
  (phi_bounds hc hx hxy).1

theorem phi_upper (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    phi c y - phi c x ≤ (y - x) / min x c :=
  (phi_bounds hc hx hxy).2

theorem phi_mono (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    phi c x ≤ phi c y :=
  sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr hxy)
    (le_min (hx.le.trans hxy) hc.le)).trans (phi_lower hc hx hxy))

/-- The left rectangle loses at most a factor of 1 + δ / a for a step of size
at most δ starting above a. This gives an explicit mesh error in line 1761. -/
theorem phi_rect {a δ : ℝ} (hc : 0 < c) (ha : 0 < a) (hax : a ≤ x)
    (hxy : x ≤ y) (hδ : y - x ≤ δ) :
    (y - x) / min x c ≤ (1 + δ / a) * (phi c y - phi c x) := by
  have hx := ha.trans_le hax
  have hd := div_nonneg ((sub_nonneg.mpr hxy).trans hδ) ha.le
  have hm : min y c ≤ (1 + δ / a) * min x c := by
    rcases le_total x c with hxc | hcx
    · rw [min_eq_left hxc, add_mul, one_mul]
      have h := mul_le_mul_of_nonneg_left hax hd
      rw [div_mul_cancel₀ _ ha.ne'] at h
      exact (min_le_left y c).trans (by linarith only [h, hδ])
    · rw [min_eq_right hcx, add_mul, one_mul]
      exact (min_le_right y c).trans (le_add_of_nonneg_right (mul_nonneg hd hc.le))
  apply (div_le_iff₀ (lt_min hx hc)).2
  calc
    y - x ≤ (phi c y - phi c x) * min y c :=
      (div_le_iff₀ (lt_min (hx.trans_le hxy) hc)).1 (phi_lower hc hx hxy)
    _ ≤ (phi c y - phi c x) * ((1 + δ / a) * min x c) :=
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (phi_mono hc hx hxy))
    _ = _ := by ring

/-- On the positive range bounded below by a, a forward error of δ can
raise the potential by at most δ / a. A backward error costs nothing. -/
theorem phi_error {a δ : ℝ} (ha : 0 < a) (hac : a ≤ c) (hax : a ≤ x)
    (hay : a ≤ y) (hδ : 0 ≤ δ) (hstep : y - x ≤ δ) : phi c y - phi c x ≤ δ / a := by
  rcases le_total x y with hxy | hyx
  · calc
      phi c y - phi c x ≤ (y - x) / min x c :=
        phi_upper (ha.trans_le hac) (ha.trans_le hax) hxy
      _ ≤ (y - x) / a :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) ha (le_min hax hac)
      _ ≤ δ / a := div_le_div_of_nonneg_right hstep ha.le
  · exact (sub_nonpos.mpr (phi_mono (ha.trans_le hac) (ha.trans_le hay) hyx)).trans
      (div_nonneg hδ ha.le)

/-- The finite endpoint allowance in lines 1761, 2775–2779 and 3264–3267.
The calculation permits an initial undershoot as well as a final overshoot. -/
theorem phi_overshoot {c l h x y a δ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hal : a ≤ l) (hax : a ≤ x) (hlh : l ≤ h) (hxy : x ≤ y) (hδ : 0 ≤ δ)
    (hleft : l - x ≤ δ) (hright : y - h ≤ δ) :
    phi c y - phi c x ≤ (phi c h - phi c l) + 2 * (δ / a) := by
  linarith only [phi_error ha hac hax hal hδ hleft,
    phi_error ha hac (hal.trans hlh) (hax.trans hxy) hδ hright]

end Six.BlockPhi
end

section
/- Six/BlockLog.lean -/
/-! The four multipliers from paper.tex 2741–2746, used also at lines 3244–3267.
Upper bounds use the tangent to log at 32, 4, 72/25 and 5/2 respectively. -/

namespace Six.BlockLog

open Real

private lemma tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + (x / a - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  exact sub_le_iff_le_add'.mp h

theorem first : log 32.22 ≤ 3.472611 := by
  have h := tangent (x := 32.22) (a := 2^5) (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

theorem second : log 4.04 ≤ 1.396295 := by
  have h := tangent (x := 4.04) (a := 2^2) (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

theorem third : log 2.9 ≤ 1.064735 := by
  have h := tangent (x := 2.9) (a := 2^3 * 3^2 / 5^2) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

theorem fourth : log 2.55 ≤ 0.936291 := by
  have h := tangent (x := 2.55) (a := 5 / 2) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  norm_num at h
  linarith only [h, Real.log_five_lt_d9, Real.log_two_gt_d9]

end Six.BlockLog
end

section
/- Six/BlockStep.lean -/
/-! The integrated cost in paper.tex 2751–2779 and 3244–3267. -/

namespace Six.Block

open Real BlockNext BlockHarm BlockPhi

noncomputable section

def cutoff (r : Fin 4) (ρ : ℝ) := B r * ρ / 0.499
def beta (r : Fin 4) (ρ x : ℝ) := min (0.499 * x / ρ) (B r)
def level (L : ℝ) (t : ℕ) := log t / L

def Powers (r : Fin 4) (ρ x : ℝ) (t : ℕ → ℕ) : Prop :=
  ∀ i, d r ≤ i → i < M r →
    t (i + 1) = ⌈(1 + beta r ρ x / ((i : ℝ) + 1)) * (t i : ℝ)⌉₊

theorem cutoff_pos {ρ : ℝ} (r : Fin 4) (hρ : 0 < ρ) : 0 < cutoff r ρ :=
  div_pos (mul_pos (B_pos r) hρ) (by norm_num)

theorem beta_eq {ρ : ℝ} (r : Fin 4) (x : ℝ) (hρ : 0 < ρ) :
    beta r ρ x = 0.499 / ρ * min x (cutoff r ρ) := by
  have hp : 0 ≤ 0.499 / ρ := by positivity
  rw [mul_min_of_nonneg _ _ hp, beta, cutoff]
  congr 1 <;> field_simp

theorem log_S_pos (r : Fin 4) : 0 < log (S r) := by
  apply Real.log_pos
  fin_cases r <;> norm_num [S]

theorem log_S_le (r : Fin 4) : log (S r) ≤ 4 := by
  fin_cases r
  · exact BlockLog.first.trans (by norm_num)
  · exact BlockLog.second.trans (by norm_num)
  · exact BlockLog.third.trans (by norm_num)
  · exact BlockLog.fourth.trans (by norm_num)

theorem one_le_C (r : Fin 4) : 1 ≤ C r := by fin_cases r <;> norm_num [C]

/-- All four parameter sets have enough slack to absorb the error from
integrating the left rectangle. -/
theorem gain_margin (r : Fin 4) :
    1.00005 * log (S r) ≤ C r * 0.499 * gain (d r) (M r) (B r) := by
  fin_cases r
  · change 1.00005 * log 32.22 ≤ 1.005 * 0.499 * gain 128 131072 0.0482
    have g := BlockGain.gain_lower (d := 128) (M := 131072) (B := 0.0482)
      (by decide) (by decide) (by norm_num)
    rw [show ((131072 : ℕ) : ℝ) / (128 : ℕ) = 2^10 by norm_num, Real.log_pow] at g
    norm_num at g
    linarith only [g, Real.log_two_gt_d9, BlockLog.first]
  · change 1.00005 * log 4.04 ≤ 1.015 * 0.499 * gain 32 512 0.056
    have g := BlockGain.gain_lower (d := 32) (M := 512) (B := 0.056)
      (by decide) (by decide) (by norm_num)
    rw [show ((512 : ℕ) : ℝ) / (32 : ℕ) = 2^4 by norm_num, Real.log_pow] at g
    norm_num at g
    linarith only [g, Real.log_two_gt_d9, BlockLog.second]
  · change 1.00005 * log 2.9 ≤ 1.055 * 0.499 * gain 8 64 0.0631
    linarith only [BlockGain.gain_third, Real.log_two_gt_d9, BlockLog.third]
  · change 1.00005 * log 2.55 ≤ 1.113 * 0.499 * gain 4 24 0.0696
    linarith only [BlockGain.gain_fourth, BlockLog.fourth]

/-- The comparison also holds when x and y straddle the cutoff. -/
private theorem covered {c x y q w : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hq : 0 < q) (hw : 0 < w)
    (hsmall : 1.00005 * q ≤ 0.00005 * w)
    (hstep : 1.00005 * q * min x c ≤ w * (y - x)) :
    x < y ∧ q ≤ w * (phi c y - phi c x) := by
  have hm := lt_min hx hc
  have hpos : 0 < y - x :=
    pos_of_mul_pos_right ((mul_pos (by positivity) hm).trans_le hstep) hw.le
  have hxy := sub_pos.mp hpos
  have hmin : min y c ≤ min x c + (y - x) := by
    rcases le_total x c with h | h
    · rw [min_eq_left h]
      exact (min_le_left y c).trans (by linarith)
    · rw [min_eq_right h]
      exact (min_le_right y c).trans (le_add_of_nonneg_right hpos.le)
  have hp : q * min y c ≤ w * (y - x) := by
    have a := mul_le_mul_of_nonneg_left hmin hq.le
    have b := mul_le_mul_of_nonneg_right hsmall hpos.le
    linarith only [a,b,hstep]
  refine ⟨hxy, ?_⟩
  calc
    q ≤ w * ((y - x) / min y c) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (lt_min (hx.trans hxy) hc)).2 hp
    _ ≤ _ := mul_le_mul_of_nonneg_left (phi_lower hc hx hxy.le) hw.le

theorem step {r : Fin 4} {L ρ x : ℝ} {t : ℕ → ℕ}
    (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hx : 0 < x)
    (hstart : x = level L (t (d r))) (ht : 0 < t (d r)) (hp : Powers r ρ x t) :
    x < level L (t (M r)) ∧
    log (S r) / L ≤ C r * ρ *
      (phi (cutoff r ρ) (level L (t (M r))) - phi (cutoff r ρ) x) := by
  have hL' : 0 < L := by linarith only [hL]
  have hρ' : 0 < ρ := by linarith only [hρ]
  have hw := mul_pos (C_pos r) hρ'
  apply covered (cutoff_pos r hρ') hx (div_pos (log_S_pos r) hL') hw
  · rw [← mul_div_assoc, div_le_iff₀ hL']
    have hw' : 0.5 ≤ C r * ρ := hρ.trans (le_mul_of_one_le_left hρ'.le (one_le_C r))
    linarith only [log_S_le r, mul_le_mul hw' hL (by norm_num) hw.le]
  · have hb : 0 ≤ beta r ρ x :=
      le_min (by positivity) (B_pos r).le
    have hgr := block_growth_ceil (d_lt_M r).le hb (min_le_right _ _) ht hp
    rw [beta_eq r x hρ'] at hgr
    have hmin := lt_min hx (cutoff_pos r hρ')
    calc
      _ = 1.00005 * log (S r) * min x (cutoff r ρ) / L := by ring
      _ ≤ C r * 0.499 * gain (d r) (M r) (B r) * min x (cutoff r ρ) / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (gain_margin r) hmin.le) hL'.le
      _ = C r * ρ * ((0.499 / ρ * min x (cutoff r ρ) *
          gain (d r) (M r) (B r)) / L) := by field_simp
      _ ≤ C r * ρ * ((log (t (M r)) - log (t (d r))) / L) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgr hL'.le) hw.le
      _ = _ := by rw [sub_div, hstart]; rfl

end

end Six.Block
end

section
/- Six/Block.lean -/
/-!
# Integrated radius growth

Paper.tex 2751–2779 and 3244–3267. A run consists of whole power blocks
inside one interval with fixed parameters. The last block may cross the
endpoint, and may double the radius multiplier when the block type changes.
-/

namespace Six.Block

open Real BlockNext BlockPhi

noncomputable section

/-- One block, including the ceiling at each power. -/
def Advance (r : Fin 4) (L ρ x y : ℝ) : Prop :=
  ∃ t : ℕ → ℕ, 0 < t (d r) ∧ x = level L (t (d r)) ∧
    Powers r ρ x t ∧ y = level L (t (M r))

/-- A finite succession of blocks with multiplier S. -/
inductive Run (r : Fin 4) (L ρ x s : ℝ) : ℝ → ℝ → Prop where
  | start : Run r L ρ x s x s
  | more {y z t} (past : Run r L ρ x s y t) (next : Advance r L ρ y z) :
      Run r L ρ x s z (S r * t)

/-- An interval of the table, possibly skipped. The terminal multiplier
is S or 2S. No upper bound on the terminal level z is required. -/
inductive Row (r : Fin 4) (L ρ h x s : ℝ) : ℝ → ℝ → Prop where
  | skip : Row r L ρ h x s x s
  | last {y z t} (j : Fin 4) (past : Run r L ρ x s y t)
      (hy : y < h) (next : Advance r L ρ y z) :
      Row r L ρ h x s z (scale r j * t)

variable {r : Fin 4} {L ρ l h x y s t δ : ℝ}

theorem run_bound (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ)
    (hx : 0 < x) (hs : 0 < s) (run : Run r L ρ x s y t) :
    x ≤ y ∧ 0 < t ∧ log t / L ≤ log s / L +
      C r * ρ * (phi (cutoff r ρ) y - phi (cutoff r ρ) x) := by
  induction run with
  | start => exact ⟨le_rfl, hs, by simp⟩
  | @more y z t past next ih =>
    obtain ⟨u, hu, hy, hp, rfl⟩ := next
    obtain ⟨hxy, ht, hcost⟩ := ih
    obtain ⟨hstep, hprice⟩ := step hL hρ (hx.trans_le hxy) hy hu hp
    refine ⟨hxy.trans hstep.le, mul_pos (S_pos r) ht, ?_⟩
    rw [Real.log_mul (S_pos r).ne' ht.ne', add_div]
    linarith only [hcost, hprice]

theorem log_scale_le (i j : Fin 4) : log (scale i j) ≤ 5 := by
  unfold scale
  split
  · linarith only [log_S_le i]
  · rw [Real.log_mul (by norm_num) (S_pos i).ne']
    linarith only [Real.log_two_lt_d9, log_S_le i]

theorem cutoff_lower (i : Fin 4) (hρ : 0.5 ≤ ρ) : 0.01 ≤ cutoff i ρ := by
  fin_cases i <;> norm_num [cutoff, B] <;> linarith

theorem C_le (i : Fin 4) : C i ≤ 2 := by fin_cases i <;> norm_num [C]

/-- This also covers the first interval when the actual starting exponent
falls short of the tabulated left endpoint by at most δ. -/
theorem row_bound (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hρ' : ρ ≤ 1)
    (hl : 0.01 ≤ l) (hlh : l ≤ h) (hx : 0.01 ≤ x) (hs : 0 < s)
    (hδ : 0 ≤ δ) (hleft : l - x ≤ δ) (row : Row r L ρ h x s y t) :
    x ≤ y ∧ 0 < t ∧ log t / L ≤ log s / L +
      C r * ρ * (phi (cutoff r ρ) h - phi (cutoff r ρ) l) + 5 / L + 200 * δ := by
  have hL' : 0 < L := by linarith only [hL]
  have hw := mul_pos (C_pos r) (show 0 < ρ by linarith only [hρ])
  have ha : (0 : ℝ) < 0.01 := by norm_num
  have hc := cutoff_lower r hρ
  cases row with
  | skip =>
    refine ⟨le_rfl, hs, ?_⟩
    have hphi := sub_nonneg.mpr (phi_mono (ha.trans_le hc) (ha.trans_le hl) hlh)
    linarith only [mul_nonneg hw.le hphi, hδ, show 0 < 5/L by positivity]
  | @last z w u j past hz next =>
    obtain ⟨hxz, hu, hcost⟩ := run_bound hL hρ (ha.trans_le hx) hs past
    have hz' := (ha.trans_le hx).trans_le hxz
    obtain ⟨v, hv, he, hp, rfl⟩ := next
    have hzw := (step hL hρ hz' he hv hp).1
    refine ⟨hxz.trans hzw.le, mul_pos (scale_pos r j) hu, ?_⟩
    have hphi := phi_mono (ha.trans_le hc) hz' hz.le
    have herr := phi_error ha hc hx hl hδ hleft
    rw [show δ / 0.01 = 100 * δ by ring] at herr
    have ht : C r * ρ ≤ 2 :=
      (mul_le_of_le_one_right (C_pos r).le hρ').trans (C_le r)
    have hpay := mul_le_mul_of_nonneg_right ht hδ
    have hprice := div_le_div_of_nonneg_right (log_scale_le r j) hL'.le
    rw [Real.log_mul (scale_pos r j).ne' hu.ne', add_div]
    linarith only [hcost, hprice, hpay, mul_le_mul_of_nonneg_left hphi hw.le,
      mul_le_mul_of_nonneg_left herr hw.le]

theorem row_exact (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hρ' : ρ ≤ 1)
    (hl : 0.01 ≤ l) (hlh : l ≤ h) (hlx : l ≤ x) (hs : 0 < s)
    (row : Row r L ρ h x s y t) :
    log t / L ≤ log s / L +
      C r * ρ * (phi (cutoff r ρ) h - phi (cutoff r ρ) l) + 5 / L := by
  simpa using (row_bound hL hρ hρ' hl hlh (hl.trans hlx) hs le_rfl
    (sub_nonpos.mpr hlx) row).2.2

end

end Six.Block
end

section
/- Six/CostBounds.lean -/
/-! Arithmetic for the finite schedule in paper.tex, lines 3180–3210 and 3244–3307.
Each integral increment and routing weight has its own certificate. The tests here
handle the remaining restrictions and the price inequality by clearing denominators. -/

namespace Six.CostBounds

noncomputable def fee (ρ : ℝ) : ℝ := if ρ < 0.808 then 1 - ρ else 0

/-- One row of the four-block table with the new last endpoint. -/
def Stage (l h B C : ℝ) : Prop :=
  (0.0158 ≤ l ∧ h ≤ 0.055 ∧ B = 0.0482 ∧ C = 1.005) ∨
  (0.055 ≤ l ∧ h ≤ 0.065 ∧ B = 0.056 ∧ C = 1.015) ∨
  (0.065 ≤ l ∧ h ≤ 0.075 ∧ B = 0.0631 ∧ C = 1.055) ∨
  (0.075 ≤ l ∧ h ≤ 0.125 ∧ B = 0.0696 ∧ C = 1.113)

def stageCheck (l h B C : ℕ) : Bool := decide (
  (1580 ≤ l ∧ h ≤ 5500 ∧ B = 482 ∧ C = 1005) ∨
  (5500 ≤ l ∧ h ≤ 6500 ∧ B = 560 ∧ C = 1015) ∨
  (6500 ≤ l ∧ h ≤ 7500 ∧ B = 631 ∧ C = 1055) ∨
  (7500 ≤ l ∧ h ≤ 12500 ∧ B = 696 ∧ C = 1113))

theorem stage_sound {l h B C : ℕ} (ok : stageCheck l h B C = true) :
    Stage (l/100000) (h/100000) (B/10000) (C/1000) := by
  unfold stageCheck at ok
  rcases of_decide_eq_true ok with
    ⟨hl, hh, rfl, rfl⟩ | ⟨hl, hh, rfl, rfl⟩ | ⟨hl, hh, rfl, rfl⟩ | ⟨hl, hh, rfl, rfl⟩
  · left
    rify at hl hh
    norm_num; constructor <;> linarith
  · right; left
    rify at hl hh
    norm_num; constructor <;> linarith
  · right; right; left
    rify at hl hh
    norm_num; constructor <;> linarith
  · right; right; right
    rify at hl hh
    norm_num; constructor <;> linarith

/-- The supply restriction and the error terms for the modified route, lines 2664–2673. -/
structure Limits (l h u ρ e : ℝ) : Prop where
  order : l < h
  target : 0.06 ≤ u
  cap : u ≤ 0.231
  rho_low : 0.524 ≤ ρ
  rho_high : ρ ≤ 0.808
  e_low : 0.175 ≤ e
  e_high : e ≤ 0.4
  supply : u < 2 * (min ρ 0.6156 - 0.00002) - 1
  projection : 0.00016 < l - u * e
  error : u * e < 0.0748
  first : 0.116 < 0.191 - u * e
  second : 0.116 < 1 - 6 * (u * e)
  third : 0.2316 < 0.382 - 2 * (u * e)
  fourth : 0.2316 < 1 - 2 * (u * e)
  supply_margin : u + 0.00005 < 2 * (min ρ 0.6156 - 0.00002) - 1

def limitsCheck (l h u r e : ℕ) : Bool := decide (
  l < h ∧ 600 ≤ u ∧ u ≤ 2310 ∧ 52400 ≤ r ∧ r ≤ 80800 ∧
  175 ≤ e ∧ e ≤ 400 ∧ 10 * u + 100009 < 2 * r ∧
  u * e + 1600 < l * 100 ∧ u * e < 748000)

theorem limits_sound {l h u r e : ℕ} (ok : limitsCheck l h u r e = true) :
    Limits (l/100000) (h/100000) (u/10000) (r/100000) (e/1000) := by
  unfold limitsCheck at ok
  obtain ⟨hl, hu, hv, hr, hs, he, hf, hk, hm, hn⟩ := of_decide_eq_true ok
  rify at hl hu hv hr hs he hf hk hm hn
  have margin : (u:ℝ)/10000 + 0.00005 < 2 * (min ((r:ℝ)/100000) 0.6156 - 0.00002) - 1 := by
    rcases le_total ((r:ℝ)/100000) 0.6156 with hle | hge
    · rw [min_eq_left hle]; norm_num; linarith only [hk]
    · rw [min_eq_right hge]; norm_num; linarith only [hv]
  constructor
  · linarith only [hl]
  · norm_num; linarith only [hu]
  · norm_num; linarith only [hv]
  · norm_num; linarith only [hr]
  · norm_num; linarith only [hs]
  · norm_num; linarith only [he]
  · norm_num; linarith only [hf]
  · linarith only [margin]
  · norm_num; linarith only [hm]
  all_goals first | exact margin | (norm_num; linarith only [hn])

def feeCheck (r b : ℕ) : Bool := decide (
  (r < 80800 ∧ r + b = 100000) ∨ (r = 80800 ∧ b = 0))

theorem fee_sound {r b : ℕ} (ok : feeCheck r b = true) :
    fee (r/100000) = b/100000 := by
  unfold feeCheck at ok
  unfold fee
  rcases of_decide_eq_true ok with ⟨hr, hb⟩ | ⟨rfl, rfl⟩
  · rify at hr hb
    rw [ite_eq_left (by norm_num; linarith only [hr])]
    linarith only [hb]
  · norm_num

def radiusCheck (s t i : ℕ) : Bool := decide (
  718650000 ≤ s ∧ s + i ≤ t ∧ t < 2011000000)

theorem radius_sound {s t i : ℕ} (ok : radiusCheck s t i = true) :
    (0.71865 : ℝ) ≤ s/1000000000 ∧
    (s:ℝ)/1000000000 + i/1000000000 ≤ t/1000000000 ∧
    (t:ℝ)/1000000000 < 2.011 := by
  unfold radiusCheck at ok
  obtain ⟨hs, ht, hm⟩ := of_decide_eq_true ok
  rify at hs ht hm
  norm_num
  exact ⟨by linarith only [hs], by linarith only [ht], by linarith only [hm]⟩

def priceCheck (t b u W L : ℕ) : Bool :=
  let D := 10000 * t + 20000000000 + b * 100000000 + u * W
  decide (D < 25200000000000 ∧
    D * 100000000 + u * 50000000000000000 + 1000001 * L < 4091999000000000000000)

noncomputable def displacement (t b u W : ℝ) : ℝ := t + 0.002 + b + u * W

/-- Convert an upper bound for the logarithm in units of 10⁻¹⁵ into an exit price. -/
theorem price_sound {t b u W L : ℕ} (ok : priceCheck t b u W L = true)
    (hL : Real.log (1 / ((u:ℝ)/10000)) ≤ (L:ℝ)/1000000000000000) :
    let D := displacement (t/1000000000) (b/100000) (u/10000) (W/1000000000)
    D < 2.52 ∧ 1.626 + D +
       (0.500001 + (u:ℝ)/10000 / 2 + 1.000001 * Real.log (1 / ((u:ℝ)/10000))) < 6.218 := by
  unfold priceCheck at ok
  dsimp only at ok
  obtain ⟨hd, hp⟩ := of_decide_eq_true ok
  rify at hd hp
  dsimp only [displacement]
  constructor
  · norm_num; linarith only [hd]
  · norm_num at hL ⊢
    linarith only [hp, hL]

end Six.CostBounds
end

section
/- Six/CostPhi.lean -/
/-!
The transition cost in short-conjugates.tex, lines 3261–3298.
The numerator and denominator below are homogeneous polynomials in the
sum and difference of the two clipped endpoints. The ratio of the endpoints
is close to one, so three terms of the logarithm series suffice.
-/

namespace Six.CostPhi

noncomputable abbrev phi := Six.BlockPhi.phi

private def num (a b : ℕ) : ℕ :=
  let x := a - b
  let y := a + b
  30*x*y^6 + 10*x^3*y^4 + 6*x^5*y^2 + 60*x^7

private def den (a b : ℕ) : ℕ := 15*(a+b)^7

private theorem log_bound {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) (hhi : a ≤ 3*b) :
    Real.log ((a : ℝ) / b) ≤ (num a b : ℝ) / den a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hle' : (b : ℝ) ≤ a := by exact_mod_cast hle
  have hhi' : (a : ℝ) ≤ 3*b := by exact_mod_cast hhi
  have hy : 0 < (a : ℝ) + b := by positivity
  let t := ((a : ℝ) - b) / (a + b)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle') hy.le
  have ht' : t ≤ 1 / 2 := (div_le_iff₀ hy).mpr (by linarith only [hhi'])
  have ht1 : t < 1 := by linarith only [ht']
  have hsq : t^2 ≤ (1/2 : ℝ)^2 := pow_le_pow_left₀ ht ht' 2
  have he : t^7 / (1 - t^2) ≤ 2 * t^7 := by
    apply (div_le_iff₀ (by linarith only [hsq] : 0 < 1 - t^2)).mpr
    calc
      _ = 2 * t^7 * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hsq]) (by positivity)
  have hratio : (1 + t) / (1 - t) = (a : ℝ) / b := by
    apply (div_eq_iff (sub_pos.mpr ht1).ne').mpr
    dsimp [t]
    field_simp
    ring
  have hseries := Real.log_div_le_sum_range_add ht ht1 3
  rw [hratio] at hseries
  norm_num [Finset.sum_range_succ] at hseries
  calc
    _ ≤ 2 * (t + t^3/3 + t^5/5 + 2*t^7) := by linarith only [hseries, he]
    _ = _ := by
      unfold num den
      dsimp [t]
      push_cast [Nat.cast_sub hle]
      field_simp
      ring

private theorem phi_scale {x r : ℝ} (hr : 0 < r) :
    phi (r / 499000000) (x / 499000000) =
      Real.log (min x r / 499000000) + (x - min x r) / r := by
  unfold phi
  rcases le_total x r with h | h
  · rw [Six.BlockPhi.phi_eq_log (by positivity)
        (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 499000000)),
        min_eq_left h, sub_self, zero_div, add_zero]
  · rw [Six.BlockPhi.phi_eq_linear (by positivity)
        (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 499000000)), min_eq_right h]
    congr 1
    field_simp

private theorem phi_diff {H L r : ℝ}
    (hb : 0 < min L r) (ha : 0 < min H r) :
    phi (r / 499000000) (H / 499000000) - phi (r / 499000000) (L / 499000000) =
      Real.log (min H r / min L r) + ((H + min L r) - (L + min H r)) / r := by
  have hr := hb.trans_le (min_le_right _ _)
  rw [phi_scale hr, phi_scale hr, Real.log_div ha.ne' hb.ne',
    Real.log_div ha.ne' (by norm_num), Real.log_div hb.ne' (by norm_num)]
  ring

private theorem cross {r H L a b C ρ i N D : ℝ}
    (hr : 0 < r) (hd : 0 < D) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hlog : Real.log (a / b) ≤ N / D)
    (hc : 10*C*ρ*(N*r+(H+b)*D) ≤ i*D*r + 10*C*ρ*((L+a)*D)) :
    C / 1000 * (ρ / 100000) *
      (Real.log (a / b) + ((H+b)-(L+a))/r) ≤ i / 1000000000 := by
  calc
    _ ≤ C/1000 * (ρ/100000) * (N/D + ((H+b)-(L+a))/r) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hlog _) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [hc]

/-- Integer test with l, h, ρ in units of 10⁻⁵, C in 10⁻³, B in 10⁻⁴
and the cost increment i in 10⁻⁹. The common denominator of the unclipped
and clipped endpoints is 499000000. -/
def check (l h ρ C B i : ℕ) : Bool :=
  let r := B*ρ
  let H := h*4990
  let L := l*4990
  let a := min H r
  let b := min L r
  let N := num a b
  let D := den a b
  decide (0 < b ∧ b ≤ a ∧ a ≤ 3*b ∧
    10*C*ρ*(N*r+(H+b)*D) ≤ i*D*r + 10*C*ρ*((L+a)*D))

theorem check_sound {l h ρ C B i : ℕ} (ok : check l h ρ C B i = true) :
    (C : ℝ) / 1000 * (ρ / 100000) *
      (phi ((B/10000)*(ρ/100000)/0.499) (h/100000) -
        phi ((B/10000)*(ρ/100000)/0.499) (l/100000)) ≤ i/1000000000 := by
  let r := B*ρ
  let H := h*4990
  let L := l*4990
  let a := min H r
  let b := min L r
  simp only [check, decide_eq_true_eq] at ok
  obtain ⟨hb, hle, hhi, hc⟩ := ok
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast hb.trans_le hle
  have hr' : (0 : ℝ) < r := by
    exact_mod_cast (show 0 < b from hb).trans_le (min_le_right L r)
  have hd' : (0 : ℝ) < den a b := by
    unfold den
    push_cast
    positivity
  have hx : ((B:ℝ)/10000)*(ρ/100000)/0.499 = (r:ℝ)/499000000 := by
    dsimp [r]
    push_cast
    norm_num
    ring
  have scale (x : ℕ) : (x:ℝ)/100000 = ((x * 4990 : ℕ) : ℝ)/499000000 := by
    push_cast
    ring
  rw [hx, scale h, scale l]
  have hamb : min (H:ℝ) r = a := by simp [a]
  have hbmb : min (L:ℝ) r = b := by simp [b]
  rw [phi_diff (H := (H : ℝ)) (L := (L : ℝ)) (r := (r : ℝ))
      (hbmb.symm ▸ hb') (hamb.symm ▸ ha'), hamb, hbmb]
  refine cross hr' hd' (by positivity) (by positivity) (log_bound hb hle hhi) ?_
  exact_mod_cast hc

end Six.CostPhi
end

section
/- Six/CostRoute.lean -/
/-!
The routes in §23 of the paper (lines 3249–3256), including the two-sided
entropy restriction at lines 2664–2667 and the weights at lines 2444–2457.
The check only tests feasibility. Minimality of the selected depth and
multiplier was used to find good choices, and is not required in the proof.
-/

namespace Six.CostRoute
open Real

noncomputable def zeta (e : ℝ) : ℝ := 0.18 + 2 * (e - 0.30) + 6 * (e - 0.30)^2

noncomputable def aStar (e lam : ℝ) : ℝ := √2 * zeta e / (lam - √2)

noncomputable def bStar (e lam : ℝ) : ℝ := (aStar e lam + 2 * zeta e) / (lam - 1)

noncomputable def weight (e d lam : ℝ) : ℝ :=
  (d * log lam - e * log (zeta e)) / log 2

noncomputable def tree (e d : ℝ) : ℝ :=
  (e * log (d / e) + (d - e) * log (d / (d - e))) / log 2

theorem tree_eq {e d : ℝ} (he : 0 < e) (hd : e < d) :
    tree e d = (d * log d - e * log e - (d - e) * log (d - e)) / log 2 := by
  have h := (he.trans hd).ne'
  rw [tree, log_div h he.ne', log_div h (sub_pos.mpr hd).ne']
  ring

structure Weights (e lam : ℝ) : Prop where
  lam_gt : √2 < lam
  lam_one : 1 < lam
  a_pos : 0 < aStar e lam
  b_pos : 0 < bStar e lam
  a_eq : lam * aStar e lam = √2 * (aStar e lam + zeta e)
  b_eq : lam * bStar e lam = aStar e lam + bStar e lam + 2 * zeta e
  root : 2 * bStar e lam + 2 * zeta e + 0.00001 < lam

structure Valid (e d lam u W : ℝ) : Prop where
  e_low : 0.175 ≤ e
  e_high : e ≤ 0.4
  d_low : 1 < d
  split : 2 * e < d
  z_pos : 0 < zeta e
  z_lt : zeta e < 1
  weights : Weights e lam
  entropy_low : 1.00001 < tree e d
  entropy_high : tree e d * u < 0.2316
  weight_low : (1 + d) / 2 < CostRoute.weight e d lam
  weight : CostRoute.weight e d lam ≤ W
  entropy_margin : tree e d * u + 0.0005 < 0.2316

theorem Valid.weaken_u {e d lam u W v : ℝ} (h : Valid e d lam u W) (hv : v ≤ u) :
    Valid e d lam v W := by
  have ht : 0 ≤ tree e d := le_trans (by norm_num) h.entropy_low.le
  have hmono := mul_le_mul_of_nonneg_left hv ht
  exact { h with
    entropy_high := hmono.trans_lt h.entropy_high
    entropy_margin := (add_le_add_left hmono _).trans_lt h.entropy_margin }

/-- The integer value of ζ measured in millionths. -/
def z (e : ℕ) : ℕ := 6 * e^2 + 120000 - 1600 * e

/-- Clearing positive denominators with 1.414213563 as an upper bound for √2. -/
def rootCheck (Z L : ℕ) : Prop :=
  (2414213563 + (2 * Z + 10) * 1000) * L^2 * 1000 + 4 * Z * L * 1000000000 +
    1414213563 * 10000 <
  L^3 * 1000000000 + 1414213563 * L * 1000000 + (2 * Z + 10) * 2414213563 * L

instance (Z L : ℕ) : Decidable (rootCheck Z L) := by unfold rootCheck; infer_instance

private theorem z_scale (e : ℕ) (hz : 0 < z e) :
    zeta (e / 1000) = (z e : ℝ) / 1000000 := by
  unfold z at hz ⊢
  rw [Nat.cast_sub (by omega : 1600 * e ≤ 6 * e^2 + 120000)]
  push_cast
  unfold zeta
  ring

private theorem root_bound (e lam : ℝ) (hz : 0 < zeta e) (hl : 1.414213563 < lam)
    (hc : (2.414213563 + 2 * zeta e + 0.00001) * lam^2 + 4 * zeta e * lam +
      0.00001 * 1.414213563 <
      lam^3 + 1.414213563 * lam + (2 * zeta e + 0.00001) * 2.414213563 * lam) :
    Weights e lam := by
  have hq : √2 < (1.414213563 : ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hq' : 0 < √2 := by positivity
  have hl' : 1 < lam := by linarith
  have h1 : 0 < lam - 1 := sub_pos.mpr hl'
  have h2 : 0 < lam - √2 := sub_pos.mpr (hq.trans hl)
  have h3 : 0 < lam - 1.414213563 := sub_pos.mpr hl
  have ha : 0 < aStar e lam := div_pos (mul_pos hq' hz) h2
  have hb : 0 < bStar e lam := div_pos (by positivity) h1
  have ea : aStar e lam * (lam - √2) = √2 * zeta e := div_mul_cancel₀ _ h2.ne'
  have eb : bStar e lam * (lam - 1) = aStar e lam + 2 * zeta e :=
    div_mul_cancel₀ _ h1.ne'
  refine ⟨hq.trans hl, hl', ha, hb, ?_, ?_, ?_⟩
  · linarith only [ea]
  · linarith only [eb]
  · have hup : aStar e lam * (lam - 1.414213563) ≤ 1.414213563 * zeta e := by
      linarith only [ea, mul_le_mul_of_nonneg_left hq.le ha.le,
        mul_le_mul_of_nonneg_right hq.le hz.le]
    apply lt_of_mul_lt_mul_right _ h3.le
    apply lt_of_mul_lt_mul_right _ h1.le
    linarith only [hc, hup, congrArg (fun x => x * (lam - 1.414213563)) eb]

private theorem root_sound (e L : ℕ) (hz : 0 < z e) (hL : 1415 ≤ L)
    (hc : rootCheck (z e) L) : Weights (e / 1000) (L / 1000) := by
  have H : (1415 : ℝ) ≤ L := by exact_mod_cast hL
  have hz' := z_scale e hz
  apply root_bound
  · rw [hz']
    positivity
  · linarith only [H]
  · rw [hz']
    unfold rootCheck at hc
    have hc' := (Nat.cast_lt (α := ℝ)).mpr hc
    push_cast at hc'
    linarith only [hc']

open Six.CostLog

private def combo (f : ℕ → ℕ → ℕ) (x y a b c d : ℕ) : ℕ := x * f a b + y * f c d

private theorem combo_bounds (x y a b c d : ℕ) (hb : 0 < b) (hab : b ≤ a)
    (hd : 0 < d) (hcd : d ≤ c) :
    (combo lower x y a b c d : ℝ) / 1000000000000000000 ≤
        x / 1000 * log ((a : ℝ) / b) + y / 1000 * log ((c : ℝ) / d) ∧
    x / 1000 * log ((a : ℝ) / b) + y / 1000 * log ((c : ℝ) / d) ≤
        (combo upper x y a b c d : ℝ) / 1000000000000000000 := by
  obtain ⟨ha₁,ha₂⟩ := bounds hb hab
  obtain ⟨hc₁,hc₂⟩ := bounds hd hcd
  unfold combo
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha₁ (Nat.cast_nonneg (α := ℝ) x),
      mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg (α := ℝ) y)]
  · linarith only [mul_le_mul_of_nonneg_left ha₂ (Nat.cast_nonneg (α := ℝ) x),
      mul_le_mul_of_nonneg_left hc₂ (Nat.cast_nonneg (α := ℝ) y)]

private theorem two_bounds :
    (lower 2 1 : ℝ) / 1000000000000000 ≤ log 2 ∧
    log 2 ≤ (upper 2 1 : ℝ) / 1000000000000000 := by
  have h := bounds (a := 2) (b := 1) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
  exact h

private def ent (f : ℕ → ℕ → ℕ) (e d : ℕ) : ℕ := combo f e (d-e) d e d (d-e)

private def wt (f : ℕ → ℕ → ℕ) (e d L : ℕ) : ℕ := combo f d e L 1000 1000000 (z e)

/-- Input e, d and lam are in thousandths, u in ten-thousandths, W in billionths.
All four logarithmic inequalities have been cleared of denominators. -/
def check (e d lam u W : ℕ) : Bool :=
  decide (175 ≤ e ∧ e ≤ 400 ∧ 1000 < d ∧ 0 < z e ∧ z e < 1000000 ∧ 1415 ≤ lam ∧
    rootCheck (z e) lam ∧
    100001 * upper 2 1 < 100 * ent lower e d ∧
    ent upper e d * u < 2311000 * lower 2 1 ∧
    (1000 + d) * upper 2 1 < 2 * wt lower e d lam ∧
    1000000 * wt upper e d lam ≤ W * lower 2 1)

private theorem ent_sound {e d u : ℕ} (he : 0 < e) (hd : e < d)
    (lo : 100001 * upper 2 1 < 100 * ent lower e d)
    (hi : ent upper e d * u < 2311000 * lower 2 1) :
    1.00001 < tree (e / 1000) (d / 1000) ∧
    tree (e / 1000) (d / 1000) * (u / 10000) < 0.2311 := by
  have hn : 0 < d - e := by omega
  have heq : (d : ℝ) / 1000 - e / 1000 = ((d-e : ℕ) : ℝ) / 1000 := by
    rw [Nat.cast_sub hd.le, sub_div]
  have h := combo_bounds e (d-e) d e d (d-e) he hd.le hn (Nat.sub_le ..)
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have eq (a b : ℝ) : (a / 1000) / (b / 1000) = a / b := by
    rw [div_div_div_cancel_right₀ (by norm_num : (1000 : ℝ) ≠ 0)]
  unfold tree
  rw [heq, eq, eq]
  unfold ent at lo hi
  constructor
  · apply (lt_div_iff₀ hlog).mpr
    have l := (Nat.cast_lt (α := ℝ)).mpr lo
    push_cast at l
    linarith only [l, h.1, two_bounds.2]
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hlog).mpr
    have l := (Nat.cast_lt (α := ℝ)).mpr hi
    push_cast at l
    linarith only [l, mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α := ℝ) u),
      two_bounds.1]

private theorem wt_sound {e d L W : ℕ} (hz : 0 < z e) (hz' : z e < 1000000) (hl : 1415 ≤ L)
    (lo : (1000 + d) * upper 2 1 < 2 * wt lower e d L)
    (hi : 1000000 * wt upper e d L ≤ W * lower 2 1) :
    (1 + d / 1000) / 2 < weight (e / 1000) (d / 1000) (L / 1000) ∧
    weight (e / 1000) (d / 1000) (L / 1000) ≤ W / 1000000000 := by
  have h := combo_bounds d e L 1000 1000000 (z e) (by decide) (by omega) hz hz'.le
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have heq : log (zeta (e / 1000)) = -log (1000000 / (z e : ℝ)) := by
    rw [z_scale e hz, ← Real.log_inv, inv_div]
  norm_num only [Nat.cast_ofNat] at h
  unfold weight
  rw [heq]
  unfold wt at lo hi
  constructor
  · apply (lt_div_iff₀ hlog).mpr
    have l := (Nat.cast_lt (α := ℝ)).mpr lo
    push_cast at l
    linarith only [l, h.1, two_bounds.2,
      mul_le_mul_of_nonneg_left two_bounds.2 (Nat.cast_nonneg (α := ℝ) d)]
  · apply (div_le_iff₀ hlog).mpr
    have l := (Nat.cast_le (α := ℝ)).mpr hi
    push_cast at l
    linarith only [l, h.2, mul_le_mul_of_nonneg_left two_bounds.1 (Nat.cast_nonneg (α := ℝ) W)]

theorem sound {e d lam u W : ℕ} (h : check e d lam u W = true) :
    Valid (e / 1000) (d / 1000) (lam / 1000) (u / 10000) (W / 1000000000) := by
  unfold check at h
  obtain ⟨he, he', hd, hz, hz', hl, hc, ht₁, ht₂, hw₁, hw₂⟩ := of_decide_eq_true h
  obtain ⟨het, het'⟩ := ent_sound (by omega) (by omega) ht₁ ht₂
  obtain ⟨hwt, hwt'⟩ := wt_sound hz hz' hl hw₁ hw₂
  have h₁ : (175 : ℝ) ≤ e := by exact_mod_cast he
  have h₂ : (e : ℝ) ≤ 400 := by exact_mod_cast he'
  have h₃ : (1000 : ℝ) < d := by exact_mod_cast hd
  have h₄ : (z e : ℝ) < 1000000 := by exact_mod_cast hz'
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_,
    root_sound e lam hz hl hc, het, het'.trans (by norm_num), hwt, hwt',
    by linarith only [het']⟩
  · rw [z_scale e hz]
    positivity
  · rw [z_scale e hz]
    linarith

/-- The direct fixed-letter start in §23 (lines 3235–3240).
The entropy test is run with 0.048 as a slight upper bound for 0.04795. -/
theorem opening :
    Valid 0.217 2.057 1.629 0.04795 2.354225171 ∧
    0.478 + 0.04795 * weight 0.217 2.057 1.629 < 0.591 ∧
    (1 + 2.057) / 2 < weight 0.217 2.057 1.629 := by
  have h := sound (show check 217 2057 1629 480 2354225171 = true by decide +kernel)
  have hv : Valid 0.217 2.057 1.629 0.04795 2.354225171 := by
    have h' := h.weaken_u (v := 0.04795) (by norm_num)
    norm_num at h' ⊢
    exact h'
  exact ⟨hv, by linarith only [hv.weight], hv.weight_low⟩

end Six.CostRoute
end

section
/- Six/CostSchedule.lean -/
/-!
A certificate for the entire finite schedule in short-conjugates.tex, lines 3244–3299.
Each row supplies a feasible route and rational upper bounds on both costs.
The certificate uses the same 184 intervals and choices as check-section-23.py.
The second start uses a shorter first interval and shares the remaining 119 rows.
-/

namespace Six.CostSchedule

open CostBounds CostOpening

/-- A feasible transition from level exponent l and radius exponent at most s to
level exponent h and radius exponent at most t. The last two bounds apply if the
fixed-letter test succeeds anywhere in this interval. -/
def Step (l s h t : ℝ) : Prop :=
  ∃ u ρ e d lam W B C : ℝ,
    Stage l h B C ∧ Limits l h u ρ e ∧ CostRoute.Valid e d lam u W ∧
    0.71865 ≤ s ∧ t < 2.011 ∧
    s + C * ρ * (CostPhi.phi (B * ρ / 0.499) h - CostPhi.phi (B * ρ / 0.499) l) ≤ t ∧
    displacement t (fee ρ) u W < 2.52 ∧
    1.626 + displacement t (fee ρ) u W + P u < 6.218

/-- An extra 10⁻⁷ of room to start at a rounded tuple level. -/
def Buffered (l s h t : ℝ) : Prop :=
  ∃ u ρ e d lam W B C : ℝ,
    0.0001601 ≤ l - u * e ∧ Stage l h B C ∧ Limits l h u ρ e ∧ CostRoute.Valid e d lam u W ∧
    0.71865 ≤ s ∧ t < 2.011 ∧
    s + C * ρ * (CostPhi.phi (B * ρ / 0.499) h - CostPhi.phi (B * ρ / 0.499) l) ≤ t ∧
    displacement t (fee ρ) u W < 2.52 ∧
    1.626 + displacement t (fee ρ) u W + P u < 6.218

inductive Path : ℝ → ℝ → ℝ → ℝ → Prop
  | done {x s t : ℝ} (hle : s ≤ t) : Path x s x t
  | next {x s y t z r : ℝ} (step : Step x s y t) (tail : Path y t z r) : Path x s z r

theorem Path.transfer {Q : ℝ → ℝ → Prop} {x s y t : ℝ} (p : Path x s y t)
    (advance : ∀ {l a h b}, Step l a h b → Q l a → Q h b) (start : Q x s) :
    ∃ r ≤ t, Q y r := by
  induction p with
  | done hle => exact ⟨_, hle, start⟩
  | next step _ ih => exact ih (advance step start)

/-- Endpoints h, thresholds ρ and fees b are in units of 10⁻⁵, targets u and
caps B in 10⁻⁴, e,d,λ,C in 10⁻³. The radius t, weight W and increment i use 10⁻⁹. -/
structure Row where
  h : ℕ
  t : ℕ
  u : ℕ
  r : ℕ
  b : ℕ
  e : ℕ
  d : ℕ
  lam : ℕ
  W : ℕ
  B : ℕ
  C : ℕ
  i : ℕ

def Row.check (a : Row) (l s : ℕ) : Bool := decide (
  stageCheck l a.h a.B a.C = true ∧
  limitsCheck l a.h a.u a.r a.e = true ∧
  feeCheck a.r a.b = true ∧
  radiusCheck s a.t a.i = true ∧
  0 < a.u ∧ a.u ≤ 10000 ∧
  priceCheck a.t a.b a.u a.W (CostLog.upper 10000 a.u) = true ∧
  CostPhi.check l a.h a.r a.C a.B a.i = true ∧
  CostRoute.check a.e a.d a.lam a.u a.W = true)

theorem Row.buffered {a : Row} {l s : ℕ} (ok : a.check l s = true) :
    Buffered (l / 100000) (s / 1000000000) (a.h / 100000) (a.t / 1000000000) := by
  unfold Row.check at ok
  obtain ⟨hst, hlim, hfee, hrad, hpos, hcap, hprice, hint, hroute⟩ := of_decide_eq_true ok
  obtain ⟨hs, hi, ht⟩ := radius_sound hrad
  have hlog := (CostLog.bounds hpos hcap).2
  rw [Nat.cast_ofNat] at hlog
  have hp := price_sound hprice (by rw [one_div, inv_div]; exact hlog)
  have hgap : (0.0001601 : ℝ) ≤ l / 100000 - a.u / 10000 * (a.e / 1000 : ℝ) := by
    unfold limitsCheck at hlim
    obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ := of_decide_eq_true hlim
    have hm' : a.u * a.e + 1601 ≤ l * 100 := hm
    rify at hm'
    norm_num
    linarith only [hm']
  refine ⟨_, _, _, _, _, _, _, _, hgap, stage_sound hst, limits_sound hlim, CostRoute.sound hroute,
    hs, ht, (add_le_add_right (CostPhi.check_sound hint) _).trans hi, ?_⟩
  rw [fee_sound hfee, P_eq]
  exact hp

theorem Row.sound {a : Row} {l s : ℕ} (ok : a.check l s = true) :
    Step (l / 100000) (s / 1000000000) (a.h / 100000) (a.t / 1000000000) := by
  obtain ⟨u, ρ, e, d, lam, W, B, C, _, h⟩ := Row.buffered ok
  exact ⟨u, ρ, e, d, lam, W, B, C, h⟩

/-- Carry the checked right endpoint forward as the next left endpoint. -/
def run : List Row → ℕ → ℕ → Bool
  | [], l, s => decide (l = 12500 ∧ s ≤ 2011000000)
  | a :: as, l, s => a.check l s && run as a.h a.t

theorem run_sound (rows : List Row) {l s : ℕ} (ok : run rows l s = true) :
    Path (l / 100000) (s / 1000000000) 0.125 2.011 := by
  induction rows generalizing l s with
  | nil =>
    rw [run] at ok
    obtain ⟨rfl, hs⟩ := of_decide_eq_true ok
    rify at hs
    rw [show ((↑(12500 : ℕ) : ℝ) / 100000) = 0.125 by norm_num]
    exact .done (by norm_num; linarith)
  | cons a as ih =>
    rw [run, Bool.and_eq_true] at ok
    exact .next (Row.sound ok.1) (ih ok.2)

def common : List Row := [
  ⟨4880, 1339870779, 1376, 56885, 43115, 349, 1116, 2269, 1938285536, 482, 1005, 5887739⟩,
  ⟨4930, 1345704134, 1387, 56940, 43060, 350, 1114, 2276, 1938186223, 482, 1005, 5833355⟩,
  ⟨4980, 1351484202, 1398, 56995, 43005, 351, 1112, 2282, 1937344352, 482, 1005, 5780068⟩,
  ⟨5030, 1357212048, 1409, 57050, 42950, 352, 1110, 2288, 1936469482, 482, 1005, 5727846⟩,
  ⟨5080, 1362888706, 1420, 57105, 42895, 353, 1108, 2295, 1936258412, 482, 1005, 5676658⟩,
  ⟨5130, 1368515178, 1431, 57160, 42840, 353, 1108, 2295, 1936258412, 482, 1005, 5626472⟩,
  ⟨5180, 1374092437, 1442, 57215, 42785, 354, 1106, 2301, 1935314860, 482, 1005, 5577259⟩,
  ⟨5230, 1379621429, 1453, 57270, 42730, 355, 1104, 2307, 1934338712, 482, 1005, 5528992⟩,
  ⟨5280, 1385103073, 1464, 57325, 42675, 356, 1102, 2314, 1934017298, 482, 1005, 5481644⟩,
  ⟨5330, 1390538261, 1475, 57380, 42620, 356, 1102, 2314, 1934017298, 482, 1005, 5435188⟩,
  ⟨5380, 1395927860, 1486, 57435, 42565, 357, 1100, 2320, 1932973312, 482, 1005, 5389599⟩,
  ⟨5430, 1401272715, 1497, 57490, 42510, 358, 1098, 2326, 1931897122, 482, 1005, 5344855⟩,
  ⟨5480, 1406573645, 1508, 57545, 42455, 358, 1098, 2326, 1931897122, 482, 1005, 5300930⟩,
  ⟨5500, 1408681220, 1512, 57565, 42435, 361, 1093, 2346, 1931050407, 482, 1005, 2107575⟩,
  ⟨5550, 1413974414, 1524, 57625, 42375, 359, 1097, 2333, 1932688935, 560, 1015, 5293194⟩,
  ⟨5600, 1419225141, 1535, 57680, 42320, 360, 1095, 2339, 1931549439, 560, 1015, 5250727⟩,
  ⟨5650, 1424434157, 1546, 57735, 42265, 361, 1093, 2346, 1931050407, 560, 1015, 5209016⟩,
  ⟨5700, 1429602643, 1558, 57795, 42205, 361, 1093, 2346, 1931050407, 560, 1015, 5168486⟩,
  ⟨5750, 1434730865, 1569, 57850, 42150, 362, 1091, 2352, 1929844431, 560, 1015, 5128222⟩,
  ⟨5800, 1439819519, 1580, 57905, 42095, 362, 1091, 2352, 1929844431, 560, 1015, 5088654⟩,
  ⟨5850, 1444869285, 1591, 57960, 42040, 363, 1089, 2359, 1929273024, 560, 1015, 5049766⟩,
  ⟨5900, 1449881257, 1603, 58020, 41980, 363, 1089, 2359, 1929273024, 560, 1015, 5011972⟩,
  ⟨5950, 1454856073, 1615, 58080, 41920, 364, 1088, 2365, 1929242950, 560, 1015, 4974816⟩,
  ⟨6000, 1459793930, 1626, 58135, 41865, 364, 1088, 2365, 1929242950, 560, 1015, 4937857⟩,
  ⟨6050, 1464695862, 1638, 58195, 41805, 365, 1086, 2372, 1928604037, 560, 1015, 4901932⟩,
  ⟨6100, 1469562043, 1649, 58250, 41750, 365, 1086, 2372, 1928604037, 560, 1015, 4866181⟩,
  ⟨6150, 1474393471, 1661, 58310, 41690, 366, 1084, 2378, 1927270367, 560, 1015, 4831428⟩,
  ⟨6200, 1479190298, 1672, 58365, 41635, 366, 1084, 2378, 1927270367, 560, 1015, 4796827⟩,
  ⟨6250, 1483953488, 1684, 58425, 41575, 367, 1083, 2385, 1927814248, 560, 1015, 4763190⟩,
  ⟨6300, 1488683576, 1696, 58485, 41515, 367, 1083, 2385, 1927814248, 560, 1015, 4730088⟩,
  ⟨6350, 1493381086, 1708, 58545, 41455, 367, 1083, 2385, 1927814248, 560, 1015, 4697510⟩,
  ⟨6400, 1498046529, 1720, 58605, 41395, 368, 1081, 2392, 1927071432, 560, 1015, 4665443⟩,
  ⟨6450, 1502680404, 1732, 58665, 41335, 368, 1081, 2392, 1927071432, 560, 1015, 4633875⟩,
  ⟨6500, 1507283199, 1744, 58725, 41275, 368, 1081, 2392, 1927071432, 560, 1015, 4602795⟩,
  ⟨6550, 1512035574, 1756, 58785, 41215, 369, 1080, 2398, 1926904645, 631, 1055, 4752375⟩,
  ⟨6600, 1516757024, 1769, 58850, 41150, 369, 1080, 2398, 1926904645, 631, 1055, 4721450⟩,
  ⟨6650, 1521447618, 1781, 58910, 41090, 369, 1080, 2398, 1926904645, 631, 1055, 4690594⟩,
  ⟨6700, 1526108212, 1794, 58975, 41025, 369, 1080, 2398, 1926904645, 631, 1055, 4660594⟩,
  ⟨6750, 1530739253, 1807, 59040, 40960, 369, 1080, 2398, 1926904645, 631, 1055, 4631041⟩,
  ⟨6800, 1535340788, 1819, 59100, 40900, 370, 1078, 2405, 1926095714, 631, 1055, 4601535⟩,
  ⟨6850, 1539913636, 1832, 59165, 40835, 370, 1078, 2405, 1926095714, 631, 1055, 4572848⟩,
  ⟨6900, 1544458214, 1845, 59230, 40770, 370, 1078, 2405, 1926095714, 631, 1055, 4544578⟩,
  ⟨6950, 1548974930, 1858, 59295, 40705, 370, 1078, 2405, 1926095714, 631, 1055, 4516716⟩,
  ⟨7000, 1553464184, 1871, 59360, 40640, 370, 1078, 2405, 1926095714, 631, 1055, 4489254⟩,
  ⟨7050, 1557926366, 1884, 59425, 40575, 370, 1078, 2405, 1926095714, 631, 1055, 4462182⟩,
  ⟨7100, 1562362232, 1898, 59495, 40505, 370, 1078, 2405, 1926095714, 631, 1055, 4435866⟩,
  ⟨7150, 1566771781, 1911, 59560, 40440, 370, 1078, 2405, 1926095714, 631, 1055, 4409549⟩,
  ⟨7200, 1571155380, 1924, 59625, 40375, 370, 1078, 2405, 1926095714, 631, 1055, 4383599⟩,
  ⟨7250, 1575513389, 1937, 59690, 40310, 370, 1078, 2405, 1926095714, 631, 1055, 4358009⟩,
  ⟨7300, 1579846521, 1951, 59760, 40240, 370, 1078, 2405, 1926095714, 631, 1055, 4333132⟩,
  ⟨7350, 1584154756, 1964, 59825, 40175, 370, 1078, 2405, 1926095714, 631, 1055, 4308235⟩,
  ⟨7400, 1588438789, 1978, 59895, 40105, 370, 1078, 2405, 1926095714, 631, 1055, 4284033⟩,
  ⟨7450, 1592698946, 1992, 59965, 40035, 370, 1078, 2405, 1926095714, 631, 1055, 4260157⟩,
  ⟨7500, 1596935547, 2006, 60035, 39965, 370, 1078, 2405, 1926095714, 631, 1055, 4236601⟩,
  ⟨7550, 1601380539, 2020, 60105, 39895, 370, 1078, 2405, 1926095714, 696, 1113, 4444992⟩,
  ⟨7600, 1605802068, 2036, 60185, 39815, 367, 1083, 2385, 1927814248, 696, 1113, 4421529⟩,
  ⟨7650, 1610200442, 2052, 60265, 39735, 364, 1088, 2365, 1929242950, 696, 1113, 4398374⟩,
  ⟨7700, 1614575963, 2068, 60345, 39655, 361, 1093, 2346, 1931050407, 696, 1113, 4375521⟩,
  ⟨7750, 1618928926, 2084, 60425, 39575, 358, 1098, 2326, 1931897122, 696, 1113, 4352963⟩,
  ⟨7800, 1623259980, 2101, 60510, 39490, 355, 1104, 2307, 1934338712, 696, 1113, 4331054⟩,
  ⟨7850, 1627569404, 2118, 60595, 39405, 353, 1108, 2295, 1936258412, 696, 1113, 4309424⟩,
  ⟨7900, 1631857473, 2135, 60680, 39320, 350, 1114, 2276, 1938186223, 696, 1113, 4288069⟩,
  ⟨7950, 1636124106, 2151, 60760, 39240, 347, 1120, 2257, 1939796777, 696, 1113, 4266633⟩,
  ⟨8000, 1640370618, 2170, 60855, 39145, 344, 1127, 2239, 1942974581, 696, 1113, 4246512⟩,
  ⟨8050, 1644596219, 2186, 60935, 39065, 342, 1131, 2226, 1943407758, 696, 1113, 4225601⟩,
  ⟨8100, 1648802202, 2205, 61030, 38970, 339, 1139, 2208, 1947175266, 696, 1113, 4205983⟩,
  ⟨8150, 1652988809, 2224, 61125, 38875, 336, 1146, 2190, 1949452521, 696, 1113, 4186607⟩,
  ⟨8200, 1657156277, 2243, 61220, 38780, 333, 1154, 2172, 1952508819, 696, 1113, 4167468⟩,
  ⟨8250, 1661305176, 2263, 61320, 38680, 330, 1162, 2155, 1955974946, 696, 1113, 4148899⟩,
  ⟨8300, 1665435395, 2282, 61415, 38585, 327, 1170, 2137, 1958301980, 696, 1113, 4130219⟩,
  ⟨8350, 1669547493, 2302, 61515, 38485, 324, 1179, 2120, 1962137374, 696, 1113, 4112098⟩,
  ⟨8400, 1673653978, 2310, 61800, 38200, 323, 1182, 2114, 1963062461, 696, 1113, 4106485⟩,
  ⟨8450, 1677763174, 2310, 62210, 37790, 323, 1182, 2114, 1963062461, 696, 1113, 4109196⟩,
  ⟨8500, 1681875049, 2310, 62620, 37380, 323, 1182, 2114, 1963062461, 696, 1113, 4111875⟩,
  ⟨8550, 1685989572, 2310, 63030, 36970, 323, 1182, 2114, 1963062461, 696, 1113, 4114523⟩,
  ⟨8600, 1690107361, 2310, 63450, 36550, 323, 1182, 2114, 1963062461, 696, 1113, 4117789⟩,
  ⟨8650, 1694227732, 2310, 63860, 36140, 323, 1182, 2114, 1963062461, 696, 1113, 4120371⟩,
  ⟨8700, 1698350656, 2310, 64270, 35730, 323, 1182, 2114, 1963062461, 696, 1113, 4122924⟩,
  ⟨8750, 1702476104, 2310, 64680, 35320, 323, 1182, 2114, 1963062461, 696, 1113, 4125448⟩,
  ⟨8800, 1706604681, 2310, 65100, 34900, 323, 1182, 2114, 1963062461, 696, 1113, 4128577⟩,
  ⟨8850, 1710735721, 2310, 65510, 34490, 323, 1182, 2114, 1963062461, 696, 1113, 4131040⟩,
  ⟨8900, 1714869196, 2310, 65920, 34080, 323, 1182, 2114, 1963062461, 696, 1113, 4133475⟩,
  ⟨8950, 1719005702, 2310, 66340, 33660, 323, 1182, 2114, 1963062461, 696, 1113, 4136506⟩,
  ⟨9000, 1723144586, 2310, 66750, 33250, 323, 1182, 2114, 1963062461, 696, 1113, 4138884⟩,
  ⟨9050, 1727285821, 2310, 67160, 32840, 323, 1182, 2114, 1963062461, 696, 1113, 4141235⟩,
  ⟨9100, 1731429995, 2310, 67580, 32420, 323, 1182, 2114, 1963062461, 696, 1113, 4144174⟩,
  ⟨9150, 1735576466, 2310, 67990, 32010, 323, 1182, 2114, 1963062461, 696, 1113, 4146471⟩,
  ⟨9200, 1739725815, 2310, 68410, 31590, 323, 1182, 2114, 1963062461, 696, 1113, 4149349⟩,
  ⟨9250, 1743877407, 2310, 68820, 31180, 323, 1182, 2114, 1963062461, 696, 1113, 4151592⟩,
  ⟨9300, 1748031819, 2310, 69240, 30760, 323, 1182, 2114, 1963062461, 696, 1113, 4154412⟩,
  ⟨9350, 1752188423, 2310, 69650, 30350, 323, 1182, 2114, 1963062461, 696, 1113, 4156604⟩,
  ⟨9400, 1756347790, 2310, 70070, 29930, 323, 1182, 2114, 1963062461, 696, 1113, 4159367⟩,
  ⟨9450, 1760509890, 2310, 70490, 29510, 323, 1182, 2114, 1963062461, 696, 1113, 4162100⟩,
  ⟨9500, 1764674107, 2310, 70900, 29100, 323, 1182, 2114, 1963062461, 696, 1113, 4164217⟩,
  ⟨9550, 1768841003, 2310, 71320, 28680, 323, 1182, 2114, 1963062461, 696, 1113, 4166896⟩,
  ⟨9600, 1773010550, 2310, 71740, 28260, 323, 1182, 2114, 1963062461, 696, 1113, 4169547⟩,
  ⟨9650, 1777182143, 2310, 72150, 27850, 323, 1182, 2114, 1963062461, 696, 1113, 4171593⟩,
  ⟨9700, 1781356335, 2310, 72570, 27430, 323, 1182, 2114, 1963062461, 696, 1113, 4174192⟩,
  ⟨9750, 1785533100, 2310, 72990, 27010, 323, 1182, 2114, 1963062461, 696, 1113, 4176765⟩,
  ⟨9800, 1789712411, 2310, 73410, 26590, 323, 1182, 2114, 1963062461, 696, 1113, 4179311⟩,
  ⟨9850, 1793894243, 2310, 73830, 26170, 323, 1182, 2114, 1963062461, 696, 1113, 4181832⟩,
  ⟨9900, 1798078006, 2310, 74240, 25760, 323, 1182, 2114, 1963062461, 696, 1113, 4183763⟩,
  ⟨9950, 1802264242, 2310, 74660, 25340, 323, 1182, 2114, 1963062461, 696, 1113, 4186236⟩,
  ⟨10000, 1806452926, 2310, 75080, 24920, 323, 1182, 2114, 1963062461, 696, 1113, 4188684⟩,
  ⟨10050, 1810644033, 2310, 75500, 24500, 323, 1182, 2114, 1963062461, 696, 1113, 4191107⟩,
  ⟨10100, 1814837540, 2310, 75920, 24080, 323, 1182, 2114, 1963062461, 696, 1113, 4193507⟩,
  ⟨10150, 1819033423, 2310, 76340, 23660, 323, 1182, 2114, 1963062461, 696, 1113, 4195883⟩,
  ⟨10200, 1823231658, 2310, 76760, 23240, 323, 1182, 2114, 1963062461, 696, 1113, 4198235⟩,
  ⟨10250, 1827432222, 2310, 77180, 22820, 323, 1182, 2114, 1963062461, 696, 1113, 4200564⟩,
  ⟨10300, 1831635093, 2310, 77600, 22400, 323, 1182, 2114, 1963062461, 696, 1113, 4202871⟩,
  ⟨10350, 1835840248, 2310, 78020, 21980, 323, 1182, 2114, 1963062461, 696, 1113, 4205155⟩,
  ⟨10400, 1840047666, 2310, 78440, 21560, 323, 1182, 2114, 1963062461, 696, 1113, 4207418⟩,
  ⟨10450, 1844257324, 2310, 78860, 21140, 323, 1182, 2114, 1963062461, 696, 1113, 4209658⟩,
  ⟨10500, 1848469202, 2310, 79280, 20720, 323, 1182, 2114, 1963062461, 696, 1113, 4211878⟩,
  ⟨10550, 1852683278, 2310, 79700, 20300, 323, 1182, 2114, 1963062461, 696, 1113, 4214076⟩,
  ⟨10600, 1856900058, 2310, 80130, 19870, 323, 1182, 2114, 1963062461, 696, 1113, 4216780⟩,
  ⟨10650, 1861118992, 2310, 80550, 19450, 323, 1182, 2114, 1963062461, 696, 1113, 4218934⟩,
  ⟨10700, 1865331198, 2310, 80800, 0, 323, 1182, 2114, 1963062461, 696, 1113, 4212206⟩,
  ⟨12500, 2010155893, 2310, 80800, 0, 323, 1182, 2114, 1963062461, 696, 1113, 144824695⟩]

def fullSchedule : List Row := [
  ⟨1630, 735354390, 669, 53350, 46650, 233, 1797, 1685, 2232791889, 482, 1005, 16704390⟩,
  ⟨1680, 751572257, 681, 53410, 46590, 236, 1757, 1697, 2215410875, 482, 1005, 16217867⟩,
  ⟨1730, 767330668, 692, 53465, 46535, 240, 1708, 1712, 2192534946, 482, 1005, 15758411⟩,
  ⟨1780, 782657240, 704, 53525, 46475, 243, 1673, 1724, 2176748128, 482, 1005, 15326572⟩,
  ⟨1830, 797575903, 716, 53585, 46415, 246, 1640, 1736, 2161637912, 482, 1005, 14918663⟩,
  ⟨1880, 812107296, 727, 53640, 46360, 249, 1609, 1749, 2148603778, 482, 1005, 14531393⟩,
  ⟨1930, 826273071, 739, 53700, 46300, 252, 1579, 1761, 2134211833, 482, 1005, 14165775⟩,
  ⟨1980, 840090648, 750, 53755, 46245, 255, 1551, 1774, 2121952241, 482, 1005, 13817577⟩,
  ⟨2030, 853578649, 762, 53815, 46185, 257, 1534, 1782, 2113898599, 482, 1005, 13488001⟩,
  ⟨2080, 866751892, 773, 53870, 46130, 260, 1508, 1795, 2102044516, 482, 1005, 13173243⟩,
  ⟨2130, 879625331, 784, 53925, 46075, 263, 1484, 1809, 2092345136, 482, 1005, 12873439⟩,
  ⟨2180, 892212881, 795, 53980, 46020, 265, 1468, 1818, 2085077248, 482, 1005, 12587550⟩,
  ⟨2230, 904527509, 806, 54035, 45965, 268, 1446, 1831, 2074762059, 482, 1005, 12314628⟩,
  ⟨2280, 916582433, 818, 54095, 45905, 270, 1432, 1840, 2068494161, 482, 1005, 12054924⟩,
  ⟨2330, 928387832, 829, 54150, 45850, 272, 1418, 1850, 2063051804, 482, 1005, 11805399⟩,
  ⟨2380, 939954303, 840, 54205, 45795, 275, 1399, 1864, 2055021236, 482, 1005, 11566471⟩,
  ⟨2430, 951291781, 851, 54260, 45740, 277, 1386, 1873, 2048676476, 482, 1005, 11337478⟩,
  ⟨2480, 962409596, 862, 54315, 45685, 279, 1374, 1883, 2044038165, 482, 1005, 11117815⟩,
  ⟨2530, 973316517, 873, 54370, 45630, 282, 1356, 1897, 2035540608, 482, 1005, 10906921⟩,
  ⟨2580, 984020798, 884, 54425, 45575, 284, 1345, 1907, 2031172627, 482, 1005, 10704281⟩,
  ⟨2630, 994530220, 895, 54480, 45520, 286, 1334, 1917, 2026553370, 482, 1005, 10509422⟩,
  ⟨2680, 1004852123, 906, 54535, 45465, 288, 1323, 1927, 2021684921, 482, 1005, 10321903⟩,
  ⟨2730, 1014993439, 917, 54590, 45410, 290, 1313, 1937, 2017523153, 482, 1005, 10141316⟩,
  ⟨2780, 1024959812, 927, 54640, 45360, 292, 1303, 1947, 2013131108, 482, 1005, 9966373⟩,
  ⟨2830, 1034758375, 938, 54695, 45305, 294, 1293, 1957, 2008510648, 482, 1005, 9798563⟩,
  ⟨2880, 1044395006, 949, 54750, 45250, 296, 1284, 1967, 2004639597, 482, 1005, 9636631⟩,
  ⟨2930, 1053875280, 960, 54805, 45195, 298, 1275, 1978, 2001488568, 482, 1005, 9480274⟩,
  ⟨2980, 1063203639, 970, 54855, 45145, 300, 1266, 1988, 1997187639, 482, 1005, 9328359⟩,
  ⟨3030, 1072385974, 981, 54910, 45090, 302, 1258, 1999, 1994586638, 482, 1005, 9182335⟩,
  ⟨3080, 1081427065, 992, 54965, 45035, 303, 1254, 2004, 1992755294, 482, 1005, 9041091⟩,
  ⟨3130, 1090331462, 1003, 55020, 44980, 305, 1245, 2015, 1988831899, 482, 1005, 8904397⟩,
  ⟨3180, 1099102701, 1013, 55070, 44930, 307, 1238, 2025, 1985839155, 482, 1005, 8771239⟩,
  ⟨3230, 1107745721, 1024, 55125, 44875, 308, 1234, 2031, 1984643974, 482, 1005, 8643020⟩,
  ⟨3280, 1116264461, 1035, 55180, 44820, 310, 1226, 2042, 1981217008, 482, 1005, 8518740⟩,
  ⟨3330, 1124661922, 1045, 55230, 44770, 312, 1219, 2053, 1978622916, 482, 1005, 8397461⟩,
  ⟨3380, 1132942468, 1056, 55285, 44715, 313, 1215, 2058, 1976308750, 482, 1005, 8280546⟩,
  ⟨3430, 1141109533, 1067, 55340, 44660, 315, 1208, 2069, 1973434450, 482, 1005, 8167065⟩,
  ⟨3480, 1149166401, 1078, 55395, 44605, 316, 1205, 2075, 1972872978, 482, 1005, 8056868⟩,
  ⟨3530, 1157115500, 1088, 55445, 44555, 318, 1198, 2086, 1969720167, 482, 1005, 7949099⟩,
  ⟨3580, 1164960568, 1099, 55500, 44500, 319, 1195, 2091, 1968195024, 482, 1005, 7845068⟩,
  ⟨3630, 1172703793, 1109, 55550, 44450, 321, 1189, 2103, 1966663871, 482, 1005, 7743225⟩,
  ⟨3680, 1180348650, 1120, 55605, 44395, 322, 1185, 2108, 1963942149, 482, 1005, 7644857⟩,
  ⟨3730, 1187897116, 1130, 55655, 44345, 324, 1179, 2120, 1962137374, 482, 1005, 7548466⟩,
  ⟨3780, 1195352427, 1141, 55710, 44290, 325, 1176, 2126, 1961167083, 482, 1005, 7455311⟩,
  ⟨3830, 1202717032, 1152, 55765, 44235, 326, 1173, 2131, 1959357843, 482, 1005, 7364605⟩,
  ⟨3880, 1209992632, 1162, 55815, 44185, 328, 1168, 2143, 1958301100, 482, 1005, 7275600⟩,
  ⟨3930, 1217182149, 1173, 55870, 44130, 329, 1165, 2149, 1957160164, 482, 1005, 7189517⟩,
  ⟨3980, 1224287760, 1184, 55925, 44075, 330, 1162, 2155, 1955974946, 482, 1005, 7105611⟩,
  ⟨4030, 1231310933, 1194, 55975, 44025, 331, 1159, 2160, 1953971700, 482, 1005, 7023173⟩,
  ⟨4080, 1238254321, 1205, 56030, 43970, 333, 1154, 2172, 1952508819, 482, 1005, 6943388⟩,
  ⟨4130, 1245119255, 1215, 56080, 43920, 334, 1151, 2178, 1951156409, 482, 1005, 6864934⟩,
  ⟨4180, 1251908228, 1226, 56135, 43865, 335, 1149, 2184, 1950887579, 482, 1005, 6788973⟩,
  ⟨4230, 1258623047, 1237, 56190, 43810, 336, 1146, 2190, 1949452521, 482, 1005, 6714819⟩,
  ⟨4280, 1265265455, 1248, 56245, 43755, 337, 1144, 2196, 1949109296, 482, 1005, 6642408⟩,
  ⟨4330, 1271836550, 1258, 56295, 43705, 338, 1141, 2202, 1947592262, 482, 1005, 6571095⟩,
  ⟨4380, 1278338546, 1269, 56350, 43650, 339, 1139, 2208, 1947175266, 482, 1005, 6501996⟩,
  ⟨4430, 1284773012, 1280, 56405, 43595, 340, 1136, 2214, 1945576918, 482, 1005, 6434466⟩,
  ⟨4480, 1291140900, 1290, 56455, 43545, 342, 1131, 2226, 1943407758, 482, 1005, 6367888⟩,
  ⟨4530, 1297444246, 1301, 56510, 43490, 343, 1129, 2232, 1942845056, 482, 1005, 6303346⟩,
  ⟨4580, 1303684467, 1312, 56565, 43435, 343, 1129, 2232, 1942845056, 482, 1005, 6240221⟩,
  ⟨4630, 1309862933, 1323, 56620, 43380, 344, 1127, 2239, 1942974581, 482, 1005, 6178466⟩,
  ⟨4680, 1315980432, 1333, 56670, 43330, 346, 1122, 2251, 1940502150, 482, 1005, 6117499⟩,
  ⟨4730, 1322038793, 1344, 56725, 43275, 346, 1122, 2251, 1940502150, 482, 1005, 6058361⟩,
  ⟨4780, 1328039260, 1355, 56780, 43220, 347, 1120, 2257, 1939796777, 482, 1005, 6000467⟩,
  ⟨4830, 1333983040, 1366, 56835, 43165, 348, 1118, 2263, 1939057862, 482, 1005, 5943780⟩] ++ common

def secondSchedule : List Row :=
  ⟨4830, 1333983040, 1366, 56835, 43165, 348, 1118, 2263, 1939057862, 482, 1005, 4154142⟩ :: common

theorem full_verified :
    fullSchedule.length = 184 ∧ run fullSchedule 1580 718650000 = true := by
  decide +kernel

theorem second_verified :
    secondSchedule.length = 120 ∧ run secondSchedule 4795 1326000000 = true := by
  decide +kernel

theorem certificate : Path 0.0158 0.71865 0.125 2.011 := by
  have h := run_sound _ full_verified.2
  norm_num at h ⊢
  exact h

theorem second_certificate : Path 0.04795 1.326 0.125 2.011 := by
  have h := run_sound _ second_verified.2
  norm_num at h ⊢
  exact h

end Six.CostSchedule
end
