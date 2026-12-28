import Six.OrbitAverage
import Six.OrbitStart

/-!
# Word lengths for the 255th power

The numerical reserve in paper.tex lines 511–516, 1093 and 1384
pays for the symmetrisation, rounding and every exponent used
by the free permutation. -/
noncomputable section
open Equiv Finset Real GroupDiameter Babai.Alt Vtlean.NonVN
open Diameter250 Diameter250.Shuffle
open Six.OrbitAverage

namespace Six.OrbitTest

variable {n t m h : ℕ} {S : Finset (A n)} {r u R ρ b : ℝ}

theorem symmetric (hr : 0 ≤ r) (μ : Babai.Law (ball S r))
    {σ : Perm (Fin n)} (hσ : σ ∈ (symmetrize (liftLaw μ)).support) :
    ∃ v ∈ ball S (2*r), v.val = σ := by
  change σ ∈ (((liftLaw μ).map (·⁻¹)).bind fun x =>
    (liftLaw μ).map fun y => x*y).support at hσ
  obtain ⟨x,hx,hxy⟩ := Law.mem_support_bind.mp hσ
  obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp hxy
  obtain ⟨z,hz,rfl⟩ := Law.mem_support_map.mp hx
  obtain ⟨a,ha,rfl⟩ := liftLaw_support μ hz
  obtain ⟨c,hc,rfl⟩ := liftLaw_support μ hy
  rw [two_mul]
  exact ⟨a⁻¹*c, mem_ball_mul hr hr (mem_ball_inv ha) hc, rfl⟩

theorem repeated (hr : 0 ≤ r) (μ : Babai.Law (ball S r))
    {σ : Perm (Fin n)} (hσ : σ ∈ ((symmetrize (liftLaw μ))^m).support) :
    ∃ v ∈ ball S (m*(2*r)), v.val = σ := by
  let ms := List.replicate m (symmetrize (liftLaw μ))
  have len : ms.length = m := List.length_replicate
  rw [← List.prod_replicate] at hσ
  have out := product_support (S:=S) (by positivity : 0 ≤ 2*r) ms
    (fun ν hν _ hg => symmetric hr μ ((List.mem_replicate.mp hν).2 ▸ hg)) hσ
  rwa [len] at out

lemma reserve (d : Band n t) :
    1020*(t:ℝ) ≤ (n:ℝ)^(1/10000:ℝ) := by
  have x := d.tall
  have l : 1 ≤ log (n:ℝ) := by linarith only [x.L]
  have cap : 1020 ≤ log (n:ℝ) ^ 6 :=
    le_trans (by linarith only [x.L]) (le_self_pow₀ l (by decide : (6:ℕ) ≠ 0))
  calc
    _ ≤ log (n:ℝ)^6*log (n:ℝ)^4 := mul_le_mul cap d.upper (by positivity) (by positivity)
    _ = log (n:ℝ)^10 := (pow_add _ _ _).symm
    _ ≤ _ := x.toRoom.spare.trans (rpow_le_rpow_of_exponent_le x.one.le (by norm_num))

theorem fixed_test (d : Band n t) (ht : h ≤ t) (hm : 0 < m)
    (μ : Babai.Law (ball S ((n:ℝ)^u)))
    (pay : (n:ℝ)^(1/10000:ℝ)*m ≤ (n:ℝ)^b) (room : u + b ≤ R)
    (sep : ∀ g ∈ ball S ((n:ℝ)^R), g^2 ≠ 1 → ((fixed g).card:ℝ) ≤ (n:ℝ)^ρ) :
    FixedTest ((((symmetrize (liftLaw μ))^2)^((m+254)/255))^255) h ((n:ℝ)^ρ) := by
  intro σ hσ k _ hk sq
  rw [← pow_mul, ← pow_mul] at hσ
  obtain ⟨v,hv,rfl⟩ := repeated (by positivity) μ hσ
  let w := 2*(((m+254)/255)*255)
  have price : (k:ℝ)*(w*(2*(n:ℝ)^u)) ≤ (n:ℝ)^R := by
    have e : (w:ℝ) ≤ 510*(m:ℝ) := by exact_mod_cast (show w ≤ 510*m by unfold w; omega)
    calc
      _ ≤ (t:ℝ)*(510*(m:ℝ)*(2*(n:ℝ)^u)) :=
        mul_le_mul (Nat.cast_le.mpr (hk.trans ht)) (mul_le_mul_of_nonneg_right e
          (by positivity)) (by positivity) (by positivity)
      _ = (n:ℝ)^u*(1020*t*m) := by ring
      _ ≤ (n:ℝ)^u*(n:ℝ)^b := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (reserve d) (Nat.cast_nonneg m)).trans pay) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add d.tall.pos]
        exact rpow_le_rpow_of_exponent_le d.tall.one.le room
  rw [← Subgroup.coe_pow, OrbitStart.fixed_eq]
  refine sep (v^k) (ball_mono price (mem_ball_pow (by positivity) hv)) ?_
  intro eq
  apply sq
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, eq]
  rfl

end Six.OrbitTest
