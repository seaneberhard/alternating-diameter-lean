import Reduction.Laws
import GroupDiameter.Statements
import GroupDiameter.Sign

/-!
# From relative tuple laws to collision mixing

The underlying probability is preserved exactly.  No symmetry, lower bound on
atom weights, or invariance under conjugation is used in this transfer.
-/
noncomputable section
open Real Equiv GroupDiameter Vtlean.NonVN Vtlean.FiniteSimple Babai.Alt

namespace Diameter250

variable {n t : ℕ} {S : Finset (A n)} {B : Finset (A n)} {r ε : ℝ}

/-- View an alternating-group law as a law on permutations. -/
def liftLaw (μ : Babai.Law B) : Law (Perm (Fin n)) where
  ex f := μ.mean (fun g => f g.val)
  isAverage := by
    refine ⟨↥B, inferInstance, fun g => μ.weight g.val, fun g => g.val.val,
      fun g => μ.weight_nonneg g.val, ?_, fun f => ?_⟩
    · rw [Finset.sum_coe_sort]
      exact μ.sum_weight
    · rw [μ.weighted]
      exact (Finset.sum_coe_sort B (fun a => μ.weight a * f a.val)).symm

/-- The support is contained in the original ball, including its parity. -/
lemma liftLaw_support (μ : Babai.Law B) {g : Perm (Fin n)}
    (hg : g ∈ (liftLaw μ).support) : ∃ a ∈ B, a.val = g := by
  classical
  by_contra! h
  apply Law.mem_support.mp hg
  rw [Law.mass, Law.pr_eq]
  change μ.mean (fun a => if a.val = g then 1 else 0) = 0
  rw [μ.weighted]
  exact Finset.sum_eq_zero fun a ha => by simp [h a ha]

/-- Each row has sum one, and each entry is at most twice its uniform value. -/
lemma liftLaw_mixes {μ : Babai.Law B} (ht : t ≤ n) (he : ε ≤ 1)
    (hm : μ.Mixes (Tuples n t) ε) : Mixes (liftLaw μ) t := by
  classical
  let N : ℝ := Fintype.card (Tuple n t)
  have : Nonempty (Tuple n t) := ⟨Fin.castLEEmb ht⟩
  have hN : 0 < N := by unfold N; positivity
  let p (x y : Tuple n t) := (liftLaw μ).pr fun g => g • x = y
  have row (x : Tuple n t) : ∑ y, p x y = 1 :=
    ((liftLaw μ).map (fun g => g • x)).sum_pr
  have cap (x y : Tuple n t) : p x y ≤ 2 * N⁻¹ := by
    have b := (abs_le.mp (Babai.Law.mixes_iff.mp hm x y)).2
    have hb : p x y - N⁻¹ ≤ ε * N⁻¹ := by
      unfold p
      rw [Law.pr_eq]
      exact b
    linarith only [hb, mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hN.le)]
  refine ⟨ht, ?_⟩
  unfold collisions
  calc
    _ ≤ ∑ x : Tuple n t, ∑ y : Tuple n t, (2 * N⁻¹) * p x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (cap x y) ((liftLaw μ).pr_nonneg _)
    _ = 2 := by
      simp only [← Finset.mul_sum, row, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change 2 * (N * N⁻¹) = 2
      field_simp

/-- The measures in a product may be different. -/
lemma product_support (hr : 0 ≤ r) (ms : List (Law (Perm (Fin n))))
    (hs : ∀ μ ∈ ms, ∀ g ∈ μ.support, ∃ a ∈ ball S r, a.val = g)
    {g : Perm (Fin n)} (hg : g ∈ ms.prod.support) :
    ∃ a ∈ ball S (ms.length * r), a.val = g := by
  induction ms generalizing g with
  | nil =>
    change g ∈ (Law.pure (1 : Perm (Fin n))).support at hg
    simp only [Law.support_pure, Finset.mem_singleton] at hg
    exact ⟨1, one_ball _ _, hg.symm⟩
  | cons μ ms ih =>
    rw [List.prod_cons] at hg
    change g ∈ (μ.bind fun x => ms.prod.map fun y => x * y).support at hg
    obtain ⟨x, hx, hxy⟩ := Law.mem_support_bind.mp hg
    obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.mp hxy
    obtain ⟨a, ha, rfl⟩ := hs μ List.mem_cons_self x hx
    obtain ⟨b, hb, rfl⟩ := ih (fun ν hν => hs ν (List.mem_cons_of_mem _ hν)) hy
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact ⟨a*b, mem_ball_mul hr (by positivity) ha hb, rfl⟩

/-- Near-uniformity up to sign gives full coverage at exactly the product radius. -/
lemma coverage (hn : 5 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ r) {μ : Law (Perm (Fin n))}
    (hs : ∀ g ∈ μ.support, ∃ a ∈ ball S r, a.val = g)
    (h : UniformUpToSign ε μ) (he : ε < 1) : diam S ≤ r := by
  have : IsSimpleGroup (A n) := simple hn
  have hb : μ.ex sgn = 1 := by
    rw [← μ.ex_const 1]
    apply μ.ex_congr_support
    intro g hg
    obtain ⟨a, -, rfl⟩ := hs g hg
    exact sgn_of_even a.property
  apply (diam_le_iff hS hr).mpr
  intro a
  have ha : a.val ∈ μ.support := h.mem_support he (by rw [hb, sgn_of_even a.property]; norm_num)
  obtain ⟨b, hbr, eq⟩ := hs _ ha
  exact (Subtype.ext eq : b = a) ▸ hbr

/-- The exact transfer of the full-group theorem, before estimating its cost. -/
theorem diameter_of_whole (H : WholeGroup) :
    ∃ C : ℝ, ∀ {n t m : ℕ} {S : Finset (A n)} {r : ℝ},
      5 ≤ n → Subgroup.closure (S : Set (A n)) = ⊤ → 0 ≤ r →
      PastThreshold n t → Level S r t → C < n →
      C * (log n / log t) ^ (30 * log n) ≤ m → diam S ≤ m * r := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, ?_⟩
  intro n t m S r hn hS hr hp hl hCn hcost
  obtain ⟨-, μ, hm⟩ := hl
  have ht := hp.two_le
  let ms := List.replicate m (liftLaw μ)
  have len : ms.length = m := List.length_replicate
  have h := hC n t ms hp (by
    intro ν hν
    have eq := (List.mem_replicate.mp hν).2
    subst ν
    exact liftLaw_mixes hp.le (precision_lt (by omega) (by omega)).le hm) (by rwa [len])
  refine coverage hn hS (by positivity) ?_ h ((div_lt_one (by positivity : (0:ℝ) < n)).mpr hCn)
  intro g hg
  rw [← len]
  apply product_support hr ms _ hg
  intro ν hν g' hg'
  rw [(List.mem_replicate.mp hν).2] at hg'
  exact liftLaw_support μ hg'

end Diameter250
