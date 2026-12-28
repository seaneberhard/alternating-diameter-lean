import Six.Reduction
import Six.TraceLazy

/-! The walk in Sections 15 and 17 on the original Cayley graph. -/
noncomputable section
open Real Equiv GroupDiameter Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple Diameter250
namespace Six.OnAlt
open TraceRegular TraceFinal
variable {n : ℕ} {S : Finset (A n)}

def length (S : Finset (A n)) (g : A n) : ℝ :=
  (SimpleGraph.mulCayley (S : Set (A n))).dist 1 g

lemma length_nonneg (S : Finset (A n)) (g : A n) : 0 ≤ length S g := Nat.cast_nonneg _
lemma length_unit (S : Finset (A n)) : length S 1 = 0 := by simp [length]

lemma length_iff (gen : Subgroup.closure (S : Set (A n)) = ⊤) {g : A n} {a : ℝ}
    (ha : 0 ≤ a) : length S g ≤ a ↔ g ∈ ball S a := by
  cases subsingleton_or_nontrivial (A n) with
  | inl trivialG =>
    rw [Subsingleton.elim g 1, length_unit]
    simp [ha]
  | inr nt =>
    simpa only [length, inv_one, one_mul] using dist_iff gen 1 g ha

lemma length_here (gen : Subgroup.closure (S : Set (A n)) = ⊤) (g : A n) :
    g ∈ ball S (length S g) := (length_iff gen (length_nonneg _ _)).mp le_rfl

lemma length_sub (gen : Subgroup.closure (S : Set (A n)) = ⊤) (g h : A n) :
    length S (g*h) ≤ length S g + length S h :=
  (length_iff gen (add_nonneg (length_nonneg _ _) (length_nonneg _ _))).mpr
    (mem_ball_mul (length_nonneg _ _) (length_nonneg _ _) (length_here gen g) (length_here gen h))

lemma length_inv (gen : Subgroup.closure (S : Set (A n)) = ⊤) (g : A n) :
    length S g⁻¹ = length S g := by
  have le (u : A n) : length S u⁻¹ ≤ length S u :=
    (length_iff gen (length_nonneg _ _)).mpr (mem_ball_inv (length_here gen u))
  exact le_antisymm (le g) (by simpa using le g⁻¹)

def cutoff (n : ℕ) := ⌊(n:ℝ)^(0.56:ℝ)⌋₊

theorem cutoff_pos (hn : Room n) : 0 < cutoff n :=
  Nat.floor_pos.mpr (one_le_rpow hn.one.le (by norm_num))

lemma power_word (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    {u : A n} (hu : u ∈ ball S ((n:ℝ)^(1.066:ℝ))) :
    (cutoff n:ℝ) * length S u ≤ (n:ℝ)^(1.626:ℝ) := by
  have c := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg n) (0.56:ℝ))
  have l := (length_iff gen (by positivity)).mpr hu
  exact (mul_le_mul c l (length_nonneg _ _) (by positivity)).trans
    (by rw [← rpow_add hn.pos]; norm_num)

/-- Build the first positive walk. The output for z is a simultaneous
bound on the two components, with no independence assumption. -/
theorem lazy_construction (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (V : Law (A n)) {u : A n} (hu : u ∈ ball S ((n:ℝ)^(1.066:ℝ)))
    (hv : ∀ g, V.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(1.626:ℝ)))
    (run : ∀ {k}, 0 < k → k ≤ Fintype.card (A n) →
      ∀ z : Vector n k, Energy z V ≤ 4 →
      (∀ j : ℕ, D z (u ^ j) ≤ 6 * (1 + (j:ℝ) / cutoff n)) →
      (∃ g, (n:ℝ)^(3.59:ℝ) < D z g) → ∃ Q, Dynamics z Q) : Construction n S := by
  let p := TraceLazy.law V.mass u (cutoff n)
  let μ := Law.ofMass p (TraceLazy.law_nonneg _ V.mass_nonneg _ _)
    (TraceLazy.law_mass _ V.sum_mass _ _)
  have eq : μ.mass = p := funext fun g => Law.mass_ofMass _ _ _ _
  refine ⟨μ, ?_, ?_, ?_⟩
  · rw [eq]
    exact TraceLazy.law_positive _ V.sum_mass V.mass_nonneg _ _
  · intro g hg
    rw [eq] at hg
    rw [← length_iff gen (by positivity)]
    exact TraceLazy.law_radius _ (length_nonneg S) (length_unit S)
      (length_sub gen) (length_inv gen) _ V.mass
      (fun v h => (length_iff gen (by positivity)).mpr (hv v h))
      (power_word hn gen hu) _ hg
  · intro k hk hkn z hz big
    rw [Energy, eq] at hz
    obtain ⟨v,b⟩ := TraceLazy.component_energy _ V.mass_nonneg u (cutoff n) z hz
    exact run hk hkn z v (TraceLazy.all_powers u z b (cutoff_pos hn)) big

end Six.OnAlt
#print axioms Six.OnAlt.lazy_construction
