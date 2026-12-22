import Reduction.ReadKernelLaw

/-! The random set of Lemma 10.4 and its use in the signed comparison.
The coefficient law and the kernel are fixed before P, v and w are chosen. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Plain
open Direct Overlap

variable {n k i j p h : ℕ} {B : Finset (A n)} {μ : Law B}

/-- At zero mass any probability law is valid. This avoids adding a size
hypothesis on the blocks just to express the mixture as a probability. -/
private lemma normalize {T : Type} [Fintype T] [Nonempty T] {θ : ℝ}
    (c : T → ℝ) (hc : ∀ m, 0 ≤ c m) (hs : ∑ m, c m = θ) :
    ∃ ρ : Law (univ : Finset T), ∀ m, θ * ρ.weight m = c m := by
  have nn : 0 ≤ θ := hs ▸ sum_nonneg (fun m _ => hc m)
  rcases nn.eq_or_lt with h | h
  · refine ⟨Law.uniform univ_nonempty, ?_⟩
    intro m
    have b : c m ≤ θ := (single_le_sum (f:=c) (fun a _ => hc a) (mem_univ m)).trans_eq hs
    rw [← h, zero_mul]
    exact le_antisymm (hc m) (b.trans_eq h.symm)
  refine ⟨Law.tilt (fun m _ => hc m) hs h, ?_⟩
  intro m
  rw [Law.tilt_weight (mem_univ m), mul_inv_cancel_left₀ h.ne']

/-- The probability version of (10.5), simultaneously for all prefixes
and arbitrary permutations of the letters. -/
theorem normalized_joint (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) :
    let α := ((F.card:ℝ)/n)^(i+j)
    let θ := ((slots F.card i / slots n i) * (slots F.card j / slots n j)) / α^2
    θ ≤ (n:ℝ)^((53/100:ℝ)*↑(i+j)) ∧
    ∃ ρ : Law (univ : Finset (Finset (Fin i) × Finset (Fin j))),
      ∀ (P : Tuples n (i+j)) (v w : Equiv.Perm (Fin n)),
        let X := v⁻¹ • P
        let Y := w⁻¹ • P
        let S := kernelShared (cut i j X).1 (cut i j Y).1
        let T := kernelShared (cut i j X).2 (cut i j Y).2
        |(μ.independent μ).prob (fun r => kernelPass i j X F r ∧ kernelPass i j Y F r) / α^2 -
          θ * ρ.prob (fun M => M.1 ⊆ S ∧ M.2 ⊆ T)| ≤ 3*precision n k*θ := by
  intro α θ
  obtain ⟨bound,c,hc,hs,error⟩ := lemma10_4 hk large hk₁ hi hj hm F hf
  obtain ⟨ρ,hρ⟩ := normalize c hc hs
  refine ⟨bound, ρ, ?_⟩
  intro P v w X Y S T
  have eq : θ * ρ.prob (fun M => M.1 ⊆ S ∧ M.2 ⊆ T) =
      ∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0 := by
    rw [Law.prob, ρ.weighted, mul_sum]
    apply sum_congr rfl
    intro M _
    by_cases h : M.1 ⊆ S ∧ M.2 ⊆ T
    · rw [bit_yes h, ite_eq_left h, mul_one]
      exact hρ M
    rw [bit_no h, ite_eq_right h, mul_zero, mul_zero]
  rw [eq]
  exact error P v w

/-- Put both sets of marked positions back into the full prefix. -/
private def positions (M : Finset (Fin i) × Finset (Fin j)) : Finset (Fin (i+j)) :=
  M.1.map (Fin.castAddEmb j) ∪ M.2.map (Fin.natAddEmb i)

private def blockLabels (i j : ℕ) (Y : Tuples n (i+j)) (a : Fin (i+j)) :=
  if a.val < i then labels (cut i j Y).1 else labels (cut i j Y).2

private lemma block_subset (i j : ℕ) (Y : Tuples n (i+j)) (a : Fin (i+j)) :
    blockLabels i j Y a ⊆ labels Y := by
  intro z hz
  unfold blockLabels at hz
  split at hz
  · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨Fin.castAdd j b, mem_univ _, rfl⟩
  · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨Fin.natAdd i b, mem_univ _, rfl⟩

private lemma map_shared (P Y : Tuples n p) (v : A n) (e : Fin h ↪ Fin p)
    (D : Fin p → Finset (Fin n)) (M : Finset (Fin h))
    (same : ∀ a, D (e a) = labels (face e Y)) :
    M.map e ⊆ meets P D v ↔ M ⊆ kernelShared (face e (v⁻¹ • P)) (face e Y) := by
  have mem (a : Fin h) :
      e a ∈ meets P D v ↔ a ∈ kernelShared (face e (v⁻¹ • P)) (face e Y) := by
    simp only [meets, kernelShared, mem_filter, mem_univ, true_and, same]
    rfl
  constructor
  · exact fun h a ha => (mem a).mp (h (mem_map.mpr ⟨a, ha, rfl⟩))
  intro h b hb
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
  exact (mem a).mpr (h ha)

private lemma position_event (P Y : Tuples n (i+j)) (v : A n)
    (M : Finset (Fin i) × Finset (Fin j)) :
    positions M ⊆ meets P (blockLabels i j Y) v ↔
      M.1 ⊆ kernelShared (cut i j (v⁻¹ • P)).1 (cut i j Y).1 ∧
      M.2 ⊆ kernelShared (cut i j (v⁻¹ • P)).2 (cut i j Y).2 := by
  rw [positions, union_subset_iff]
  refine and_congr (map_shared P Y v (Fin.castAddEmb j) _ M.1 ?_)
    (map_shared P Y v (Fin.natAddEmb i) _ M.2 ?_)
  · intro a
    exact ite_eq_left (show (Fin.castAdd j a).val < i from a.isLt)
  · intro a
    exact ite_eq_right (show ¬ (Fin.natAdd i a).val < i by rw [Fin.val_natAdd]; omega)

/-- Express the same probability law in the form needed by positive_cutoff. -/
private lemma probability_positive
    (ρ : Law (univ : Finset (Finset (Fin i) × Finset (Fin j))))
    {a : ℝ} (ha : 0 ≤ a) :
    Positive (fun I => a * ρ.prob (fun M => positions M ⊆ I)) := by
  refine ⟨Finset (Fin i) × Finset (Fin j), inferInstance, fun M => a * ρ.weight M,
    positions, fun M => mul_nonneg ha (ρ.weight_nonneg M), ?_⟩
  intro I
  dsimp only
  rw [Law.prob, ρ.weighted, mul_sum]
  apply sum_congr rfl
  intro M _
  by_cases h : positions M ⊆ I
  · rw [bit_yes h, ite_eq_left h, mul_one]
  rw [bit_no h, ite_eq_right h, mul_zero, mul_zero]

/-- Only the sets of allowed inverse labels change with P and w.
The kernel, its positive expansion and the bound hold uniformly. -/
theorem common_joint_exact (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) :
    let α := ((F.card:ℝ)/n)^(i+j)
    let θ := ((slots F.card i / slots n i) * (slots F.card j / slots n j)) / α^2
    let M := α^2 * θ
    M ≤ α^2 * (n:ℝ)^((53/100:ℝ)*↑(i+j)) ∧
    ∃ K : Finset (Fin (i+j)) → ℝ, Positive K ∧ (∀ I, |K I| ≤ M) ∧
      ∀ (P : Tuples n (i+j)) (w : A n), ∃ D : Fin (i+j) → Finset (Fin n),
        (∀ a, D a ⊆ labels (w⁻¹ • P)) ∧
        ∀ v, |(μ.independent μ).prob (fun t => jointEvent P F t v ∧ jointEvent P F t w) -
          K (meets P D v)| ≤ 3*precision n k*M := by
  intro α θ M
  obtain ⟨bound,ρ,error⟩ := normalized_joint hk large hk₁ hi hj hm F hf
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have fp : 0 < (F.card:ℝ) := lt_of_lt_of_le (rpow_pos_of_pos np _) hf
  have ap : 0 < α := by unfold α; positivity
  have scale : 0 ≤ α^2 * θ := by unfold θ slots; positivity
  refine ⟨mul_le_mul_of_nonneg_left bound (sq_nonneg _),?_⟩
  let K (I : Finset (Fin (i+j))) := α^2 * θ * ρ.prob (fun m => positions m ⊆ I)
  refine ⟨K,probability_positive ρ scale,?_,?_⟩
  · intro I
    unfold K
    rw [abs_of_nonneg (mul_nonneg scale (ρ.prob_nonneg _))]
    exact mul_le_of_le_one_right scale (ρ.prob_le_one _)
  intro P w
  let D := blockLabels i j (w⁻¹ • P)
  refine ⟨D,block_subset i j (w⁻¹ • P),?_⟩
  intro v
  let x := (μ.independent μ).prob (fun t => jointEvent P F t v ∧ jointEvent P F t w)
  let y := ρ.prob (fun m => positions m ⊆ meets P D v)
  have eq : y = ρ.prob (fun m =>
      m.1 ⊆ kernelShared (cut i j (v⁻¹ • P)).1 (cut i j (w⁻¹ • P)).1 ∧
      m.2 ⊆ kernelShared (cut i j (v⁻¹ • P)).2 (cut i j (w⁻¹ • P)).2) :=
    ρ.prob_congr (fun m _ => position_event P (w⁻¹ • P) v m)
  have err : |x / α^2 - θ*y| ≤ 3*precision n k*θ := by
    rw [eq]
    exact error P v.val w.val
  calc
    |x - α^2*θ*y| = |α^2 * (x / α^2 - θ*y)| := by
      have cancel : α^2 * (x / α^2) = x := by
        rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ (sq_pos_of_pos ap).ne', mul_one]
      rw [mul_sub, cancel, mul_assoc]
    _ = α^2 * |x / α^2 - θ*y| := by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ α^2 * (3*precision n k*θ) := mul_le_mul_of_nonneg_left err (sq_nonneg _)
    _ = 3*precision n k*(α^2*θ) := by ring

#print axioms common_joint_exact

end Babai.Alt.Reading.Plain
end
