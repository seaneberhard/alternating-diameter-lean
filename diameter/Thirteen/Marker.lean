import Reduction.ReadKernelLaw
import Reduction.ReadPlainTail

/-! §6. The coefficient of a particular set of marked positions is bounded
by the kernel evaluated on precisely those positions. This keeps the
saving from every unmarked position in the fourth moment comparison. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Direct Overlap

variable {n k i j h p : ℕ} {B : Finset (A n)} {μ : Law B}

-- The private helpers of ReadKernelLaw are reproduced here so that
-- the exact expansion remains available before summing its coefficients.

private lemma marker_shared_size (X Y : Tuples n h) :
    (kernelShared X Y).card = (labels X ∩ labels Y).card := by
  have eq : (kernelShared X Y).map X = labels X ∩ labels Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map.mpr ⟨a,mem_univ _,rfl⟩,(mem_filter.mp ha).2⟩
    · intro hz
      obtain ⟨hx,hy⟩ := mem_inter.mp hz
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  rw [← eq, card_map]

private lemma marker_pair_error {a b x y e : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (he' : e ≤ 1)
    (ha : |a-x| ≤ e*x) (hb : |b-y| ≤ e*y) :
    |a*b-x*y| ≤ 3*e*(x*y) := by
  have hb' : |b| ≤ 2*y := by
    have t := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith only [t.1,t.2,hy,mul_le_mul_of_nonneg_right he' hy]
  calc
    _ = |(a-x)*b+x*(b-y)| := by congr 1; ring
    _ ≤ |(a-x)*b|+|x*(b-y)| := abs_add_le _ _
    _ ≤ (e*x)*(2*y)+x*(e*y) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx]
      exact add_le_add (mul_le_mul ha hb' (abs_nonneg _) (mul_nonneg he hx))
        (mul_le_mul_of_nonneg_left hb hx)
    _ = _ := by ring

/-- Each inverse prefix can be realised by an even permutation, independently
of the parity of the permutation originally giving that prefix. -/
private lemma marker_prefix_kernel (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (P X Y : Tuples n (i+j)) :
    let s := kernelShared (cut i j X).1 (cut i j Y).1
    let t := kernelShared (cut i j X).2 (cut i j Y).2
    let K := blockK n F.card i s.card * blockK n F.card j t.card
    |(μ.independent μ).prob (fun r => kernelPass i j X F r ∧ kernelPass i j Y F r) - K| ≤
      3*precision n k*K := by
  have tr := transitive (n:=n) (k:=i+j) (by omega)
  obtain ⟨v,hv⟩ := @MulAction.exists_smul_eq (A n) (Tuples n (i+j)) _ tr X P
  obtain ⟨w,hw⟩ := @MulAction.exists_smul_eq (A n) (Tuples n (i+j)) _ tr Y P
  have xv : X = v⁻¹ • P := eq_inv_smul_iff.mpr hv
  have yw : Y = w⁻¹ • P := eq_inv_smul_iff.mpr hw
  rw [xv, yw]
  dsimp only
  rw [marker_shared_size,marker_shared_size]
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have factor := joint_factor μ P F v w
  change (μ.independent μ).prob (fun r =>
    kernelPass i j (v⁻¹ • P) F r ∧ kernelPass i j (w⁻¹ • P) F r) = _ at factor
  rw [factor]
  exact marker_pair_error (blockK_nonneg _ _ _ _) (blockK_nonneg _ _ _ _) he
    (precision_lt hk₁ (by omega)).le
    (block_kernel hk large hi he hm F (cut i j P).1 v w)
    (block_kernel hk large hj he hm F (cut i j P).2 v w)

private lemma marker_full_sum {f : ℕ} (hf : f ≤ n) (hp : 2*h ≤ n) :
    ∃ c : Finset (Fin h) → ℝ, (∀ M, 0 ≤ c M) ∧
      ∀ S, blockK n f h (Finset.card S) = ∑ M, if M ⊆ S then c M else 0 := by
  obtain ⟨d,hd,hs⟩ := block_expansion hf hp
  refine ⟨fun M => d M.card,fun M => hd M.card,?_⟩
  intro S
  rw [hs, ← sum_filter]
  have eq : S.powerset = (univ.filter fun M => M ⊆ S) := by
    ext M
    simp only [mem_powerset, mem_filter, mem_univ, true_and]
  rw [eq]

private lemma marker_fixed_coefficients {f : ℕ} (hf : f ≤ n) (hi : 2*i ≤ n) (hj : 2*j ≤ n)
    (α : ℝ) :
    ∃ c : Finset (Fin i) × Finset (Fin j) → ℝ, (∀ M, 0 ≤ c M) ∧
      ∀ (S : Finset (Fin i)) (T : Finset (Fin j)),
        (blockK n f i S.card * blockK n f j T.card) / α^2 =
          ∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0 := by
  obtain ⟨a,ha,sa⟩ := marker_full_sum hf hi
  obtain ⟨b,hb,sb⟩ := marker_full_sum hf hj
  refine ⟨fun M => a M.1 * b M.2 / α^2,
    fun M => div_nonneg (mul_nonneg (ha _) (hb _)) (sq_nonneg _),?_⟩
  intro S T
  rw [sa, sb, Fintype.sum_prod_type, sum_mul, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro A _
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro D _
  by_cases u : A ⊆ S <;> by_cases v : D ⊆ T <;> simp [u,v,div_eq_mul_inv]

/-- The normalised exact kernel costs n/f for each shared position. -/
private lemma marker_size {f s t : ℕ} (hf : f ≤ n) (hpos : 0 < f)
    (hi : 2*i ≤ n) (hj : 2*j ≤ n) (hs : s ≤ i) (ht : t ≤ j) :
    (blockK n f i s * blockK n f j t) / (((f:ℝ)/n)^(i+j))^2 ≤
      ((n:ℝ)/f)^(s+t) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hpos hf)
  have fp : 0 < (f:ℝ) := Nat.cast_pos.mpr hpos
  have bp := div_pos fp np
  have block (a b : ℕ) (ha : 2*a ≤ n) :
      blockK n f a b ≤ ((f:ℝ)/n)^(2*a-b) := by
    simpa only [blockK, div_eq_mul_inv] using
      Plain.ordered_fraction hf (2*a-b) (by omega)
  rw [div_le_iff₀ (sq_pos_of_pos (pow_pos bp _))]
  refine (mul_le_mul (block i s hi) (block j t hj) (blockK_nonneg _ _ _ _)
    (pow_nonneg bp.le _)).trans ?_
  apply le_of_eq
  rw [← pow_add, show (n:ℝ)/f = ((f:ℝ)/n)⁻¹ by rw [inv_div], inv_pow,
    inv_mul_eq_div, eq_div_iff (pow_pos bp _).ne', ← pow_add, ← pow_mul,
    show 2*i-s+(2*j-t)+(s+t) = (i+j)*2 by omega]

/-- For each pair of marked subsets keep its own coefficient. The bound
comes from the positive expansion on that very pair of subsets. -/
theorem marker_coefficients {f : ℕ} (hf : f ≤ n) (hpos : 0 < f)
    (hi : 2*i ≤ n) (hj : 2*j ≤ n) :
    let α := ((f:ℝ)/n)^(i+j)
    let θ := ((slots f i / slots n i) * (slots f j / slots n j)) / α^2
    ∃ c : Finset (Fin i) × Finset (Fin j) → ℝ, (∀ M, 0 ≤ c M) ∧
      (∑ M, c M) = θ ∧
      (∀ M, c M ≤ ((n:ℝ)/f)^(M.1.card+M.2.card)) ∧
      ∀ (S : Finset (Fin i)) (T : Finset (Fin j)),
        (blockK n f i S.card * blockK n f j T.card) / α^2 =
          ∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0 := by
  intro α θ
  obtain ⟨c,hc,expansion⟩ := marker_fixed_coefficients hf hi hj α
  have scale : θ = (blockK n f i i * blockK n f j j) / α^2 := by
    simp only [θ, blockK, show 2*i-i = i by omega, show 2*j-j = j by omega, div_eq_mul_inv]
  have mass : (∑ M, c M) = θ := by
    rw [scale]
    simpa only [card_univ,Fintype.card_fin,subset_univ,and_self,↓reduceIte] using
      (expansion univ univ).symm
  refine ⟨c,hc,mass,?_,expansion⟩
  intro M
  have hs : M.1.card ≤ i := by simpa using card_le_univ M.1
  have ht : M.2.card ≤ j := by simpa using card_le_univ M.2
  refine le_trans ?_ (marker_size hf hpos hi hj hs ht)
  change c M ≤ (blockK n f i M.1.card * blockK n f j M.2.card) / α^2
  rw [expansion]
  let term (N : Finset (Fin i) × Finset (Fin j)) :=
    if N.1 ⊆ M.1 ∧ N.2 ⊆ M.2 then c N else 0
  have nn (N) : 0 ≤ term N := by
    unfold term
    split
    · exact hc N
    · exact le_rfl
  have self : term M = c M := by simp [term]
  exact self.symm.le.trans (single_le_sum (f := term) (fun N _ => nn N) (mem_univ M))

/-- The same family works for every choice of prefix and permutations.
Only the sets of positions shared within a block enter the kernel. -/
theorem marker_joint (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (hf : 0 < F.card) :
    let α := ((F.card:ℝ)/n)^(i+j)
    let θ := ((slots F.card i / slots n i) * (slots F.card j / slots n j)) / α^2
    θ ≤ ((n:ℝ)/F.card)^(i+j) ∧
    ∃ c : Finset (Fin i) × Finset (Fin j) → ℝ, (∀ M, 0 ≤ c M) ∧ (∑ M, c M) = θ ∧
      (∀ M, c M ≤ ((n:ℝ)/F.card)^(M.1.card+M.2.card)) ∧
      ∀ (P : Tuples n (i+j)) (v w : Equiv.Perm (Fin n)),
        let X := v⁻¹ • P
        let Y := w⁻¹ • P
        let S := kernelShared (cut i j X).1 (cut i j Y).1
        let T := kernelShared (cut i j X).2 (cut i j Y).2
        |(μ.independent μ).prob (fun r => kernelPass i j X F r ∧ kernelPass i j Y F r) / α^2 -
          (∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0)| ≤ 3*precision n k*θ := by
  intro α θ
  have hn : F.card ≤ n := by simpa using F.card_le_univ
  have hi' : 2*i ≤ n := by omega
  have hj' : 2*j ≤ n := by omega
  obtain ⟨c,hc,mass,bound,expansion⟩ := marker_coefficients hn hf hi' hj'
  change (∑ M, c M) = θ at mass
  change ∀ (S : Finset (Fin i)) (T : Finset (Fin j)),
    (blockK n F.card i S.card * blockK n F.card j T.card) / α^2 =
      ∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0 at expansion
  refine ⟨?_,c,hc,mass,bound,?_⟩
  · have scale : θ = (blockK n F.card i i * blockK n F.card j j) / α^2 := by
      simp only [θ, blockK, show 2*i-i = i by omega, show 2*j-j = j by omega, div_eq_mul_inv]
    rw [scale]
    exact marker_size hn hf hi' hj' le_rfl le_rfl
  intro P v w X Y S T
  have hK : blockK n F.card i S.card * blockK n F.card j T.card / α^2 ≤ θ := by
    rw [expansion, ← mass]
    exact sum_le_sum fun M _ => by split <;> [exact le_rfl; exact hc M]
  have he : 0 ≤ precision n k := by unfold precision; positivity
  rw [← expansion, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg α)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 3*precision n k))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (marker_prefix_kernel hk large hk₁ hi hj hm F P X Y) (sq_nonneg _)

/-- Put both sets of marked positions back into the full prefix. -/
def positions (M : Finset (Fin i) × Finset (Fin j)) : Finset (Fin (i+j)) :=
  M.1.map (Fin.castAddEmb j) ∪ M.2.map (Fin.natAddEmb i)

def blockLabels (i j : ℕ) (Y : Tuples n (i+j)) (a : Fin (i+j)) :=
  if a.val < i then labels (cut i j Y).1 else labels (cut i j Y).2

theorem block_subset (i j : ℕ) (Y : Tuples n (i+j)) (a : Fin (i+j)) :
    blockLabels i j Y a ⊆ labels Y := by
  intro z hz
  unfold blockLabels at hz
  split at hz
  · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨Fin.castAdd j b, mem_univ _, rfl⟩
  · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨Fin.natAdd i b, mem_univ _, rfl⟩

private lemma marker_map_shared (P Y : Tuples n p) (v : A n) (e : Fin h ↪ Fin p)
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

theorem position_event (P Y : Tuples n (i+j)) (v : A n)
    (M : Finset (Fin i) × Finset (Fin j)) :
    positions M ⊆ meets P (blockLabels i j Y) v ↔
      M.1 ⊆ kernelShared (cut i j (v⁻¹ • P)).1 (cut i j Y).1 ∧
      M.2 ⊆ kernelShared (cut i j (v⁻¹ • P)).2 (cut i j Y).2 := by
  rw [positions, union_subset_iff]
  refine and_congr (marker_map_shared P Y v (Fin.castAddEmb j) _ M.1 ?_)
    (marker_map_shared P Y v (Fin.natAddEmb i) _ M.2 ?_)
  · intro a
    exact ite_eq_left (show (Fin.castAdd j a).val < i from a.isLt)
  · intro a
    exact ite_eq_right (show ¬ (Fin.natAdd i a).val < i by rw [Fin.val_natAdd]; omega)

/-- The two blocks occupy disjoint sets of positions. -/
theorem positions_card (M : Finset (Fin i) × Finset (Fin j)) :
    (positions M).card = M.1.card + M.2.card := by
  have disj : Disjoint (M.1.map (Fin.castAddEmb j)) (M.2.map (Fin.natAddEmb i)) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := mem_map.mp hz
    obtain ⟨b,_,eq⟩ := mem_map.mp hz'
    have e : (Fin.natAdd i b).val = (Fin.castAdd j a).val := congrArg Fin.val eq
    rw [Fin.val_natAdd, Fin.val_castAdd] at e
    omega
  rw [positions, card_union_of_disjoint disj, card_map, card_map]

end Babai.Alt.Reading
end
