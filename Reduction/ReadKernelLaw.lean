import Reduction.ReadJoint

/-! Lemma 10.4. A single family of coefficients on subsets of the two
position blocks works simultaneously for all prefixes and permutations. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Direct Overlap

variable {n k i j h : ℕ} {B : Finset (A n)} {μ : Law B}

/-- Positions of the first inverse block shared with the second copy. -/
def kernelShared (X Y : Tuples n h) : Finset (Fin h) :=
  univ.filter fun a => X a ∈ labels Y

/-- X is the full inverse prefix. The two auxiliaries act on separate blocks. -/
def kernelPass (i j : ℕ) (X : Tuples n (i+j)) (F : Finset (Fin n)) (t : A n × A n) :=
  inside (cut i j X).1 (movedSet t.1 F) ∧ inside (cut i j X).2 (movedSet t.2 F)

private lemma shared_size (X Y : Tuples n h) :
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

private lemma pair_error {a b x y e : ℝ}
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
private lemma prefix_kernel (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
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
  rw [shared_size,shared_size]
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have factor := joint_factor μ P F v w
  change (μ.independent μ).prob (fun r =>
    kernelPass i j (v⁻¹ • P) F r ∧ kernelPass i j (w⁻¹ • P) F r) = _ at factor
  rw [factor]
  exact pair_error (blockK_nonneg _ _ _ _) (blockK_nonneg _ _ _ _) he
    (precision_lt hk₁ (by omega)).le
    (block_kernel hk large hi he hm F (cut i j P).1 v w)
    (block_kernel hk large hj he hm F (cut i j P).2 v w)

private lemma full_sum {f : ℕ} (hf : f ≤ n) (hp : 2*h ≤ n) :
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

private lemma fixed_coefficients {f : ℕ} (hf : f ≤ n) (hi : 2*i ≤ n) (hj : 2*j ≤ n)
    (α : ℝ) :
    ∃ c : Finset (Fin i) × Finset (Fin j) → ℝ, (∀ M, 0 ≤ c M) ∧
      ∀ (S : Finset (Fin i)) (T : Finset (Fin j)),
        (blockK n f i S.card * blockK n f j T.card) / α^2 =
          ∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0 := by
  obtain ⟨a,ha,sa⟩ := full_sum hf hi
  obtain ⟨b,hb,sb⟩ := full_sum hf hj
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

/-- The exact scale and a common positive expansion of the normalised kernel.
The pair of finite subsets is one subset of the disjoint union of the two
position blocks. Its coefficients sum to θ before any permutations are chosen. -/
theorem lemma10_4 (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) :
    let α := ((F.card:ℝ)/n)^(i+j)
    let θ := ((slots F.card i / slots n i) * (slots F.card j / slots n j)) / α^2
    θ ≤ (n:ℝ)^((53/100:ℝ)*↑(i+j)) ∧
    ∃ c : Finset (Fin i) × Finset (Fin j) → ℝ, (∀ M, 0 ≤ c M) ∧ (∑ M, c M) = θ ∧
      ∀ (P : Tuples n (i+j)) (v w : Equiv.Perm (Fin n)),
        let X := v⁻¹ • P
        let Y := w⁻¹ • P
        let S := kernelShared (cut i j X).1 (cut i j Y).1
        let T := kernelShared (cut i j X).2 (cut i j Y).2
        |(μ.independent μ).prob (fun r => kernelPass i j X F r ∧ kernelPass i j Y F r) / α^2 -
          (∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0)| ≤ 3*precision n k*θ := by
  intro α θ
  have hn : 1 ≤ n := by omega
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have fp : 0 < (F.card:ℝ) := lt_of_lt_of_le (rpow_pos_of_pos np _) hf
  have ap : 0 < α := by unfold α; positivity
  have scale : θ = (blockK n F.card i i * blockK n F.card j j) / α^2 := by
    simp only [θ, blockK, show 2*i-i = i by omega, show 2*j-j = j by omega, div_eq_mul_inv]
  constructor
  · rw [scale, div_le_iff₀ (sq_pos_of_pos ap)]
    refine (mul_le_mul (block_exact_size hn le_rfl F hf) (block_exact_size hn le_rfl F hf)
      (blockK_nonneg _ _ _ _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← Real.rpow_add np,
      show 2*i+2*j = (i+j)*2 by omega, pow_mul, ← mul_add, ← Nat.cast_add]
    exact (mul_comm _ _).le
  obtain ⟨c,hc,expansion⟩ := fixed_coefficients (i:=i) (j:=j)
    (show F.card ≤ n by simpa using F.card_le_univ) (by omega) (by omega) α
  have mass : (∑ M, c M) = θ := by
    rw [scale]
    simpa only [card_univ,Fintype.card_fin,subset_univ,and_self,↓reduceIte] using
      (expansion univ univ).symm
  refine ⟨c,hc,mass,?_⟩
  intro P v w X Y S T
  have hK : blockK n F.card i S.card * blockK n F.card j T.card / α^2 ≤ θ := by
    rw [expansion, ← mass]
    exact sum_le_sum fun M _ => by split <;> [exact le_rfl; exact hc M]
  have he : 0 ≤ precision n k := by unfold precision; positivity
  rw [← expansion, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg α)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 3*precision n k))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (prefix_kernel hk large hk₁ hi hj hm F P X Y) (sq_nonneg _)

end Babai.Alt.Reading
end

