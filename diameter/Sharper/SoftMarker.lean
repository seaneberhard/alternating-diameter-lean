import EdgeMain
import SoftBase

/-! The marker expansion at relative error n^(-k). Only the two blocks
need to be tested, each on the union of its two prescribed prefixes. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Direct Overlap

variable {n k i j h : ℕ} {B : Finset (A n)} {μ : Law B}

private lemma soft_shared_size (X Y : Tuples n h) :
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

private lemma soft_pair_error {a b x y e : ℝ}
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
private lemma soft_prefix_kernel (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (softError n k))
    (F : Finset (Fin n)) (P X Y : Tuples n (i+j)) :
    let s := kernelShared (cut i j X).1 (cut i j Y).1
    let t := kernelShared (cut i j X).2 (cut i j Y).2
    let K := blockK n F.card i s.card * blockK n F.card j t.card
    |(μ.independent μ).prob (fun r => kernelPass i j X F r ∧ kernelPass i j Y F r) - K| ≤
      3*softError n k*K := by
  have tr := transitive (n:=n) (k:=i+j) (by omega)
  obtain ⟨v,hv⟩ := @MulAction.exists_smul_eq (A n) (Tuples n (i+j)) _ tr X P
  obtain ⟨w,hw⟩ := @MulAction.exists_smul_eq (A n) (Tuples n (i+j)) _ tr Y P
  have xv : X = v⁻¹ • P := eq_inv_smul_iff.mpr hv
  have yw : Y = w⁻¹ • P := eq_inv_smul_iff.mpr hw
  rw [xv, yw]
  dsimp only
  rw [soft_shared_size,soft_shared_size]
  have he : 0 ≤ softError n k := by unfold softError; positivity
  have factor := joint_factor μ P F v w
  change (μ.independent μ).prob (fun r =>
    kernelPass i j (v⁻¹ • P) F r ∧ kernelPass i j (w⁻¹ • P) F r) = _ at factor
  rw [factor]
  exact soft_pair_error (blockK_nonneg _ _ _ _) (blockK_nonneg _ _ _ _) he
    (soft_lt hk₁ (by omega)).le
    (block_kernel hk large hi he hm F (cut i j P).1 v w)
    (block_kernel hk large hj he hm F (cut i j P).2 v w)

/-- The normalised exact kernel costs n/f for each shared position. -/
private lemma soft_size {f s t : ℕ} (hf : f ≤ n) (hpos : 0 < f)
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

/-- The same family works for every choice of prefix and permutations.
Only the sets of positions shared within a block enter the kernel. -/
theorem marker_soft (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (softError n k))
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
          (∑ M, if M.1 ⊆ S ∧ M.2 ⊆ T then c M else 0)| ≤ 3*softError n k*θ := by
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
    exact soft_size hn hf hi' hj' le_rfl le_rfl
  intro P v w X Y S T
  have hK : blockK n F.card i S.card * blockK n F.card j T.card / α^2 ≤ θ := by
    rw [expansion, ← mass]
    exact sum_le_sum fun M _ => by split <;> [exact le_rfl; exact hc M]
  have he : 0 ≤ softError n k := by unfold softError; positivity
  rw [← expansion, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg α)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 3*softError n k))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (soft_prefix_kernel hk large hk₁ hi hj hm F P X Y) (sq_nonneg _)

end Babai.Alt.Reading
end
