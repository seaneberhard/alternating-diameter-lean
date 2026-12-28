import Six.OrbitIndicator
import Six.OrbitDimension
import Six.OrbitSquare

/-! Averaging a character on distinct copies of a block product,
paper.tex lines 467–479. -/
noncomputable section
open Finset Equiv Real UnitaryRep
open Six.OrbitIndicator Six.OrbitSquare Six.OrbitTensor

namespace Six.OrbitCharacter

variable {G J W : Type} [Group G] [Fintype G] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W]

def place (i : J) (g : G) : J → G := fun j => if j = i then g else 1

def score (R : UnitaryRep (J → G) W) (i : J) :=
  (unif G).ex fun g => (R.character (place i (g^2))).re

theorem term {U : J → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (A : ∀ j, UnitaryRep G (U j)) (irr : ∀ j, (A j).IsIrreducible)
    (real : SquareGroup G) (i : J) :
    score (OrbitTensor.tensor A) i =
      (∏ j, (Fintype.card (U j):ℝ)) / Fintype.card (U i) := by
  have pt (x : G) : (OrbitTensor.tensor A).character (place i x) =
      (∏ j ∈ univ.erase i, (Fintype.card (U j):ℂ)) * (A i).character x := by
    rw [OrbitTensor.character_tensor,← prod_erase_mul _ _ (mem_univ i)]
    refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) ?_
    · simp [place,(mem_erase.mp hj).1]
    · simp [place]
  have z : (Fintype.card (U i):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (irr i).card_pos.ne'
  rw [score,ex_unif,← Complex.re_sum]
  simp only [pt,← Finset.mul_sum,real _ (irr i)]
  rw [← prod_erase_mul _ (fun j => (Fintype.card (U j):ℝ)) (mem_univ i),
      mul_div_cancel_right₀ _ z]
  rw [← Nat.cast_prod,← Nat.cast_prod]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem copies (k : ℕ) : (k:ℝ)^(255/256:ℝ) ≤ k := by
  rcases k with _|k
  · simp [zero_rpow (by norm_num : (255/256:ℝ) ≠ 0)]
  exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k)
    (by norm_num : (255/256:ℝ) ≤ 1)).trans (rpow_one _).le




omit [DecidableEq J] in
private theorem total {I : Type} [Fintype I] (hJ : Fintype.card J = 256)
    (k : I → ℕ) (u : I → J → ℝ) (hu : ∀ i j, 0 < u i j) :
    (∑ i, (k i:ℝ) * ∏ j, u i j)^(255/256:ℝ) ≤
      ∑ j, (1/256:ℝ) * ∑ i, (k i:ℝ) * ((∏ a, u i a)/u i j) := by
  have p (i : I) : 0 ≤ ∏ j, u i j := prod_nonneg fun j _ => (hu i j).le
  refine (OrbitSquare.concave _ _ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (p i))).trans ?_
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]
  refine sum_le_sum fun i _ => ?_
  rw [Real.mul_rpow (Nat.cast_nonneg _) (p i)]
  refine (mul_le_mul (copies (k i)) (OrbitDimension.contribution hJ _ (hu i))
    (Real.rpow_nonneg (p i) _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun j _ => mul_left_comm _ _ _)

theorem average (hJ : Fintype.card J = 256) (real : SquareGroup G)
    (R : UnitaryRep (J → G) W) :
    (Fintype.card W:ℝ)^(255/256:ℝ) ≤ ∑ i, (1/256:ℝ)*score R i := by
  obtain ⟨I,_,d,φ,hφ⟩ := exists_isCompleteFamily G
  let A (f : J → I) (j : J) := φ (f j)
  let X (f : J → I) := OrbitTensor.tensor (A f)
  have fam : IsCompleteFamily X := OrbitTensor.complete (fun _ : J => φ) (fun _ => hφ)
  let k (f : J → I) := multiplicity (X f) R
  let u (f : J → I) (j : J) := (Fintype.card (Fin (d (f j))):ℝ)
  have hu (f : J → I) (j : J) : 0 < u f j := Nat.cast_pos.mpr (hφ.isIrreducible _).card_pos
  have size : (Fintype.card W:ℝ) = ∑ f, (k f:ℝ)*∏ j, u f j := by
    rw [fam.card_eq_sum R]
    simp only [k,u,Fintype.card_pi,Nat.cast_sum,Nat.cast_mul,Nat.cast_prod]
  have eq (i : J) : score R i =
      ∑ f, (k f:ℝ) * ((∏ a, u f a) / u f i) := by
    simp only [score, fam.character_eq_sum R, Complex.re_sum, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im,zero_mul,sub_zero,Law.ex_sum,Law.ex_const_mul]
    refine sum_congr rfl fun f _ => ?_
    exact congrArg ((k f:ℝ) * ·) (term (A f) (fun _ => hφ.isIrreducible _) real i)
  simp only [size,eq]
  exact total hJ k u hu

end Six.OrbitCharacter
