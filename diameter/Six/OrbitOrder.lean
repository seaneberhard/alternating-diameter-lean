import Six.OrbitLaw
import Six.OrbitCutoff
import Six.OrbitAccuracy

/-! The odd-path product of order greater than the cube, with explicit
uniform bounds. See paper.tex, lines 608–615, 1055, 1179, 3198 and 3222. -/

open Equiv Finset Real Six.OrbitLaw

namespace Six.OrbitOrder

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V]
    {p : V → ℝ} {g : V → Perm α}

/-- One draw simultaneously realises every path needed for the order bound. -/
theorem large_order (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hm : Marginals p g ⌈10 * log (Fintype.card α)⌉₊ ((Fintype.card α:ℝ)^(-0.005:ℝ)))
    (hn : 10^12 ≤ log (Fintype.card α)) (a : Perm α) (hh : a ^ 2 = 1)
    (hf : (Fintype.card α:ℝ)^(0.5054:ℝ) ≤ ((univ.filter fun x => a x = x).card:ℝ))
    (hf' : ((univ.filter fun x => a x = x).card:ℝ) ≤ (Fintype.card α:ℝ)^(0.808:ℝ)) :
    ∃ i, 0 < p i ∧ Fintype.card α ^ 3 < orderOf (a * (g i * a * (g i)⁻¹)) := by
  let n := Fintype.card α
  let s := ⌈10 * log n⌉₊
  let f := (univ.filter fun x => a x = x).card
  let e := (n:ℝ)^(-0.005:ℝ)
  obtain ⟨he,heu,he16,hf2,hs2,hsize,_,hn8,_⟩ := OrbitCutoff.cutoff n f hn hf hf'
  have heI : 16 * ((indices s).card:ℝ) * e < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_indices s)) (by norm_num)) he.le) he16
  have hi (i : ℕ) (hit : i ∈ indices s) : 2*i*(f+1+2*i) ≤ n := by
    have a := mem_indices hit
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) hsize
  have hd (i : ℕ) (hit : i ∈ indices s) :
      (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hs2
    have a := mem_indices hit
    exact_mod_cast (show 2*i+1+(2*i+1) ≤ 2*s by omega)
  obtain ⟨z,hz,paths⟩ := OrbitAccuracy.exists_paths_of_accuracy a hh (indices s) p g
    (n:=n) (f:=f) rfl rfl hp ht (by omega) he.le heu heI hf2 hi hd
    (fun i hit x y => (hm _ (by have := mem_indices hit; change _ ≤ 2*s; omega) x y).1)
    (fun i hit x y => (hm _ (by have := mem_indices hit; change _ ≤ 2*s; omega) x y).2)
  exact ⟨z,hz,order_of_paths hn8 (Nat.le_ceil _) hh paths⟩



/-- The same experiment supplies the conjugator for the power selection
argument with any prescribed cost on a permutation group. -/
theorem supply {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hm : Marginals p g ⌈10 * log (Fintype.card α)⌉₊ ((Fintype.card α:ℝ)^(-0.005:ℝ)))
    (hs : ∀ i, 0 < p i → g i ∈ G ∧ D (g i) ≤ R)
    (hn : 10^12 ≤ log (Fintype.card α)) (a : Perm α) (hh : a ^ 2 = 1)
    (hf : (Fintype.card α:ℝ)^(0.5054:ℝ) ≤ ((univ.filter fun x => a x = x).card:ℝ))
    (hf' : ((univ.filter fun x => a x = x).card:ℝ) ≤ (Fintype.card α:ℝ)^(0.808:ℝ)) :
    ∃ v ∈ G, D v ≤ R ∧ 2 * Fintype.card α < orderOf (a * (v * a * v⁻¹)) := by
  obtain ⟨i,hi,ho⟩ := large_order hp ht hm hn a hh hf hf'
  refine ⟨g i, (hs i hi).1, (hs i hi).2, lt_of_le_of_lt ?_ ho⟩
  obtain ⟨_,_,_,_,_,_,_,hn8,_⟩ := OrbitCutoff.cutoff _ _ hn hf hf'
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end Six.OrbitOrder
