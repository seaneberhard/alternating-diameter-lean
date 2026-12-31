import Ten.SetProbabilities
import Ten.SmallSquare

/-!
# Counting witnesses for two relabelled groups

A common set determines a witness in each of two families.
One family is fixed and the other one moves by a single permutation.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {I G X : Type*} [Fintype I] [Group G] [Fintype X] [MulAction G X]
    {p : Law I} {θ : I → G} {C : ℝ} {S : Finset X} {v : ℕ}

theorem Spread.hits (h : Spread p θ X C) (c : 0 ≤ C)
    (A : Finset (Finset X)) (small : v ≤ 4096) (size : S.card = v) :
    prob p (fun i => move (θ i)⁻¹ S ∈ A) ≤ A.card*(C*(Fintype.card X:ℝ)^(-(v:ℝ))) := by
  let B (T : Finset X) (i : I) := move (θ i)⁻¹ S = T
  apply probCount p (B:=B) A (fun i hi => ⟨_,hi,rfl⟩)
  intro T _
  by_cases e : T.card = S.card
  · have t := h.back S T (size.trans_le small) e
    rw [size] at t
    exact t
  apply meanUpper
  intro i
  have n : ¬B T i := fun eq => e (by rw [← eq,moveCard])
  rw [chance,ite_eq_right n]
  positivity

theorem Spread.common (h : Spread p θ X C) (c : 0 ≤ C)
    (A B : Finset (Finset X)) (small : v ≤ 4096) :
    prob p (fun i => ∃ S ∈ B, move (θ i)⁻¹ S ∈ A ∧ S.card = v) ≤
      B.card*(A.card*(C*(Fintype.card X:ℝ)^(-(v:ℝ)))) := by
  let F (S : Finset X) (i : I) := move (θ i)⁻¹ S ∈ A ∧ S.card = v
  apply probCount p (B:=F) B (fun _ hi => hi)
  intro S _
  by_cases e : S.card = v
  · exact (probMono p fun _ ht => ht.1).trans (h.hits c A small e)
  apply meanUpper
  intro i
  rw [chance,ite_eq_right (show ¬F S i from fun ht => e ht.2)]
  positivity

open Real

def orbitLimit (X : Type*) [Fintype X] := (Fintype.card X:ℝ)^(0.493:ℝ)

theorem squarePrice {n C : ℝ} (hn : 1 ≤ n) (c : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k) :
    (n*(n^(0.493:ℝ))^2)^k * ((n*(n^(0.493:ℝ))^2)^k * (C*n^(-((4*k:ℕ):ℝ)))) ≤
    C*n^(-0.028:ℝ) := by
  have np := zero_lt_one.trans_le hn
  have e : n*(n^(0.493:ℝ))^2 = n^(1.986:ℝ) := by
    rw [show (1.986:ℝ) = 1 + 0.493*((2:ℕ):ℝ) by norm_num,
      rpow_add np,rpow_one,rpow_mul_natCast np.le]
  rw [e,← rpow_mul_natCast np.le]
  let u := (1.986:ℝ)*k
  let v := -((4*k:ℕ):ℝ)
  calc
    _ = C*(n^u*n^u*n^v) := by unfold u v; ring
    _ = C*n^(u+u+v) := by rw [rpow_add np,rpow_add np]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ c
      apply rpow_le_rpow_of_exponent_le hn
      unfold u v
      push_cast
      linarith only [(by exact_mod_cast hk : (1:ℝ) ≤ k)]

variable [Fintype G] {P R : Subgroup G}

theorem Spread.singleSquare (h : Spread p θ X C) (c : 0 ≤ C)
    (hn : 1 ≤ (Fintype.card X:ℝ)) (hp : Ab2 P) (hr : Ab2 R)
    {k : ℕ} (hk : k ∈ Icc 1 8) :
    prob p (fun i => ∃ S ∈ covers P X (orbitLimit X) 2 k,
      S ∈ covers (colour R (θ i)) X (orbitLimit X) 2 k ∧ S.card = 4*k) ≤
      C*(Fintype.card X:ℝ)^(-0.028:ℝ) := by
  obtain ⟨lk,uk⟩ := mem_Icc.mp hk
  have pos : 0 ≤ orbitLimit X := by unfold orbitLimit;positivity
  let A := covers R X (orbitLimit X) 2 k
  let B := covers P X (orbitLimit X) 2 k
  refine le_trans ?_ (squarePrice hn c lk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (coversCard (X:=X) hp _ 2 k pos) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (coversCard (X:=X) hr _ 2 k pos) (by positivity))
    (Nat.cast_nonneg _))
  refine le_trans ?_ (h.common c A B (v:=4*k) (by omega))
  apply probMono
  rintro i ⟨S,b,s,z⟩
  exact ⟨S,b,undoCover s,z⟩

theorem Spread.squares (h : Spread p θ X C) (c : 0 ≤ C)
    (hn : 1 ≤ (Fintype.card X:ℝ)) (hp : Ab2 P) (hr : Ab2 R) :
    prob p (fun i => SameSquares P (colour R (θ i)) X (orbitLimit X)) ≤
      8*(C*(Fintype.card X:ℝ)^(-0.028:ℝ)) := by
  have s := probCount p (A:=fun i => SameSquares P (colour R (θ i)) X (orbitLimit X))
    (B:=fun k i => ∃ S ∈ covers P X (orbitLimit X) 2 k,
      S ∈ covers (colour R (θ i)) X (orbitLimit X) 2 k ∧ S.card = 4*k)
    (Icc 1 8) (fun _ a => a) (fun _ hk => h.singleSquare c hn hp hr hk)
  rw [show (Icc 1 8 : Finset ℕ).card = 8 by decide,Nat.cast_ofNat] at s
  exact s

end Ten.Three
end

#print axioms Ten.Three.Spread.common
#print axioms Ten.Three.Spread.squares
