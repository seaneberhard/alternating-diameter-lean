import Ten.PathSets

/-!
# Cost of the intermediate set

Suppose it has s points outside the starting cube. The union has
2048+s = 2k points. Counting s points in the fan costs n^(0.493 s)
up to a constant, while a tiling by k pairs saves n^(0.507 k).
This leaves room for the two cubes, which cost at most n^24.
-/

open Real
open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

@[irreducible] def fanCost : ℝ := (2048:ℝ)^(2048:ℕ)
def longCost (C : ℝ) : ℝ := 1025*(fanCost*C)

theorem fanCostPos : 0 < fanCost := by unfold fanCost; positivity

theorem linePrice {n C : ℝ} (hn : 1 ≤ n) (c : 0 ≤ C)
    {k : ℕ} (hk : k ∈ Icc 1024 2048) :
    (2048*n^(0.493:ℝ))^(2*k-2048) *
      ((n*(n^(0.493:ℝ))^1)^k * (C*n^(-((2*k:ℕ):ℝ)))) ≤
    fanCost*C*n^(-28:ℝ) := by
  have np := zero_lt_one.trans_le hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  have room : 2048 ≤ 2*k := by omega
  have e : n*(n^(0.493:ℝ))^1 = n^(1.493:ℝ) := by
    rw [pow_one,show (1.493:ℝ) = 1+0.493 by norm_num,rpow_add np,rpow_one]
  have a : (2048:ℝ)^(2*k-2048) ≤ fanCost :=
    by unfold fanCost;exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [e,mul_pow,← rpow_mul_natCast np.le,← rpow_mul_natCast np.le]
  let u := (0.493:ℝ)*((2*k-2048:ℕ):ℝ)
  let v := (1.493:ℝ)*k
  let w := -((2*k:ℕ):ℝ)
  calc
    _ = ((2048:ℝ)^(2*k-2048)*C)*(n^u*n^v*n^w) := by unfold u v w;ring
    _ = ((2048:ℝ)^(2*k-2048)*C)*n^(u+v+w) := by rw [rpow_add np,rpow_add np]
    _ ≤ _ := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right a c) ?_ (by positivity)
        (mul_nonneg fanCostPos.le c)
      apply rpow_le_rpow_of_exponent_le hn
      unfold u v w
      rw [Nat.cast_sub room]
      push_cast
      have p : (k:ℝ) ≤ 2048 := by exact_mod_cast hi
      calc
        _ = (479/1000:ℝ)*k - (493/1000:ℝ)*2048 := by norm_num;ring
        _ ≤ (479/1000:ℝ)*2048 - (493/1000:ℝ)*2048 :=
          sub_le_sub (mul_le_mul_of_nonneg_left p (by norm_num)) le_rfl
        _ ≤ -28 := by norm_num

theorem payCubes {n C : ℝ} (hn : 1 ≤ n) :
    n^12*(n^12*(1025*(fanCost*C*n^(-28:ℝ)))) = longCost C*n^(-4:ℝ) := by
  have np := zero_lt_one.trans_le hn
  have e : n^12*n^12*n^(-28:ℝ) = n^(-4:ℝ) := by
    rw [← rpow_natCast,← rpow_add np,← rpow_add np]
    norm_num
  rw [← e]
  unfold longCost
  ring

variable {I G X : Type*} [Fintype I] [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {p : Law I} {θ : I → G} {C : ℝ} {P Q R : Subgroup G}

theorem Spread.oneLine (h : Spread p θ X C) (c : 0 ≤ C) (hn : 1 ≤ (Fintype.card X:ℝ))
    (Q : Subgroup G) (r : Ab2 R) (S T : Finset X) (sz : T.card = 2048)
    {k : ℕ} (hk : k ∈ Icc 1024 2048) :
    prob p (fun i => ∃ U ∈ candidates Q (orbitLimit X) S T k,
      U ∈ covers (colour R (θ i)) X (orbitLimit X) 1 k ∧ U.card = 2*k) ≤
      fanCost*C*(Fintype.card X:ℝ)^(-28:ℝ) := by
  have pos : 0 ≤ orbitLimit X := by unfold orbitLimit; positivity
  let A := covers R X (orbitLimit X) 1 k
  let B := candidates Q (orbitLimit X) S T k
  refine le_trans ?_ (linePrice hn c hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (candidatesCard Q S k pos sz) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (coversCard (X:=X) r _ 1 k pos) (by positivity))
    (Nat.cast_nonneg _))
  have hi := (mem_Icc.mp hk).2
  refine le_trans ?_ (h.common c A B (v:=2*k) (by omega))
  apply probMono
  rintro i ⟨U,u,m,sz'⟩
  exact ⟨U,u,undoCover m,sz'⟩

end Ten.Three
end

/-!
## The probability of a long-line witness

Only the last group in the path is random. The other two groups
may be any two fixed groups satisfying the hypotheses.
-/

open Real
open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {I G X : Type*} [Fintype I] [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {p : Law I} {θ : I → G} {C : ℝ} {P Q R : Subgroup G} {D : G → Prop}

def joins (Q R : Subgroup G) (S T : Finset X) :=
  T.card = 2048 ∧ ∃ k ∈ Icc 1024 2048, ∃ U ∈ candidates Q (orbitLimit X) S T k,
    U ∈ covers R X (orbitLimit X) 1 k ∧ U.card = 2*k

theorem Spread.joinsBound (h : Spread p θ X C) (c : 0 ≤ C)
    (hn : 1 ≤ (Fintype.card X:ℝ)) (Q : Subgroup G) (r : Ab2 R) (S T : Finset X) :
    prob p (fun i => joins Q (colour R (θ i)) S T) ≤
      1025*(fanCost*C*(Fintype.card X:ℝ)^(-28:ℝ)) := by
  have pos : 0 < fanCost := fanCostPos
  by_cases e : T.card = 2048
  · have b := probCount p (A:=fun i => joins Q (colour R (θ i)) S T)
      (B:=fun k i => ∃ U ∈ candidates Q (orbitLimit X) S T k,
        U ∈ covers (colour R (θ i)) X (orbitLimit X) 1 k ∧ U.card = 2*k)
      (Icc 1024 2048) (fun _ t => t.2) (fun _ hk => h.oneLine c hn Q r S T e hk)
    rw [show (Icc 1024 2048 : Finset ℕ).card = 1025 by rw [Nat.card_Icc],
      Nat.cast_ofNat] at b
    exact b
  apply meanUpper
  intro i
  have off : ¬joins Q (colour R (θ i)) S T := fun t => e t.1
  rw [chance,ite_eq_right off]
  positivity

theorem Spread.paths (h : Spread p θ X C) (c : 0 ≤ C)
    (hn : 1 ≤ (Fintype.card X:ℝ)) (a : Ab2 P) (Q : Subgroup G) (r : Ab2 R) :
    prob p (fun i => PathEvent P Q (colour R (θ i)) X (orbitLimit X)) ≤
      longCost C*(Fintype.card X:ℝ)^(-4:ℝ) := by
  have pos : 0 < fanCost := fanCostPos
  let A := allCubes P X
  let F (S : Finset X) (i : I) := ∃ T ∈ A, joins Q (colour R (θ i)) S T
  have b (S : Finset X) (_ : S ∈ A) := probCount p (A:=F S)
    (B:=fun T i => joins Q (colour R (θ i)) S T)
    A (fun _ t => t) (fun T _ => h.joinsBound c hn Q r S T)
  have t := probCount p (A:=fun i => PathEvent P Q (colour R (θ i)) X (orbitLimit X))
    (B:=F) A (fun _ z => z) b
  rw [← payCubes hn]
  refine t.trans ?_
  have u := allCubesCard (X:=X) a
  exact mul_le_mul u (mul_le_mul_of_nonneg_right u (by positivity)) (by positivity)
    (by positivity)

theorem Spread.lines (h : Spread p θ X C) (c : 0 ≤ C)
    (hn : 1 ≤ (Fintype.card X:ℝ)) (low : Low D X)
    (a : Ab2 P) (r : Ab2 R) (cq : Cut Q X (orbitLimit X)) (cr : Cut R X (orbitLimit X)) :
    prob p (fun i => Active D P Q (colour R (θ i))) ≤
      longCost C*(Fintype.card X:ℝ)^(-4:ℝ) := by
  refine le_trans ?_ (h.paths c hn a Q r)
  apply probMono
  intro i t
  exact t.witness (Nat.cast_pos.mp (zero_lt_one.trans_le hn)) low a (r.turn _) cq (cr.turn _)

end Ten.Three
end

#print axioms Ten.Three.linePrice
#print axioms Ten.Three.Spread.oneLine
#print axioms Ten.Three.Spread.joinsBound
#print axioms Ten.Three.Spread.paths
#print axioms Ten.Three.Spread.lines
