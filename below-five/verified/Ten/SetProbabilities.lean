import Ten.EventCosts
import Ten.TileCovers

/-!
# From tuple prescriptions to the images of finite sets

We use the same constant at every size up to 4096. This also gives
the estimate for left and right translates and for inverses without
a symmetry hypothesis on the probability law.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {I G X : Type*} [Fintype I] [Group G] [Fintype X] [MulAction G X]
    {p : Law I} {θ : I → G} {C : ℝ}

def Prescribes (p : Law I) (θ : I → G) (X : Type*) [Fintype X] [MulAction G X] :=
  ∀ S : Finset X, S.card ≤ 4096 → ∀ f : X → X,
    prob p (fun i => ∀ x ∈ S, θ i • x = f x) ≤
      2*(Fintype.card X:ℝ)^(-(S.card:ℝ))

def Spread (p : Law I) (θ : I → G) (X : Type*) [Fintype X] [MulAction G X] (C : ℝ) :=
  ∀ S T : Finset X, S.card ≤ 4096 → T.card = S.card →
    prob p (fun i => move (θ i) S = T) ≤ C*(Fintype.card X:ℝ)^(-(S.card:ℝ))

theorem Spread.back (h : Spread p θ X C) :
    Spread p (fun i => (θ i)⁻¹) X C := by
  intro S T size eq
  have t := h T S (eq.trans_le size) eq.symm
  rw [eq] at t
  refine (probMono p ?_).trans t
  intro i e
  rw [← e,← moveMul,mul_inv_cancel]
  simp [move]

theorem Spread.shift (h : Spread p θ X C) (a b : G) :
    Spread p (fun i => a*(θ i*b)) X C := by
  intro S T size eq
  have t := h (move b S) (move a⁻¹ T) (by rwa [moveCard]) (by rwa [moveCard,moveCard])
  rw [moveCard] at t
  refine (probMono p ?_).trans t
  intro i e
  rw [← e,moveMul,moveMul,moveBack]

theorem Spread.left (h : Spread p θ X C) (a : G) :
    Spread p (fun i => a*θ i) X C := by simpa only [mul_one] using h.shift a 1

theorem Spread.right (h : Spread p θ X C) (b : G) :
    Spread p (fun i => θ i*b) X C := by simpa only [one_mul] using h.shift 1 b

def mapCost : ℝ := (4096:ℝ)^(4096:ℕ)*2

omit [Fintype X] in
theorem mapsCost (S T : Finset X) (size : S.card ≤ 4096) (eq : T.card = S.card) :
    (Fintype.card (S → T):ℝ)*2 ≤ mapCost := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,eq,Nat.cast_pow]
  unfold mapCost
  have q : (S.card:ℝ) ≤ 4096 := by exact_mod_cast size
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) q S.card).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4096) size)) (by norm_num)

theorem Prescribes.spread (h : Prescribes p θ X) : Spread p θ X mapCost := by
  intro S T size eq
  let lift (f : S → T) (x : X) := if hx : x ∈ S then (f ⟨x,hx⟩).val else x
  have cover (i : I) (hi : move (θ i) S = T) :
      ∃ f ∈ (univ : Finset (S → T)), ∀ x ∈ S, θ i • x = lift f x := by
    have mem (x : S) : θ i • x.val ∈ T := by
      rw [← hi]
      exact mem_image_of_mem _ x.prop
    refine ⟨fun x => ⟨_,mem x⟩,mem_univ _,?_⟩
    intro x hx
    simp only [lift,dite_eq_left hx]
  refine (probCount p (B:=fun f i => ∀ x ∈ S, θ i • x = lift f x)
    univ cover (fun f _ => h S size (lift f))).trans ?_
  rw [card_univ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mapsCost S T size eq) (by positivity)

end Ten.Three
end

#print axioms Ten.Three.Spread.shift
#print axioms Ten.Three.Prescribes.spread
