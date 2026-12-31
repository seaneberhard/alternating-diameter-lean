import Turn.Start

/-!
# A small orbit in the original automorphism group
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}
variable {B : Type*} [CommGroup B] {f : G →* MulAut B} {W T L : Subgroup B}
    {obs : Ω → Subgroup B}

def images (f : G →* MulAut B) (x : B) := Set.range fun g : G => f g x

theorem Small.witness [Finite G] [Finite B] (s : Small f n d) :
    ∃ x : B, x ≠ 1 ∧ Nat.card (images f x) ≤ d*n := by
  obtain ⟨H,W,cost,ne,low,inv⟩ := s
  have nv : ¬ W ≤ ⊥ := fun h => ne (eq_bot_iff.mpr h)
  obtain ⟨v,hv,non⟩ := Set.not_subset.mp (show ¬ (W:Set B) ⊆ ((⊥:Subgroup B):Set B) from nv)
  refine ⟨v,fun e => non (mem_bot.mpr e),?_⟩
  have reps (p : G ⧸ H) : ∃ g : G, (g : G ⧸ H) = p :=
    QuotientGroup.induction_on p fun g => ⟨g,rfl⟩
  choose u hu using reps
  have rep (w : images f v) : ∃ t : (G ⧸ H) × W, f (u t.1) t.2.val = w.val := by
    obtain ⟨w,⟨g,rfl⟩⟩ := w
    let p := (g : G ⧸ H)
    have r : (u p)⁻¹*g ∈ H := QuotientGroup.eq.mp (hu p)
    refine ⟨(p,⟨_,inv _ r _ hv⟩),?_⟩
    change f (u p) (f ((u p)⁻¹*g) v) = f g v
    rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel_left]
  choose code hcode using rep
  have inj : Function.Injective code := by
    intro a b e
    apply Subtype.ext
    rw [←hcode a,←hcode b,e]
  refine (Nat.card_le_card_of_injective code inj).trans ?_
  rw [Nat.card_prod,←index_eq_card]
  exact Nat.mul_le_mul cost low

variable {m : ℕ} {A : Fin n → Subgroup B}

theorem witness [Finite G] [Finite B] [Nontrivial B]
    (s : Profile f A m) (low : m < n) (hit : FaithfulOn f ⊤)
    (avoid : Avoid n k m) (hk : 0 < k) (small : Nat.card B ≤ 2^(n^2))
    (q23 : q = 2 ∨ q = 3) (cp : Nat.Coprime q (Nat.card B))
    (limit : n^(6*k+4) < 2^d) :
    ∃ x : B, x ≠ 1 ∧ Nat.card (images f x) ≤ n^(3*d+1) := by
  rw [pow_succ]
  exact (result s low hit avoid hk small q23 cp limit).witness

#print axioms Small.witness
#print axioms witness
end Turn
end
