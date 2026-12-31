import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reading an ordered product by the action on successive sets of letters
-/
noncomputable section
open Finset
namespace Ten.Markers
variable {G X : Type*} [Group G] [MulAction G X]
/-- The images of an indexed set of letters. -/
def read (Z : Finset X) (g : G) : (↥Z → X) := fun x => g • x.val

/-- A filtration containing all products of at most the specified number of factors.
The unit only needs to be available at level zero. -/
structure Filtration (G : Type*) [Group G] where
  ball : ℕ → Set G
  start : (1 : G) ∈ ball 0
  step : ∀ n {g h : G}, g ∈ ball 1 → h ∈ ball n → g*h ∈ ball (n+1)

open scoped Classical in
/-- A choice at row i can be read on Z i because all rows to its right
fix Z i pointwise. The ordering set need not be an interval. -/
theorem read_product (R : Filtration G) (I : Finset ℕ)
    (Z : ℕ → Finset X) (A : ℕ → Finset G) (k : ℕ)
    (hs : ∀ i ∈ I, ∀ g ∈ A i, g ∈ R.ball 1)
    (hf : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ g ∈ A j, ∀ x ∈ Z i, g • x = x)
    (hc : ∀ i ∈ I, k ≤ ((A i).image (read (Z i))).card) :
    ∃ P : Finset G, k^I.card ≤ P.card ∧ ∀ g ∈ P, g ∈ R.ball I.card := by
  classical
  suffices ∃ P : Finset G, k^I.card ≤ P.card ∧ ∀ g ∈ P, g ∈ R.ball I.card ∧
      ∀ x : X, (∀ i ∈ I, ∀ a ∈ A i, a • x = x) → g • x = x by
    obtain ⟨P,h,hP⟩ := this
    exact ⟨P,h,fun g hg => (hP g hg).1⟩
  induction I using Finset.induction_on_min with
  | empty =>
    refine ⟨{1},by simp,?_⟩
    intro g hg
    rw [mem_singleton.mp hg,card_empty]
    exact ⟨R.start,fun x _ => one_smul G x⟩
  | insert i S hlt ih =>
    have hi : i ∈ insert i S := mem_insert_self _ _
    have sub : S ⊆ insert i S := subset_insert _ _
    have ni : i ∉ S := fun h => (lt_irrefl i) (hlt i h)
    obtain ⟨P,hP,h⟩ := ih (fun j hj => hs j (sub hj))
      (fun u hu v hv => hf u (sub hu) v (sub hv)) (fun j hj => hc j (sub hj))
    let T := (A i).image (read (Z i))
    have pick : ∀ y : ↥T, ∃ g ∈ A i, read (Z i) g = y.val :=
      fun y => mem_image.mp y.property
    choose a ha he using pick
    let C := (univ : Finset (↥T)) ×ˢ P
    let φ : (↥T × G) → G := fun p => a p.1 * p.2
    have eval : ∀ z ∈ C, read (Z i) (φ z) = z.1.val := by
      intro z hz
      rw [← he z.1]
      funext x
      change (a z.1 * z.2) • x.val = a z.1 • x.val
      rw [mul_smul, (h _ (mem_product.mp hz).2).2 x.val
        (fun j hj g hg => hf i hi j (sub hj) (hlt j hj) g hg _ x.property)]
    have inj : Set.InjOn φ (↑C) := by
      rintro ⟨x,u⟩ hx ⟨y,v⟩ hy eq
      have hxy : x = y := Subtype.ext ((eval _ hx).symm.trans
        ((congrArg (read (Z i)) eq).trans (eval _ hy)))
      subst y
      have huv : u = v := mul_left_cancel (show a x * u = a x * v from eq)
      rw [huv]
    refine ⟨C.image φ,?_,?_⟩
    · rw [card_image_of_injOn inj, card_insert_of_notMem ni, pow_succ']
      dsimp only [C]
      rw [card_product,card_univ,Fintype.card_coe]
      exact Nat.mul_le_mul (hc i hi) hP
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      have hz' := h _ (mem_product.mp hz).2
      rw [card_insert_of_notMem ni]
      refine ⟨R.step _ (hs i hi _ (ha _)) hz'.1,?_⟩
      intro x hx
      change (a z.1 * z.2) • x = x
      rw [mul_smul, hz'.2 _ (fun j hj => hx j (sub hj)),hx i hi _ (ha _)]

end Ten.Markers
