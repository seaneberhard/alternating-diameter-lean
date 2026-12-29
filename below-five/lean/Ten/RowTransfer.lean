import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Squared row errors with prescribed common labels

The signed law is an arbitrary finite sum of weighted permutations.  Repeated
letters in the output list cost nothing.  The tensor input can be any unit
vector on all tuples, including one extended by zero from injective tuples. -/
open Finset
namespace Ten.RowTransfer
noncomputable section

variable {G α I J S : Type*}

def hist [Fintype G] [DecidableEq S] (w : G → ℝ) (p : G → S) (z : S) : ℝ :=
  ∑ g, if p g = z then w g else 0

theorem squares [Fintype G] [Fintype S] [DecidableEq S] (w : G → ℝ) (p : G → S) :
    ∑ z, hist w p z ^ 2 =
      ∑ g, ∑ h, if p g = p h then w g * w h else 0 := by
  unfold hist
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [sum_eq_single (p g)]
  · by_cases e : p g = p h
    · simp [e, mul_comm]
    · simp [e, Ne.symm e]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem same [Fintype G] [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    (w : G → ℝ) (p : G → S) (p' : G → J)
    (he : ∀ g h, p g = p h ↔ p' g = p' h) :
    ∑ z, hist w p z ^ 2 = ∑ z, hist w p' z ^ 2 := by
  rw [squares, squares]
  simp only [he]

section Distinct
variable [Fintype G] [Fintype α] [DecidableEq α]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A row on a set of distinct output labels.  The inverse action is indexed
by the labels themselves. Noninjective inputs automatically have mass zero. -/
def rows (w : G → ℝ) (a : G → Equiv.Perm α) (K : ℕ) (D : ℝ) : Prop :=
  ∀ t : Finset α, t.card ≤ K →
    ∑ z, hist w (fun g (x : t) => (a g).symm x.val) z ^ 2 ≤ D

def pre (a : G → Equiv.Perm α) (W : I → α) (Y : J → α) (g : G) :
    (I → α) × (J → α) := ((a g).symm ∘ W, (a g).symm ∘ Y)

theorem repeated {w : G → ℝ} {a : G → Equiv.Perm α} {K : ℕ} {D : ℝ}
    (h : rows w a K D) (W : I → α) (Y : J → α)
    (hK : Fintype.card I + Fintype.card J ≤ K) :
    ∑ z, hist w (pre a W Y) z ^ 2 ≤ D := by
  let t := (univ.image W) ∪ (univ.image Y)
  have ht : t.card ≤ K :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by simpa only [card_univ] using hK))
  refine le_trans (same w (pre a W Y) (fun g (x : t) => (a g).symm x.val) ?_).le (h t ht)
  intro g b
  constructor
  · intro he
    funext x
    have hx := x.property
    simp only [t, mem_union, mem_image, mem_univ, true_and] at hx
    change (a g).symm x.val = (a b).symm x.val
    rcases hx with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← hi]
      exact congrFun (congrArg Prod.fst he) i
    · rw [← hj]
      exact congrFun (congrArg Prod.snd he) j
  · intro he
    apply Prod.ext
    · funext i
      exact congrFun he ⟨W i, mem_union_left _ (mem_image_of_mem W (mem_univ i))⟩
    · funext j
      exact congrFun he ⟨Y j, mem_union_right _ (mem_image_of_mem Y (mem_univ j))⟩

def weighted (w : G → ℝ) (a : G → Equiv.Perm α) (W : I → α)
    (f : (J → α) → ℝ) (z : (I → α) × (J → α)) : ℝ :=
  ∑ g, if (a g).symm ∘ W = z.1 then w g * f (a g ∘ z.2) else 0

omit [DecidableEq I] in
theorem expand (w : G → ℝ) (a : G → Equiv.Perm α) (W : I → α)
    (f : (J → α) → ℝ) (z : (I → α) × (J → α)) :
    weighted w a W f z = ∑ Y, f Y * hist w (pre a W Y) z := by
  unfold weighted hist
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  have hs (Y : J → α) :
      pre a W Y g = z ↔ (a g).symm ∘ W = z.1 ∧ Y = a g ∘ z.2 := by
    rw [Prod.ext_iff]
    change _ ∧ (a g).symm ∘ Y = z.2 ↔ _
    refine and_congr_right fun _ => ?_
    constructor
    · intro he
      funext j
      exact ((a g).symm_apply_eq).mp (congrFun he j)
    · intro he
      rw [he]
      funext j
      exact (a g).symm_apply_apply _
  rw [sum_eq_single (a g ∘ z.2)]
  · simp [hs, mul_comm]
  · intro y _ hy
    simp [hs, hy]
  · simp

/-- Signed row bound, with W the common output labels and J indexing all
the coordinates of the tensor. Its strength is independent of |I|. -/
theorem tensor {w : G → ℝ} {a : G → Equiv.Perm α} {K : ℕ} {D : ℝ}
    (h : rows w a K D) (W : I → α) (f : (J → α) → ℝ)
    (hf : ∑ Y, f Y ^ 2 = 1) (hK : Fintype.card I + Fintype.card J ≤ K) :
    ∑ z, weighted w a W f z ^ 2 ≤ (Fintype.card α : ℝ) ^ Fintype.card J * D := by
  calc
    _ ≤ ∑ z, ∑ Y, hist w (pre a W Y) z ^ 2 := by
      apply sum_le_sum
      intro z _
      rw [expand]
      simpa only [hf, one_mul] using
        sum_mul_sq_le_sq_mul_sq univ f (fun Y => hist w (pre a W Y) z)
    _ = ∑ Y, ∑ z, hist w (pre a W Y) z ^ 2 := sum_comm
    _ ≤ ∑ _Y : J → α, D := sum_le_sum (fun Y _ => repeated h W Y hK)
    _ = _ := by simp

end Distinct
end
end Ten.RowTransfer

