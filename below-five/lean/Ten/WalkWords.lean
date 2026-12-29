import Ten.WalkSpread
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Prod

/-!
# A simultaneous walk as a finite family of short products

Products g are sampled so that the action x ↦ g x g⁻¹ has the transition
probabilities of the symmetric walk. No independence hypothesis on a marking
or on a given collection of permutations is involved.
-/
open Finset
open scoped Classical
noncomputable section
namespace Ten.Walk
variable {G : Type*} [Group G] {m K k : ℕ}

/-- The possible single steps lie in A or its inverse. -/
def Letter (A : Set G) (s : G) : Prop := s ∈ A ∨ s⁻¹ ∈ A

/-- Products of exactly k signed letters from A. -/
def Word (A : Set G) : ℕ → G → Prop
  | 0, g => g = 1
  | j+1, g => ∃ h u, Word A j h ∧ Letter A u ∧ h * u = g

def conj (A : Set G) (a : A) : Equiv.Perm G := (MulAut.conj (a.val)⁻¹).toEquiv

def edge (A : Set G) (b : ℕ → Fin K → A) (s : Fin m × Fin K × Bool) : G :=
  if s.2.2 then (b s.1 s.2.1).val⁻¹ else (b s.1 s.2.1).val

lemma edge_mem (A : Set G) (b : ℕ → Fin K → A) (s : Fin m × Fin K × Bool) :
    Letter A (edge A b s) := by
  unfold edge Letter
  split
  · right; rw [inv_inv]; exact (b _ _).property
  · left; exact (b _ _).property

lemma sum_step (A : Set G) (m : ℕ) (b : ℕ → Fin K → A) (p : G → ℝ) (x : G) :
    ∑ s : Fin m × Fin K × Bool, p (edge A b s * x * (edge A b s)⁻¹) =
    ∑ i ∈ range m, ∑ j : Fin K,
      (p (conj A (b i j) x) + p ((conj A (b i j)).symm x)) := by
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [edge, conj, MulAut.conj_apply]

theorem realize (A : Set G) (hm : 0 < m) (hK : 0 < K) (b : ℕ → Fin K → A) (k : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∃ f : Fin r → G, (∀ i, Word A k (f i)) ∧
      ∀ x y, ∑ i, (if f i * x * (f i)⁻¹ = y then (1:ℝ) else 0) =
        (r:ℝ) * atom (conj A) m b y k x := by
  induction k with
  | zero =>
    refine ⟨1,by decide,fun _ => 1,fun _ => rfl,?_⟩
    intro x y
    simp [atom]
  | succ j ih =>
    obtain ⟨r,hr,f,hf,hw⟩ := ih
    let I := Fin m × Fin K × Bool
    let g (p : I × Fin r) := f p.2 * edge A b p.1
    let e := (Fintype.equivFin (I × Fin r)).symm
    have hc : Fintype.card (I × Fin r) = m * (K * 2) * r := by simp [I]
    refine ⟨Fintype.card (I × Fin r),by rw [hc]; positivity,g ∘ e,?_,?_⟩
    · intro i
      exact ⟨_,_,hf (e i).2, edge_mem A b (e i).1, rfl⟩
    intro x y
    change ∑ i, (if g (e i) * x * (g (e i))⁻¹ = y then (1:ℝ) else 0) = _
    rw [Equiv.sum_comp e (fun a => if g a * x * (g a)⁻¹ = y then (1:ℝ) else 0)]
    have hg (p : I × Fin r) : g p * x * (g p)⁻¹ =
        f p.2 * (edge A b p.1 * x * (edge A b p.1)⁻¹) * (f p.2)⁻¹ := by
      unfold g
      group
    rw [Fintype.sum_prod_type]
    simp_rw [hg, hw]
    rw [← mul_sum, sum_step, atom, hc]
    unfold step
    push_cast
    field_simp

end Ten.Walk
#print axioms Ten.Walk.realize

