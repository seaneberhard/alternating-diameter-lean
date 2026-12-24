import Improved.Orthogonal

/-!
# Symmetry of the rows of harmonic projection

A row corresponding to x is invariant under every relabelling fixing
the prefix and x. In particular, at the other positions the entries of
a one-coordinate fibre are either zero or all equal.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Equiv

def point (x : Tuples n q) : Tuples n q → ℝ := fun y => if y=x then 1 else 0

lemma pairing_symm {X : Type} [Fintype X] (u v : X → ℝ) : pairing v u = pairing u v :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma Projects.pair (a : Projects P u w) (b : Valid P v) : pairing w v = pairing u v := by
  have z := a.rule _ b
  simp only [pairing,Pi.sub_apply,sub_mul,sum_sub_distrib] at z
  exact (sub_eq_zero.mp z).symm

lemma Projects.entry {x : Tuples n q} (a : Projects P (point x) w) (b : Valid P u) :
    pairing u w = u x := by
  rw [pairing_symm,a.pair b]
  simp [point,pairing]

lemma Projects.reproduce {x : Tuples n q} (a : Projects P (point x) v)
    (b : Projects P u w) : w x = pairing u v :=
  (a.entry b.sub).symm.trans (b.pair a.sub)

lemma Projects.unique (a : Projects P u v) (b : Projects P u w) : v = w := by
  funext x
  obtain ⟨_,h⟩ := projects P (point x)
  exact (h.reproduce a).trans (h.reproduce b).symm

def move (σ : Perm (Fin n)) (q : ℕ) : Equiv.Perm (Tuples n q) where
  toFun x := x.trans σ.toEmbedding
  invFun x := x.trans σ.symm.toEmbedding
  left_inv x := by apply Function.Embedding.ext;intro i;exact σ.symm_apply_apply _
  right_inv x := by apply Function.Embedding.ext;intro i;exact σ.apply_symm_apply _

@[simp] theorem move_apply (σ : Perm (Fin n)) (x : Tuples n q) (i : Fin q) :
    move σ q x i = σ (x i) := rfl

lemma Valid.move_back (a : Valid P w) {σ : Perm (Fin n)} (h : ∀ i, σ (P i)=P i) :
    Valid P (w ∘ move σ q) := by
  constructor
  · intro i hi e
    funext y
    have k := congrFun (a.1 i hi e) (move σ i y)
    rw [Babai.marginal,← Equiv.sum_comp (move σ q)] at k
    have eq (x : Tuples n q) : face e (move σ q x) = move σ i (face e x) := rfl
    simp only [Babai.marginal,Function.comp_apply,eq,Equiv.apply_eq_iff_eq] at k ⊢
    exact k
  intro x hx i j e
  apply a.2 _ hx i j
  rw [move_apply,←e,h]

lemma Projects.constant {x : Tuples n q} (a : Projects P (point x) w)
    {σ : Perm (Fin n)} (hp : ∀ i, σ (P i) = P i) (hx : ∀ i, σ (x i) = x i)
    (y : Tuples n q) : w (move σ q y) = w y := by
  suffices Projects P (point x) (w ∘ move σ q) from congrFun (this.unique a) y
  refine ⟨a.sub.move_back hp,?_⟩
  intro z hz
  have b := a.rule (z ∘ move σ.symm q)
    (hz.move_back fun i => σ.symm_apply_eq.mpr (hp i).symm)
  rw [pairing,← Equiv.sum_comp (move σ q)] at b
  refine Eq.trans (sum_congr rfl (fun u _ => ?_)) b
  have h : move σ q x = x := by apply Function.Embedding.ext;intro i;exact hx i
  have eh : move σ q u = x ↔ u = x := by
    exact (iff_of_eq (congrArg (fun v => move σ q u = v) h.symm)).trans
      (move σ q).injective.eq_iff
  have l : move σ.symm q (move σ q u) = u := (move σ q).symm_apply_apply _
  simp only [point,Pi.sub_apply,Function.comp_apply,l,eh]

end Diameter250.Split
