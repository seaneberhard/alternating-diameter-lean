import Coordinates

/-!
For the fixed-degree induction, dropping the output gives the entire input.
Dropping an input replaces it with the output, so the face is constant on
every input line after extending by zero off the injective tuples. Thus
the face marginal bound after clipping controls both kinds of tensor line.
The equivariance identity also lets us apply the lower-degree gap on faces.
-/

noncomputable section
open Babai.Alt Equiv
namespace Diameter250.Faster.Independent.TensorFaces
open Core Coord

variable {n p : ℕ}

theorem flat_injective : Function.Injective (flat (n := n) (p := p)) := by
  intro t u h
  apply SplitEigen.coords_injective
  have hlast := congrArg Prod.snd h
  refine Prod.ext ?_ hlast
  apply Function.Embedding.ext
  intro j
  exact congrFun (congrArg Prod.fst h) j

theorem flat_smul (g : A n) (t : Tuples n (p+1)) :
    flat (g • t) = (move g (flat t).1, g.val (flat t).2) := rfl

theorem face_smul (c : Option (Fin p)) (g : A n) (t : Tuples n (p+1)) :
    face c (g • t) = g • face c t := by
  cases c <;> rfl

theorem face_none_eq {t u : Tuples n (p+1)}
    (h : (flat t).1 = (flat u).1) : face none t = face none u := by
  apply Function.Embedding.ext
  intro j
  exact congrFun h j

theorem face_some_apply (t : Tuples n (p+1)) (c j : Fin p) :
    face (some c) t j = Function.update (flat t).1 c (flat t).2 j := by
  change t (Equiv.swap (Fin.castAdd 1 c) (Fin.natAdd p (0 : Fin 1)) (Fin.castAdd 1 j)) = _
  by_cases hj : j = c
  · subst j
    rw [Equiv.swap_apply_left, Function.update_self]
    rfl
  · have hjc : Fin.castAdd 1 j ≠ Fin.castAdd 1 c :=
      (Fin.castAddEmb 1).injective.ne hj
    have hjp : Fin.castAdd 1 j ≠ Fin.natAdd p (0 : Fin 1) := by
      intro h
      have eq := congrArg Fin.val h
      change j.val = p + 0 at eq
      exact j.isLt.ne (eq.trans (Nat.add_zero _))
    rw [Equiv.swap_apply_of_ne_of_ne hjc hjp, Function.update_of_ne hj]
    rfl

theorem face_some_eq {t u : Tuples n (p+1)}
    {z : Input (Fin p) n} {c : Fin p} {a b i : Fin n}
    (ht : flat t = (Function.update z c a, i))
    (hu : flat u = (Function.update z c b, i)) :
    face (some c) t = face (some c) u := by
  apply Function.Embedding.ext
  intro j
  simp only [face_some_apply, ht, hu, Function.update_idem]


end Diameter250.Faster.Independent.TensorFaces
end
