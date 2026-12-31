import Improved.Slow

/-!
# Coordinate projections that retain one of two distinguished entries
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {X Y Z : Finset (Tuples n (k+2))}

def dropTwo (u : Tuples n (k+2)) : Tuples n k :=
  ((Fin.succEmb k).trans (Fin.succEmb (k+1))).trans u

def pick (i : Fin (k+2)) (lo : i.val < 2) : Fin (k+1) ↪ Fin (k+2) where
  toFun := Fin.cons i (fun j : Fin k => j.succ.succ)
  inj' := by
    intro x y e
    cases x using Fin.cases <;> cases y using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ] at e
    · rfl
    · have a := congrArg Fin.val e
      simp only [Fin.val_succ] at a
      omega
    · have a := congrArg Fin.val e
      simp only [Fin.val_succ] at a
      omega
    · exact congrArg Fin.succ (Fin.succ_injective _ (Fin.succ_injective _ e))

lemma same_pick {u v : Tuples n (k+2)} (i : Fin (k+2)) (lo : i.val < 2)
    (e : u i = v i) (a : dropTwo u = dropTwo v) :
    (pick i lo).trans u = (pick i lo).trans v := by
  apply Function.Embedding.ext
  intro x
  cases x using Fin.cases with
  | zero => exact e
  | succ j =>
    exact DFunLike.congr_fun a j

end Diameter250.Initial
