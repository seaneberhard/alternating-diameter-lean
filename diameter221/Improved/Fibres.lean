import Improved.Slow

/-!
# All one-coordinate fibres have a common upper bound

Transport on the retained coordinates embeds any fibre into each of
the fibres of the larger ball. Every coordinate projection is allowed.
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

def degree (Z : Finset (Tuples n (k+2))) := Z.card / Fintype.card (Tuples n (k+1))

lemma fibre_le (room : k+1+2 ≤ n) (reach : Reaches (ball S r) (Tuples n (k+1)))
    (push : Push S r Y Z) (e : Fin (k+1) ↪ Fin (k+2)) (p : Tuples n (k+1)) :
    #(Y.filter (fun x => e.trans x = p)) ≤ degree Z := by
  let _ := Babai.Alt.transitive room
  have positive : 0 < Fintype.card (Tuples n (k+1)) := Fintype.card_pos_iff.mpr ⟨p⟩
  have lower (q : Tuples n (k+1)) : #(Y.filter (fun x => e.trans x = p)) ≤
      #(Z.filter (fun x => e.trans x = q)) := by
    obtain ⟨a,ha⟩ := MulAction.exists_smul_eq (A n) p q
    obtain ⟨g,hg,ge⟩ := reach p a
    refine card_le_card_of_injOn (fun x => g • x) ?_ (MulAction.injective g).injOn
    intro x hx
    obtain ⟨hy,hx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨push g hg x hy,?_⟩
    change g • e.trans x = q
    rw [hx]
    exact ge.trans ha
  apply (Nat.le_div_iff_mul_le positive).mpr
  have sum := sum_le_sum (s:=univ) (fun q _ => lower q)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at sum
  exact sum.trans_eq (card_eq_sum_card_fiberwise
    (f:=fun x => e.trans x) (t:=univ) (s:=Z) (fun _ _ => mem_univ _)).symm

lemma degree_pos (room : k+1+2 ≤ n) (reach : Reaches (ball S r) (Tuples n (k+1)))
    (h : Shell S r X Y Z) : 0 < degree Z := by
  obtain ⟨x,hx⟩ := card_pos.mp h.pos
  let e := Fin.succEmb (k+1)
  apply lt_of_lt_of_le _ (fibre_le room reach h.last e (e.trans x))
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨h.inc hx,rfl⟩⟩

lemma degree_top (room : k+1+2 ≤ n) (h : Shell S r X Y Z) : 2*degree Z ≤ n-(k+1) := by
  have p : 0 < Fintype.card (Tuples n (k+1)) :=
    Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb (by omega)⟩
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  apply h.small.trans
  rw [tuple_card,tuple_card,Nat.descFactorial_succ]

end Diameter250.Initial
