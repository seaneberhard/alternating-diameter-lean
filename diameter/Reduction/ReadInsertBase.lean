import Reduction.Prediction
import Reduction.ReadFibre
import Reduction.Lists

/-! The experiment in Section 9. An integer j in range (n^4) records shift j+1. -/
noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder
variable {n t : ℕ} {B : Finset (A n)} {F : Finset (Fin n)}

def candidates (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (T D : Block n (t+1))
    (i : Fin (t+1)) :=
  (listImages S r T F).filter fun z => ∀ j < i, z j = D j

def likely (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (W : ℝ) (T D : Block n (t+1))
    (i : Fin (t+1)) : Finset (Fin n) :=
  let C := candidates S r F T D i
  F.filter fun x => C.Nonempty ∧ (C.card:ℝ) ≤ W * ((C.filter fun z => z i = x).card:ℝ)

abbrev Rule (n t : ℕ) := Fin (t+1) → Look n t
def rule (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (W : ℝ) : Rule n t :=
  fun i D U y => likely S r F W (i.insertNth y U) (i.insertNth y D) i

abbrev Test (n t : ℕ) := (Fin (t+1) × Decoder.Sample n t) × ℕ
abbrev Tape (n t : ℕ) := Fin 3 → Test n t
abbrev tests (B : Finset (A n)) (F : Finset (Fin n)) (t : ℕ) :=
  ((univ : Finset (Fin (t+1))) ×ˢ (B ×ˢ pool F t)) ×ˢ range (n^4)
lemma ready (hb : B.Nonempty) (hf : F.Nonempty) (hn : 1 ≤ n) (t : ℕ) :
    (tests B F t).Nonempty :=
  (univ_nonempty.product (hb.product (pool_ready hf t))).product
    (nonempty_range_iff.mpr (by positivity))
abbrev one (hb : B.Nonempty) (hf : F.Nonempty) (hn : 1 ≤ n) (t : ℕ) :=
  Law.uniform (ready hb hf hn t)
abbrev three (hb : B.Nonempty) (hf : F.Nonempty) (hn : 1 ≤ n) (t : ℕ) :=
  Law.uniform (pool_ready (ready hb hf hn t) 3)
def pass (g : A n) (l : Rule n t) (a : Test n t) (x z : Fin n) :=
  allows g (l a.1.1) (a.1.2,a.2+1) x z
def allPass (g : A n) (l : Rule n t) (v : Tape n t) (x z : Fin n) := ∀ i, pass g l (v i) x z
def guesses (g : A n) (l : Rule n t) (v : Tape n t) (x : Fin n) :=
  univ.filter fun z => allPass g l v x z
def good (g : A n) (F : Finset (Fin n)) (l : Rule n t) (w : ℝ) (v : Tape n t) :=
  F.filter fun x => allPass g l v x x ∧ ((guesses g l v x).card:ℝ) ≤ w

abbrev Slip (n t : ℕ) := ((Fin (t+1) × Block n t) × ℕ) × A n × Block n t
abbrev Record (n t : ℕ) := Fin 3 → Slip n t
def slip (g V X : A n) (a : Test n t) : Slip n t :=
  (((a.1.1,a.1.2.2),a.2),a.1.2.1*g^(a.2+1)*V⁻¹*X,outcome a.1.2)
def code (g V : A n) (a : A n × Tape n t) : Record n t := fun i => slip g V a.1 (a.2 i)
def checks (g : A n) (l : Rule n t) (a : Slip n t) (x s : Fin n) :=
  (g^(a.1.2+1)).val x ∈ l a.1.1.1 a.1.1.2 a.2.2 (a.2.1.val s)
def rawList (g : A n) (l : Rule n t) (a : Record n t) (x : Fin n) :=
  univ.filter fun s => ∀ i, checks g l (a i) x s
def choices (g : A n) (l : Rule n t) (w : ℝ) (a : Record n t) (x : Fin n) :=
  if ((rawList g l a x).card:ℝ) ≤ w then rawList g l a x else ∅
end Babai.Alt.Reading.Insert
end
