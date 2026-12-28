import Six.RouteSetup
import Six.OrbitExpose

/-! Adaptive exposure of the signed walks of paper.tex, lines 1894–1906
and 2382–2391. At a step the colour selects a conjugating permutation.
One forward query locates the letter in the original cycles, and an
inverse query recovers the endpoint. The two-cycle test is already known
from the first reply. -/

noncomputable section
namespace Six.RouteQuery

open Babai.Alt OrbitExpose NestChain Equiv
open scoped Classical

variable {n : ℕ}

def first (w : A n) (g : Pair n) := g.1⁻¹ * w.val * g.1
def second (w : A n) (g : Pair n) := g.2⁻¹ * w.val * g.2

private def colour (c : Bool) (g : Pair n) := if c then g.2 else g.1

/-- Ask both permutations for the same entry, keeping the active reply. -/
private def ask {b : ℕ} (c rev : Bool) (x : Fin n)
    (next : Fin n → Decision n b b) : Decision n (b+1) (b+1) :=
  .first rev x fun u => .second rev x fun v => next (if c then v else u)

private theorem ask_accept {b : ℕ} (c rev : Bool) (x : Fin n)
    (next : Fin n → Decision n b b) (g : Pair n) :
    (ask c rev x next).accept g ↔ (next (read rev x (colour c g))).accept g := by
  cases c <;> rfl

private theorem action (w : A n) (a : Letter) (g : Pair n) (x : Fin n) :
    act (first w g) (second w g) a x =
      (colour a.1 g).symm (signed w.val a.2 (colour a.1 g x)) := by
  rcases a with ⟨c,s⟩
  cases c <;> cases s <;> simp [act, first, second, colour, signed, mul_assoc]

private theorem one (w : A n) (a : Letter) (x : Fin n) {b : ℕ}
    (next : Fin n → Bool → Decision n b b) :
    ∃ d : Decision n (b+2) (b+2), ∀ g,
      let f := act (first w g) (second w g) a
      d.accept g ↔ (next (f x) (decide (f (f x) ≠ x))).accept g := by
  let w' := signed w.val a.2
  refine ⟨ask a.1 false x fun y =>
    ask a.1 true (w' y) fun z => next z (decide (w' (w' y) ≠ y)), ?_⟩
  intro g
  rw [ask_accept, ask_accept]
  let p := colour a.1 g
  have he : act (first w g) (second w g) a (act (first w g) (second w g) a x) ≠ x ↔
      w' (w' (p x)) ≠ p x := by
    rw [action, action, Equiv.apply_symm_apply, ne_eq, Equiv.symm_apply_eq]
  dsimp only
  rw [action w a g x]
  change (next (p.symm (w' (p x))) (decide (w' (w' (p x)) ≠ p x))).accept g ↔ _
  have hb : decide (w' (w' (p x)) ≠ p x) =
      decide (act (first w g) (second w g) a (p.symm (w' (p x))) ≠ x) := by
    rw [← show act (first w g) (second w g) a x = p.symm (w' (p x)) from action w a g x]
    exact decide_eq_decide.mpr he.symm
  rw [hb]

private lemma flags (A B : Perm (Fin n)) (a : Letter) (l : List Letter) (x : Fin n) :
    (decide (act A B a (act A B a x) ≠ x) && decide (Retained A B l (act A B a x))) =
      decide (Retained A B (a :: l) x) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  rfl

/-- Continue at the reached letter even when the retained flag is false. -/
theorem query (w : A n) (l : List Letter) (x : Fin n) {b : ℕ}
    (next : Fin n → Bool → Decision n b b) :
    ∃ d : Decision n (2*l.length+b) (2*l.length+b), ∀ g,
      d.accept g ↔ (next (eval (first w g) (second w g) l x)
        (decide (Retained (first w g) (second w g) l x))).accept g := by
  induction l generalizing x next with
  | nil =>
    rw [List.length_nil, Nat.mul_zero, Nat.zero_add]
    refine ⟨next x true, fun g => ?_⟩
    rw [decide_eq_true (show Retained (first w g) (second w g) [] x from trivial)]
    rfl
  | cons a l ih =>
    choose d hd using (fun (y : Fin n) (ok : Bool) =>
      ih y (fun z clean => next z (ok && clean)))
    obtain ⟨q,hq⟩ := one w a x d
    rw [List.length_cons, show 2*(l.length+1)+b = 2*l.length+b+2 by omega]
    refine ⟨q, fun g => ?_⟩
    specialize hq g
    dsimp only at hq
    rw [hq, hd, eval, Perm.mul_apply, flags]

def dirty (w : A n) (l₁ l₂ l₃ : List Letter) (x : Fin n) (g : Pair n) : Prop :=
  let A := first w g
  let B := second w g
  let y := eval A B l₁ x
  let z := eval A B l₂ y
  RouteTriple.majority (decide (Retained A B l₁ x)) (decide (Retained A B l₂ y))
    (decide (Retained A B l₃ z)) = false

/-- Failure of at least two groups can be tested within the combined
budget, including the steps after an unsuccessful group. -/
theorem exposed3 (w : A n) (l₁ l₂ l₃ : List Letter) (x : Fin n) {T : ℕ}
    (ht : 2*(l₁.length+l₂.length+l₃.length) ≤ T) :
    Exposed T (dirty w l₁ l₂ l₃ x) := by
  choose d₃ hd₃ using (fun (a b : Bool) (z : Fin n) =>
    query w l₃ z (b := 0) (fun _ c => .leaf (RouteTriple.majority a b c = false)))
  choose d₂ hd₂ using (fun (a : Bool) (y : Fin n) =>
    query w l₂ y (fun z b => d₃ a b z))
  obtain ⟨d₁, hd₁⟩ := query w l₁ x (fun y a => d₂ a y)
  refine (d₁.exposed (T := T) (by omega) (by omega)).congr ?_
  intro g
  rw [hd₁, hd₂, hd₃]
  rfl

end Six.RouteQuery
