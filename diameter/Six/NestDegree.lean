import Six.NestCycles
import Six.NestBranchBase

/-!
# Signs on a degree-two component

Paper.tex lines 922–933. For a component of degree two both ends are forced.
On a retained unit jump the two possible neighbours are distinct, so the
forced coincidences also determine the signs.
-/

noncomputable section
namespace Six.NestDegree
open Six.NestPattern Six.NestBranch Equiv Finset

variable {q r : ℕ} [NeZero q] {s : Script q} {P : Pattern r q}

private lemma sign {X : Type*} (g : Perm X) (x : X) {d e : ℤ}
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) (keep : g (g x) ≠ x)
    (eq : (g ^ d) x = (g ^ e) x) : d = e := by
  have ne : g x ≠ g⁻¹ x := by
    intro h
    apply keep
    rw [h]
    exact g.apply_symm_apply _
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> simp_all

theorem of_valid {X : Type*} {A B : Perm X} {w : Pos r q → X}
    (hw : ∀ x y, P.r x y ↔ w x = w y)
    (start : Function.Injective (fun a => w (a,0)))
    (walk : ∀ a, Follows A B s (fun i => w (a,i)))
    {L : Finset (Bool × Pos r q)} (V : Valid s 0 P L) : Cycle s P := by
  have empty : L = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using V.size))
  have act (a : Fin r) (i : Fin q) :
      ((if s.colour i then B else A)^s.jump i) (w (a,i)) = w (a,i+1) := (walk a i).1
  have forced (a b : Fin r) (i j : Fin q) (c : s.colour i = s.colour j) :
      (P.r (a,i) (b,j) → P.r (a,i+1) (b,j+1)) ∧
      (P.r (a,i) (b,j+1) → P.r (a,i+1) (b,j)) := by
    have f := V.forced (a,i+1) (b,j+1) (by simpa [colour,prev] using c) (by simp [empty])
    simpa only [prev,add_sub_cancel_right,label_eq] using f
  refine ⟨fun a b h => start ((hw _ _).mp h),
    fun a i h => (walk a i).2.1 ((hw _ _).mp h), ?_, ?_⟩
  · intro a b i j h c
    have ht := (forced a b i j c).1 h
    refine ⟨ht, ?_⟩
    intro hi hj
    apply sign (if s.colour i then B else A) (w (a,i)) hi hj ((walk a i).2.2 hi)
    rw [act a i, (hw _ _).mp ht, (hw _ _).mp h, c, act b j]
  · intro a b i j h c
    have ht := (forced a b i j c).2 h
    refine ⟨ht, ?_⟩
    intro hi hj
    have neg : -s.jump j = 1 ∨ -s.jump j = -1 := by
      rcases hj with e|e <;> simp [e]
    apply sign (if s.colour i then B else A) (w (a,i)) hi neg ((walk a i).2.2 hi)
    rw [act a i, (hw _ _).mp ht, (hw _ _).mp h, c, zpow_neg]
    rw [← act b j]
    exact (((if s.colour j then B else A)^s.jump j).symm_apply_apply _).symm

end Six.NestDegree
