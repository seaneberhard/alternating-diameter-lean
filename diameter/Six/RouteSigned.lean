import Six.RouteLeaf
import Six.NestKernel

/-!
A signed walk on the actual alternating group, paper.tex 879–920,
1894–1914 and 2393–2398. Its retained one- and two-letter kernels use the
same sign string and the same short-cycle exclusions as the collision count.
-/
noncomputable section
namespace Six.RouteSigned

open Classical Finset NestChain NestKernel NestLoss

variable {n : ℕ} (A B : Babai.Alt.A n)

/-- Evaluate the expansion inside the group, in order of action. -/
def letter (a : Letter) : Babai.Alt.A n :=
  let g := if a.1 then B else A
  if a.2 then g⁻¹ else g

def word : List Letter → Babai.Alt.A n
  | [] => 1
  | a :: l => word l * letter A B a

theorem word_val (l : List Letter) : (word A B l).val = eval A.val B.val l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (word A B l).val * (letter A B a).val = eval A.val B.val l * act A.val B.val a
    rw [ih]
    rcases a with ⟨c,s⟩
    cases c <;> cases s <;> rfl

def signed (i m : ℕ) : RouteLeaf.Walk (Signs m) n where
  p := ⟨weight, weight_nonneg, weight_total m⟩
  w j := word A B (expanded i j)
  ok x j := decide (Retained A.val B.val (expanded i j) x)

theorem value (i m : ℕ) (j : Signs m) :
    ((signed A B i m).w j).val = eval A.val B.val (expanded i j) :=
  word_val A B _

theorem ok (i m : ℕ) (x : Fin n) (j : Signs m) :
    (signed A B i m).ok x j ↔ Retained A.val B.val (expanded i j) x :=
  decide_eq_true_iff

theorem row (i m : ℕ) (x y : Fin n) :
    (signed A B i m).row x y = singleK (@weight m)
      (fun j => eval A.val B.val (expanded i j))
      (fun j => Retained A.val B.val (expanded i j)) x y := by
  unfold RouteLeaf.Walk.row RouteLeaf.Walk.slice singleK kernel
  refine sum_congr rfl fun j _ => ?_
  simp only [ok, value]
  split_ifs <;> rfl

theorem joint (i m : ℕ) (s r : Pair (Fin n)) :
    (signed A B i m).joint s.1.1 s.1.2 r.1.1 r.1.2 = pairK (@weight m)
      (fun j => eval A.val B.val (expanded i j))
      (fun j => Retained A.val B.val (expanded i j)) s r := by
  unfold RouteLeaf.Walk.joint RouteLeaf.Walk.slice pairK kernel
  refine sum_congr rfl fun j _ => ?_
  have h : (signed A B i m).p.mass j = weight j := rfl
  rcases r with ⟨⟨u,v⟩,huv⟩
  simp only [ok, value, h, actPair, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> tauto

theorem joint_diag (i m : ℕ) (x a y : Fin n) (h : x ≠ a) :
    (signed A B i m).joint x a y y = 0 := by
  unfold RouteLeaf.Walk.joint RouteLeaf.Walk.slice
  apply sum_eq_zero
  intro j _
  split
  · rename_i h1
    split
    · rename_i h2
      exact (h (((signed A B i m).w j).val.injective (h2.2.trans h1.2.symm))).elim
    · rfl
  · rfl

theorem fixed (i m : ℕ) (j : Signs m) (x : Fin n) (hx : x ∈ pins A.val B.val i) :
    ((signed A B i m).w j).val x = x := by
  rw [value]
  exact eval_walk_fixes A.val B.val le_rfl true (signs j) hx

theorem length_le (i m : ℕ) (j : Signs m) :
    (expanded i j).length ≤ 2*(m+1)*2^i := by
  simpa only [expanded, signs_length] using walk_length_le i true (signs j)

/-- This applies both to ordinary word length and to displacement. -/
theorem short (i m : ℕ) (Λ : Babai.Alt.A n → ℝ) (unit : Λ 1 = 0)
    (sub : ∀ g h, Λ (g*h) ≤ Λ g + Λ h) (inv : ∀ g, Λ g⁻¹ = Λ g)
    (R : ℝ) (hR : 0 ≤ R) (hA : Λ A ≤ R) (hB : Λ B ≤ R) (j : Signs m) :
    Λ ((signed A B i m).w j) ≤ (↑(2*(m+1)*2^i : ℕ):ℝ) * R := by
  have le (a : Letter) : Λ (letter A B a) ≤ R := by
    rcases a with ⟨c,s⟩
    cases c <;> cases s <;> simp [letter, inv, hA, hB]
  have cost (l : List Letter) : Λ (word A B l) ≤ l.length * R := by
    induction l with
    | nil => simp [word, unit]
    | cons a l ih =>
      rw [word, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      exact (sub _ _).trans (add_le_add ih (le a))
  exact (cost (expanded i j)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (length_le i m j)) hR)

/-- Count discarded starting letters before averaging the uniformly
distributed free signs. -/
theorem bad (i m : ℕ) (f : ℕ) (hA : (NestChain.short A.val).card ≤ f)
    (hB : (NestChain.short B.val).card ≤ f) :
    ∑ x, (signed A B i m).failure x ≤ (↑(2*(m+1)*2^i : ℕ):ℝ) * f := by
  have charge (j : Signs m) :
      (∑ x, if (signed A B i m).ok x j then (0:ℝ) else (signed A B i m).p.mass j) =
        weight j * (discarded A.val B.val (expanded i j)).card := by
    have eq (x : Fin n) : (if (signed A B i m).ok x j then (0:ℝ)
        else (signed A B i m).p.mass j) =
        if x ∈ discarded A.val B.val (expanded i j) then weight j else 0 := by
      simp only [mem_discarded, ite_not, ok]
      split_ifs <;> rfl
    simp_rw [eq]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  unfold RouteLeaf.Walk.failure
  rw [sum_comm]
  simp_rw [charge]
  have bound (j : Signs m) : ((discarded A.val B.val (expanded i j)).card : ℝ) ≤
      (↑(2*(m+1)*2^i : ℕ):ℝ) * f := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr ((card_discarded_le A.val B.val _ hA hB).trans
      (Nat.mul_le_mul_right _ (length_le i m j)))
  exact (sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (bound j) (weight_nonneg j)).trans_eq
      (by rw [← sum_mul, weight_total, one_mul])

end Six.RouteSigned
