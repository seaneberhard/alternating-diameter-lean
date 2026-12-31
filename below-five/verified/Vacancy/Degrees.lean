import Vacancy.Paths

/-!
# Deleting small degrees in a finite symmetric graph

We count ordered pairs, so removing a point costs twice its degree.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vacancy
variable {Ω : Type*} {A : Finset Ω} {E : Ω → Ω → Prop} {k : ℕ}

def pairs (E : Ω → Ω → Prop) (A : Finset Ω) := ∑ a ∈ A, (nbr E A a).card

theorem remove (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬E a a) {x : Ω} (hx : x ∈ A) :
    pairs E A = pairs E (A.erase x) + 2*(nbr E A x).card := by
  let B := A.erase x
  have decomp : A=insert x B := (insert_erase hx).symm
  have out : x ∉ B := notMem_erase _ _
  have next (z : Ω) : (nbr E A z).card = (nbr E B z).card + if E x z then 1 else 0 := by
    rw [decomp]
    unfold nbr
    rw [filter_insert]
    by_cases p : E x z
    · rw [ite_eq_left p,ite_eq_left (sym _ _ p),card_insert_of_notMem (fun h => out (mem_filter.mp h).1)]
    · rw [ite_eq_right p,ite_eq_right (fun h => p (sym _ _ h)),add_zero]
  have eq : (B.filter (E x)).card = (nbr E A x).card := by
    rw [next x,ite_eq_right (irr x),add_zero]
    rfl
  unfold pairs
  rw [← add_sum_erase A _ hx]
  change _ + (∑ z ∈ B, _) = (∑ z ∈ B, (nbr E B z).card) + _
  have c : (∑ z ∈ B, (nbr E A z).card) = (∑ z ∈ B, (nbr E B z).card) + (nbr E A x).card := by
    rw [sum_congr rfl (fun z _ => next z)]
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,eq]
  rw [c]
  omega

theorem core (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬E a a)
    (dense : 2*k*A.card < pairs E A) :
    ∃ B ⊆ A, B.Nonempty ∧ ∀ a ∈ B, k < (nbr E B a).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have ne : A.Nonempty := by
      by_contra! e
      simp [e,pairs] at dense
    by_cases high : ∀ a ∈ A, k < (nbr E A a).card
    · exact ⟨A,Subset.rfl,ne,high⟩
    push Not at high
    obtain ⟨x,hx,small⟩ := high
    have old : A.card = (A.erase x).card+1 := (card_erase_add_one hx).symm
    rw [remove sym irr hx,old,mul_add,mul_one] at dense
    obtain ⟨B,sub,pos,ok⟩ := ih _ (erase_ssubset hx) (by omega)
    exact ⟨B,sub.trans (erase_subset _ _),pos,ok⟩

theorem choose_path (sym : ∀ a b, E a b → E b a) (irr : ∀ a, ¬E a a)
    (dense : 2*(k+2)*A.card < pairs E A) :
    ∃ x i j, Line A E x j ∧ 2 ≤ i ∧ i < j ∧ k+2 ≤ j ∧
      E (x i) (x 0) ∧ E (x j) (x 0) := by
  obtain ⟨B,sub,pos,ok⟩ := core sym irr dense
  obtain ⟨x,i,j,l,z,a,b,t,u⟩ := returns sym irr pos ok
  exact ⟨x,i,j,⟨fun u h => sub (l.hit u h),l.inj,l.step⟩,z,a,b,t,u⟩

#print axioms choose_path
end Vacancy
end
