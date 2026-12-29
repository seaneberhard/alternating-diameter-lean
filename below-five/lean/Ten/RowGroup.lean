import Ten.RowTwist

/-!
# The product of the symmetric groups on the active rows

The class cover is a tuple of cycle types, one for each active row.
Neither the action on the slot set nor the action on the state set
has to be transitive.
-/

open Finset Equiv
open scoped Classical MatrixOrder
noncomputable section
namespace Ten.Twist

variable {U : Type*} [Fintype U] [DecidableEq U]

abbrev Types (U : Type*) [Fintype U] [DecidableEq U] :=
  Set.range (Perm.cycleType (α := U))

def rep (t : Types U) : Perm U := t.prop.choose

theorem rep_covers (x : Perm U) : ∃ b : Types U, ∃ g, g * rep b * g⁻¹ = x := by
  let b : Types U := ⟨x.cycleType,x,rfl⟩
  refine ⟨b,isConj_iff.mp (Perm.isConj_of_cycleType_eq ?_)⟩
  exact b.prop.choose_spec

namespace Chains
variable {Ω X A : Type*} {p : Perm Ω} (T : Chains p A)

abbrev Active := {a : A // T.active a}
abbrev Fibre (a : T.Active) := {x : Ω // T.row x = a.val}
abbrev Rows := (a : T.Active) → Perm (T.Fibre a)

def actPoint (h : T.Rows) (x : Ω) :=
  if hx : T.active (T.row x) then (h ⟨T.row x,hx⟩ ⟨x,rfl⟩).val else x

theorem inside (h : T.Rows) (a : T.Active) (x : T.Fibre a) :
    T.actPoint h x.val = (h a x).val := by
  rcases a with ⟨a,ha⟩
  rcases x with ⟨x,hx⟩
  change T.row x = a at hx
  subst a
  exact dite_eq_left ha

theorem act_mul (h k : T.Rows) (x : Ω) :
    T.actPoint (h * k) x = T.actPoint h (T.actPoint k x) := by
  by_cases hx : T.active (T.row x)
  · let a : T.Active := ⟨_,hx⟩
    let y : T.Fibre a := ⟨x,rfl⟩
    change T.actPoint (h*k) y.val = T.actPoint h (T.actPoint k y.val)
    rw [T.inside, T.inside, T.inside]
    rfl
  · simp [actPoint,hx]

theorem act_one (x : Ω) : T.actPoint 1 x = x := by
  unfold actPoint
  split <;> rfl

def hom : T.Rows →* Perm Ω where
  toFun h := {
    toFun := T.actPoint h
    invFun := T.actPoint h⁻¹
    left_inv := fun x => by rw [← T.act_mul, inv_mul_cancel, T.act_one]
    right_inv := fun x => by rw [← T.act_mul, mul_inv_cancel, T.act_one] }
  map_one' := Perm.ext T.act_one
  map_mul' h k := Perm.ext (T.act_mul h k)

theorem acts_in_rows (h : T.Rows) : T.allowed (T.hom h) := by
  constructor
  · intro x
    change T.row (T.actPoint h x) = _
    unfold actPoint
    split
    · rename_i hx
      exact (h ⟨T.row x,hx⟩ ⟨x,rfl⟩).property
    · rfl
  · intro x hx
    exact dite_eq_right hx

variable [Fintype Ω] [DecidableEq Ω]

abbrev Books := (a : T.Active) → Types (T.Fibre a)

theorem row_real (x : T.Rows) : ∃ g, g * x * g⁻¹ = x⁻¹ := by
  choose g hg using fun a => inv_conj (x a)
  exact ⟨g,funext hg⟩

def reps (b : T.Books) : T.Rows := fun a => rep (b a)

theorem row_covers (x : T.Rows) : ∃ b g, g * T.reps b * g⁻¹ = x := by
  choose b g hg using fun a => rep_covers (x a)
  exact ⟨b,g,funext hg⟩

variable [Fintype A] [Fintype X]

theorem trace_bound (π : Perm Ω →* Perm X) (K : Matrix X X ℝ) (pos : K.PosSemidef)
    (inv : ∀ g x y, K (π g x) (π g y) = K x y) :
    (Fintype.card T.Rows : ℝ) * (tw π K p)^2 ≤
      Fintype.card T.Books * ∑ h : T.Rows, (tw π K (T.hom h))^2 :=
  rows π K pos inv p T T.hom T.row_real T.acts_in_rows T.reps T.row_covers

end Chains
end Ten.Twist

#print axioms Ten.Twist.Chains.trace_bound
