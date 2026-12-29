import Ten.CutPaths
import Ten.LiveCycles

/-!
# Counting the ends after cutting

The initial cuts use exactly one slot per cycle. The m immediately
preceding slots (including the new start) at different additional cuts
are disjoint, since their indices occupy disjoint intervals.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Twist.Cut

variable {Ω : Type*} [Fintype Ω] (p : Perm Ω) {m : ℕ}

theorem back (x : Ω) (i : ℕ) (hi : i ≤ pos p x) :
    pos p ((p⁻¹^i) x) + i = pos p x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    specialize ih (by omega)
    have h : 0 < pos p (p (p⁻¹ ((p⁻¹^i) x))) := by rw [Chains.cancel2]; omega
    have he := succ p _ h
    rw [Chains.cancel2] at he
    rw [pow_succ',Perm.mul_apply]
    omega

abbrev Extra (m : ℕ) := {x : Ω // dep p m x = 0 ∧ 0 < pos p x}

theorem extra_bound (hm : 0 < m) :
    Fintype.card (Extra p m) ≤ Fintype.card Ω / m := by
  let f : Extra p m × Fin m → Ω := fun x => (p⁻¹^x.2.val) x.1.val
  have he (x : Extra p m × Fin m) : pos p (f x) + x.2.val = pos p x.1.val := by
    apply back
    have h : m ≤ pos p x.1.val := by
      by_contra! h
      have h0 := x.1.property.1
      unfold dep at h0
      rw [Nat.mod_eq_of_lt h] at h0
      exact (Nat.ne_of_gt x.1.property.2) h0
    exact x.2.isLt.le.trans h
  have inj : Function.Injective f := by
    intro x y h
    have hx := he x
    have hy := he y
    rw [h] at hx
    have hi : pos p x.1.val + y.2.val = pos p y.1.val + x.2.val := by omega
    apply_fun (· % m) at hi
    have hx0 : pos p x.1.val % m = 0 := x.1.property.1
    have hy0 : pos p y.1.val % m = 0 := y.1.property.1
    rw [← Nat.mod_add_mod,← Nat.mod_add_mod (pos p y.1.val),hx0,hy0,zero_add,
      zero_add,Nat.mod_eq_of_lt x.2.isLt,Nat.mod_eq_of_lt y.2.isLt] at hi
    refine Prod.ext (Subtype.ext ?_) (Fin.ext hi.symm)
    unfold f at h
    rw [hi] at h
    exact (p⁻¹^x.2.val).injective h
  apply (Nat.le_div_iff_mul_le hm).mpr
  simpa using Fintype.card_le_of_injective _ inj

theorem start (q : Cycles p) : pos p q.out = 0 := by
  have h : (p^0) (base p q.out) = q.out := by simp [base]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (reaches p q.out) h)

abbrev Ends (hm : 0 < m) := {x // ¬ (paths p hm).active ((paths p hm).row x)}

def before (hm : 0 < m) (x : Ω) (hx : dep p m x = 0) : Ends p hm :=
  ⟨p⁻¹ x,fun h => by
    have ht := (last_iff p hm _).mp h
    rw [Chains.cancel2,hx] at ht
    exact Nat.lt_irrefl _ ht⟩

def initial (hm : 0 < m) (q : Cycles p) : Ends p hm :=
  before p hm q.out (by simp [dep,start])

theorem ends_bound (hm : 0 < m) :
    cycles p ≤ Fintype.card (Ends p hm) ∧
      Fintype.card (Ends p hm) ≤ cycles p + Fintype.card Ω / m := by
  have inj : Function.Injective (initial p hm) := by
    intro x y h
    have hv : p⁻¹ x.out = p⁻¹ y.out := congrArg Subtype.val h
    have e := p⁻¹.injective hv
    exact (Quotient.out_eq x).symm.trans ((congrArg (Quotient.mk _) e).trans (Quotient.out_eq y))
  refine ⟨Fintype.card_le_of_injective _ inj,?_⟩
  let f : (Cycles p ⊕ Extra p m) → Ends p hm :=
    Sum.elim (initial p hm) (fun x => before p hm x.val x.property.1)
  have surj : Function.Surjective f := by
    intro x
    have hx : dep p m (p x.val) = 0 := by
      by_contra! h
      exact x.property ((last_iff p hm _).mpr (Nat.pos_of_ne_zero h))
    rcases Nat.eq_zero_or_pos (pos p (p x.val)) with h|h
    · refine ⟨.inl (Quotient.mk _ (p x.val)),Subtype.ext ?_⟩
      have he := loc p (p x.val)
      rw [h,pow_zero,Perm.one_apply] at he
      change p⁻¹ (base p (p x.val)) = x.val
      rw [he,Chains.cancel1]
    · exact ⟨.inr ⟨_,hx,h⟩,Subtype.ext (Chains.cancel1 p x.val)⟩
  have h := Fintype.card_le_of_surjective _ surj
  rw [Fintype.card_sum] at h
  exact h.trans (Nat.add_le_add_left (extra_bound p hm) _)

theorem cut_bound (hm : 0 < m) :
    cycles p + (paths p hm).size ≤ Fintype.card Ω ∧
      Fintype.card Ω ≤ cycles p + (paths p hm).size + Fintype.card Ω / m := by
  have h := ends_bound p hm
  let r := fun x => (paths p hm).active ((paths p hm).row x)
  have e : Fintype.card (Ends p hm) = Fintype.card Ω - (paths p hm).size :=
    Fintype.card_subtype_compl r
  have h' : (paths p hm).size ≤ Fintype.card Ω := Fintype.card_subtype_le r
  omega

end Ten.Twist.Cut

#print axioms Ten.Twist.Cut.cut_bound
