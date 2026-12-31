import OrderJoin.Components
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# A cycle with two letters in reserve

Each transposition in the list description of the cycle is paired
with a swap of the two reserve letters. This costs two marked triples.
Any residual action on the reserve letters is disjoint from the cycle
and therefore preserves the required divisor of the order.
-/
open Finset Equiv Equiv.Perm ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} [Fintype Ω] {i x y r s : Ω} {X : Finset (Perm Ω)}
local notation "N" => Fintype.card Ω
local notation "B" => (2*N^3+8)

theorem pair (hx : x ∈ part X i) (hy : y ∈ part X i) (hr : r ∈ part X i) (hs : s ∈ part X i)
    (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r) (xs : x ≠ s) (rs : r ≠ s) :
    Path (alphabet X) (2*B) (swap x y * swap r s) := by
  have eq : swap x y * swap r s = spin x r y * spin r s x := by
    rw [spin,spin,swap_comm r x,← mul_assoc,mul_assoc (swap x y),swap_mul_self,mul_one]
  rw [eq,two_mul]
  exact (internal hx hr hy xr xy yr.symm).append (internal hr hs hx rs xr.symm xs.symm)

theorem reserve (l : List Ω) (nd : l.Nodup) (placed : ∀ z ∈ l, z ∈ part X i)
    (hr : r ∈ part X i) (hs : s ∈ part X i) (rs : r ≠ s) (rl : r ∉ l) (sl : s ∉ l) :
    ∃ t : Perm Ω, (∀ z, z ≠ r → z ≠ s → t z = z) ∧
      Path (alphabet X) (l.length*(2*B)) (l.formPerm*t) := by
  induction l with
  | nil =>
    refine ⟨1,fun _ _ _ => rfl,?_⟩
    simpa using (Path.zero (W:=alphabet X))
  | cons x l ih =>
    cases l with
    | nil =>
      refine ⟨1,fun _ _ _ => rfl,?_⟩
      rw [List.formPerm_singleton,one_mul]
      exact Path.zero.mono (Nat.zero_le _)
    | cons y l =>
      obtain ⟨nx,ns⟩ := List.nodup_cons.mp nd
      have xy : x ≠ y := fun e => nx (by simp [e])
      have xr : x ≠ r := fun e => rl (by simp [e])
      have yr : y ≠ r := fun e => rl (by simp [e])
      have xs : x ≠ s := fun e => sl (by simp [e])
      have tailR : r ∉ y::l := fun h => rl (List.mem_cons_of_mem x h)
      have tailS : s ∉ y::l := fun h => sl (List.mem_cons_of_mem x h)
      obtain ⟨t,off,q⟩ := ih ns (fun z hz => placed z (List.mem_cons_of_mem _ hz)) tailR tailS
      have p := pair (placed x (by simp)) (placed y (by simp)) hr hs xy xr yr xs rs
      have c : Perm.Disjoint (swap r s) (y::l).formPerm := by
        intro z
        by_cases hz : z ∈ y::l
        · exact Or.inl (swap_apply_of_ne_of_ne (fun e => tailR (e ▸ hz)) (fun e => tailS (e ▸ hz)))
        exact Or.inr (List.formPerm_apply_of_notMem hz)
      refine ⟨swap r s * t,fun z zr zs => ?_,?_⟩
      · rw [Perm.mul_apply,off z zr zs,swap_apply_of_ne_of_ne zr zs]
      have out := p.append q
      rw [mul_assoc,← mul_assoc (swap r s),c.commute.eq,mul_assoc (y::l).formPerm,
        ← mul_assoc (swap x y),← List.formPerm_cons_cons] at out
      rw [List.length_cons,Nat.succ_mul,add_comm]
      exact out

theorem oneCycle (l : List Ω) (nd : l.Nodup) (two : 2 ≤ l.length)
    (placed : ∀ z ∈ l, z ∈ part X i) (hr : r ∈ part X i) (hs : s ∈ part X i)
    (rs : r ≠ s) (rl : r ∉ l) (sl : s ∉ l) :
    ∃ g : Perm Ω, (∀ z, z ∉ r::s::l → g z = z) ∧
      Path (alphabet X) (l.length*(2*B)) g ∧ l.length ∣ orderOf g := by
  obtain ⟨t,off,q⟩ := reserve l nd placed hr hs rs rl sl
  refine ⟨l.formPerm*t,?_,q,?_⟩
  · intro z hz
    simp only [List.mem_cons,not_or] at hz
    rw [Perm.mul_apply,off z hz.1 hz.2.1,List.formPerm_apply_of_notMem hz.2.2]
  have dis : Perm.Disjoint l.formPerm t := by
    intro z
    by_cases hz : z ∈ l
    · exact Or.inr (off z (fun e => rl (e ▸ hz)) (fun e => sl (e ▸ hz)))
    exact Or.inl (List.formPerm_apply_of_notMem hz)
  have ns : ∀ x, l ≠ [x] := by
    intro x e
    rw [e,List.length_singleton] at two
    omega
  rw [dis.orderOf,(List.isCycle_formPerm nd two).orderOf,
    List.support_formPerm_of_nodup _ nd ns,List.toFinset_card_of_nodup nd]
  exact Nat.dvd_lcm_left _ _

#print axioms oneCycle
end TwoReadings
end
