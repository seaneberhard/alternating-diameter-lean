import Actions.Records

/-!
# Two product inequalities for the numbers of records

For a lower bound choose representatives independently and concatenate.
For an upper bound translate each fibre by a representative inverse.
These estimates use the action homomorphism, with no normality or
faithfulness assumption.
-/
open Finset Equiv
open scoped Classical
noncomputable section
namespace JoinActions
open Record
variable {G Ω : Type*} [Group G] [Fintype Ω] {f : G →* Perm Ω}
  {U V T : Set G} {A B : Finset Ω}

def Fixes (f : G →* Perm Ω) (x : G) (A : Finset Ω) := ∀ a ∈ A, f x a=a

omit [Fintype Ω] in
theorem fix_iff {x y : G} :
    Fixes f (x⁻¹*y) A ↔ ∀ a ∈ A, f x a = f y a := by
  simp only [Fixes,map_mul,map_inv,Perm.mul_apply]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  change (f x).symm (f y a) = a ↔ _
  rw [Equiv.symm_apply_eq,eq_comm]

theorem lower (prod : ∀ x ∈ U, ∀ y ∈ V, x*y ∈ T)
    (fix : ∀ y ∈ V, Fixes f y A) (B : Finset Ω) :
    count f U A * count f V B ≤ count f T (A ∪ B) := by
  let D := Record f U A × Record f V B
  let r (z : D) := rep z.1
  let s (z : D) := rep z.2
  have mem (z : D) := prod _ (belongs z.1) _ (belongs z.2)
  let F : D → Record f T (A ∪ B) := fun z => write f _ (mem z)
  have inj : Function.Injective F := by
    intro z w eq
    have both (a : Ω) (ha : a ∈ A ∪ B) : f (r z) (f (s z) a) = f (r w) (f (s w) a) := by
      have h : f (r z*s z) a = f (r w*s w) a := recover eq a ha
      simpa only [map_mul,Perm.mul_apply] using h
    have same : z.1=w.1 := by
      apply unique
      intro a ha
      have h := both a (mem_union_left B ha)
      change f (rep z.1) (f (rep z.2) a) = f (rep w.1) (f (rep w.2) a) at h
      rw [fix _ (belongs z.2) _ ha,fix _ (belongs w.2) _ ha] at h
      exact h
    refine Prod.ext same (unique _ _ ?_)
    intro b hb
    have h := both b (mem_union_right A hb)
    change f (rep z.1) (f (rep z.2) b) = f (rep w.1) (f (rep w.2) b) at h
    rw [same] at h
    exact (f _).injective h
  simpa only [D,Record,count,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective F inj

theorem upper (diff : ∀ x ∈ U, ∀ y ∈ U, Fixes f (x⁻¹*y) A → x⁻¹*y ∈ V) (B : Finset Ω) :
    count f U (A ∪ B) ≤ count f U A * count f V B := by
  let D := Record f U (A ∪ B)
  let first (z : D) := write f A (belongs z)
  let q (z : D) := (rep (first z))⁻¹ * rep z
  have inV (z : D) : q z ∈ V := by
    apply diff _ (belongs (first z)) _ (belongs z)
    exact fix_iff.mpr (extendsRecord (belongs z))
  let F : D → Record f U A × Record f V B := fun z => (first z,write f B (inV z))
  have inj : Function.Injective F := by
    intro z w eq
    have same : first z=first w := congrArg Prod.fst eq
    apply unique
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact recover same a ha
    have h : f (q z) a = f (q w) a := recover (hx:=inV z) (hy:=inV w) (congrArg Prod.snd eq) a ha
    simp only [q,same,map_mul,map_inv,Perm.mul_apply] at h
    exact ((f (rep (first w)))⁻¹).injective h
  simpa only [D,Record,count,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective F inj

#print axioms upper
#print axioms lower
end JoinActions
end
