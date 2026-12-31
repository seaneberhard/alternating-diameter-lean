import Actions.Product

/-!
# Sets of short elements with constraints

In J the old letters P are preserved as a set. In H they are fixed
pointwise. Both sets fix the prefix A of the current block.
-/
open Finset Equiv Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
  {x y : G} {P A B V : Finset Ω} {R T : ℝ}

def Keeps (f : G →* Perm Ω) (x : G) (P : Finset Ω) := ∀ z, f x z ∈ P ↔ z ∈ P

theorem Fixes.sub (h : Fixes f x A) (sub : B ⊆ A) : Fixes f x B :=
  fun _ hb => h _ (sub hb)

theorem Fixes.nil (f : G →* Perm Ω) (x : G) : Fixes f x ∅ := by
  intro a ha
  exact (notMem_empty _ ha).elim

theorem Fixes.id (f : G →* Perm Ω) (A : Finset Ω) : Fixes f 1 A := by
  intro a _
  rw [map_one]
  rfl

theorem Fixes.merge (a : Fixes f x A) (b : Fixes f x B) : Fixes f x (A ∪ B) :=
  fun z hz => (mem_union.mp hz).elim (a z) (b z)

theorem Fixes.mul (a : Fixes f x A) (b : Fixes f y A) : Fixes f (x*y) A := by
  intro z hz
  rw [map_mul,Perm.mul_apply,b z hz,a z hz]

theorem Fixes.inv (a : Fixes f x A) : Fixes f x⁻¹ A := by
  intro z hz
  rw [map_inv]
  exact (f x).injective ((Equiv.apply_symm_apply (f x) z).trans (a z hz).symm)

theorem Fixes.keeps (a : Fixes f x A) : Keeps f x A := by
  intro z
  constructor
  · intro hz
    exact (f x).injective (a (f x z) hz) ▸ hz
  · intro h
    rwa [a z h]

theorem Keeps.id (f : G →* Perm Ω) (P : Finset Ω) : Keeps f 1 P := (Fixes.id _ _).keeps

theorem Keeps.mul (a : Keeps f x P) (b : Keeps f y P) : Keeps f (x*y) P := by
  intro z
  rw [map_mul,Perm.mul_apply,a,b]

theorem Keeps.merge (a : Keeps f x A) (b : Keeps f x B) : Keeps f x (A ∪ B) := by
  intro z
  rw [mem_union,a,b,mem_union]

theorem Keeps.inv (a : Keeps f x P) : Keeps f x⁻¹ P := by
  intro z
  rw [map_inv]
  have t := (a ((f x)⁻¹ z)).symm
  change ((f x)⁻¹ z ∈ P ↔ f x ((f x).symm z) ∈ P) at t
  rwa [Equiv.apply_symm_apply] at t

def J (f : G →* Perm Ω) (d : Gauge G) (R : ℝ) (P A : Finset Ω) : Set G :=
  {x | d.dist x ≤ R ∧ Keeps f x P ∧ Fixes f x A}

def H (f : G →* Perm Ω) (d : Gauge G) (R : ℝ) (P A : Finset Ω) : Set G :=
  {x | d.dist x ≤ R ∧ Fixes f x P ∧ Fixes f x A}

theorem jin (f : G →* Perm Ω) (d : Gauge G) (P A : Finset Ω) (h : 0 ≤ R) :
    1 ∈ J f d R P A := ⟨d.unit.le.trans h,Keeps.id _ _,Fixes.id _ _⟩

theorem hin (f : G →* Perm Ω) (d : Gauge G) (P A : Finset Ω) (h : 0 ≤ R) :
    1 ∈ H f d R P A := ⟨d.unit.le.trans h,Fixes.id _ _,Fixes.id _ _⟩

theorem jsub (h : R ≤ T) : J f d R P A ⊆ J f d T P A :=
  fun _ h₁ => ⟨h₁.1.trans h,h₁.2⟩

theorem hsub (h : R ≤ T) : H f d R P A ⊆ H f d T P A :=
  fun _ h₁ => ⟨h₁.1.trans h,h₁.2⟩

theorem hj : H f d R P A ⊆ J f d R P A := fun _ h => ⟨h.1,h.2.1.keeps,h.2.2⟩

theorem jprod (a : x ∈ J f d R P A) (b : y ∈ J f d T P A) :
    x*y ∈ J f d (R+T) P A :=
  ⟨(d.triangle x y).trans (add_le_add a.1 b.1),a.2.1.mul b.2.1,a.2.2.mul b.2.2⟩

theorem jinv (a : x ∈ J f d R P A) : x⁻¹ ∈ J f d R P A :=
  ⟨(d.rev _).le.trans a.1,a.2.1.inv,a.2.2.inv⟩

theorem hprod (a : x ∈ H f d R P A) (b : y ∈ H f d T P A) :
    x*y ∈ H f d (R+T) P A :=
  ⟨(d.triangle x y).trans (add_le_add a.1 b.1),a.2.1.mul b.2.1,a.2.2.mul b.2.2⟩

theorem jdiff (eq : A ∪ B = V) (a : x ∈ J f d R P A) (b : y ∈ J f d R P A)
    (m : Fixes f (x⁻¹*y) B) : x⁻¹*y ∈ J f d (2*R) P V := by
  rw [two_mul,← eq]
  have q := jprod (jinv a) b
  exact ⟨q.1,q.2.1,q.2.2.merge m⟩

#print axioms jdiff
end JoinActions
end
