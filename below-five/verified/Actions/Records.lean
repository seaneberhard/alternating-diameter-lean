import Structure.Relative

/-!
# Counting restrictions of elements of a group

The ambient group G can act with a kernel. A record consists of the
images of the elements of a finite subset A. It is realised by at
least one element of a specified subset of G.
-/
open Finset Equiv Real
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω] (f : G →* Perm Ω)

def data (U : Set G) (A : Finset Ω) : Finset (A → Ω) :=
  univ.filter fun t => ∃ g ∈ U, ∀ a : A, f g a = t a

abbrev Record (U : Set G) (A : Finset Ω) := ↥(data f U A)

def count (U : Set G) (A : Finset Ω) := (data f U A).card
def score (U : Set G) (A : Finset Ω) := log (count f U A:ℝ)

variable {f} {U V T : Set G} {A B : Finset Ω} {x y : G}

theorem record_iff {t : A → Ω} :
    t ∈ data f U A ↔ ∃ g ∈ U, ∀ a : A, f g a = t a :=
  mem_filter.trans (and_iff_right (mem_univ _))

namespace Record
def rep (t : Record f U A) : G := Classical.choose (record_iff.mp t.property)
theorem belongs (t : Record f U A) : rep t ∈ U := (Classical.choose_spec
  (record_iff.mp t.property)).1
theorem read (t : Record f U A) (a : A) : f (rep t) a = t.val a :=
  (Classical.choose_spec (record_iff.mp t.property)).2 a

theorem unique (s t : Record f U A) (h : ∀ a ∈ A, f (rep s) a = f (rep t) a) : s = t := by
  apply Subtype.ext
  funext a
  exact ((read s a).symm.trans (h _ a.property)).trans (read t a)

def write (f : G →* Perm Ω) (A : Finset Ω) (hx : x ∈ U) : Record f U A :=
  ⟨fun a => f x a,record_iff.mpr ⟨x,hx,fun _ => rfl⟩⟩

theorem recover {hx : x ∈ U} {hy : y ∈ U} (e : write f A hx = write f A hy)
    (a : Ω) (ha : a ∈ A) : f x a = f y a :=
  congrFun (congrArg Subtype.val e) ⟨a,ha⟩

theorem extendsRecord (hx : x ∈ U) (a : Ω) (ha : a ∈ A) :
    f (rep (write f A hx)) a = f x a :=
  read _ ⟨a,ha⟩
end Record

theorem positive (f : G →* Perm Ω) (A : Finset Ω) (ne : U.Nonempty) : 0 < count f U A := by
  obtain ⟨g,hg⟩ := ne
  exact card_pos.mpr ⟨_,(Record.write f A hg).property⟩

theorem monotone (f : G →* Perm Ω) (A : Finset Ω) (sub : U ⊆ V) :
    count f U A ≤ count f V A := by
  apply card_le_card
  intro t ht
  obtain ⟨g,hg,h⟩ := record_iff.mp ht
  exact record_iff.mpr ⟨g,sub hg,h⟩

theorem card_count (f : G →* Perm Ω) (A : Finset Ω) (U : Set G) :
    Fintype.card (Record f U A) = count f U A := Fintype.card_coe _

theorem empty_bound (f : G →* Perm Ω) (U : Set G) : count f U ∅ ≤ 1 := by
  simpa [count] using (card_le_univ (data f U ∅))

theorem occupation (f : G →* Perm Ω) (A : Finset Ω) (U : Set G) :
    count f U A ≤ Fintype.card Ω ^ A.card := by
  simpa only [count,Fintype.card_fun,Fintype.card_coe] using card_le_univ (data f U A)

theorem restricted {P : Finset Ω} (p : ∀ g ∈ U, ∀ z ∈ A, f g z ∈ P) :
    count f U A ≤ P.card ^ A.card := by
  let F : Record f U A → (A → P) :=
    fun t a => ⟨f (Record.rep t) a,p _ (Record.belongs t) a a.property⟩
  have inj : Function.Injective F := by
    intro s t e
    exact Record.unique _ _ (fun a ha => congrArg Subtype.val (congrFun e ⟨a,ha⟩))
  simpa only [count,Fintype.card_fun,Fintype.card_coe] using Fintype.card_le_of_injective F inj

#print axioms restricted
end JoinActions
end
