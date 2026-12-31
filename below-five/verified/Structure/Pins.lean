import Structure.Relative

/-!
# Counting conjugates after pinning points

For any collection of words U we record their action on q pins.
If two words agree, their quotient fixes the pins. We may also retain
only their conjugation effects on one distinguished element. In either
case the loss in cardinality is at most n^q.
-/
open Finset Equiv Ten.LocalBreak
open scoped Classical
noncomputable section
namespace ShortNormal

variable {n q h k : ℕ} {S T : Set (A n)} {x : A n}

def values (S : Set (A n)) (f : A n → A n) : Finset (A n) :=
  univ.filter fun y => ∃ u ∈ S, f u = y

def readout (P : Fin q → Fin n) (u : A n) (i : Fin q) := u.val (P i)

def pins (P : Fin q → Fin n) (u : A n) := ∀ i, u.val (P i) = P i

def fibre (S : Set (A n)) (h : ℕ) (P : Fin q → Fin n) :=
  {u | Path S h u ∧ pins P u}

theorem pins_eq {P : Fin q → Fin n} {u v : A n} (e : readout P u = readout P v) :
    pins P (u⁻¹*v) := by
  intro i
  change u.val.symm (v.val (P i)) = P i
  rw [Equiv.symm_apply_eq]
  exact (congrFun e i).symm

def base (S : Set (A n)) (P : Fin q → Fin n) (y : Fin q → Fin n) : A n :=
  if t : ∃ v ∈ S, readout P v = y then Classical.choose t else 1

theorem base_spec (P : Fin q → Fin n) {u : A n} (hu : u ∈ S) :
    base S P (readout P u) ∈ S ∧ readout P (base S P (readout P u)) = readout P u := by
  have t : ∃ v ∈ S, readout P v = readout P u := ⟨u,hu,rfl⟩
  unfold base
  rw [dite_eq_left t]
  exact Classical.choose_spec t

theorem countValues (P : Fin q → Fin n) (f : A n → A n)
    (cancel : ∀ a u v : A n, f (a⁻¹*u) = f (a⁻¹*v) → f u=f v)
    (includeDiff : ∀ v ∈ S, ∀ u ∈ S, pins P (v⁻¹*u) → v⁻¹*u ∈ T) :
    (values S f).card ≤ n^q * (values T f).card := by
  have ex (x : values S f) : ∃ u ∈ S, f u = x.val := (mem_filter.mp x.property).2
  choose u mem dest using ex
  let r (x : values S f) := readout P (u x)
  have diff (x : values S f) : (base S P (r x))⁻¹*u x ∈ T :=
    includeDiff _ (base_spec P (mem x)).1 _ (mem x) (pins_eq (base_spec P (mem x)).2)
  let code (x : values S f) : (Fin q → Fin n) × (values T f) :=
    ⟨r x,_,mem_filter.mpr ⟨mem_univ _,_,diff x,rfl⟩⟩
  have inj : Function.Injective code := by
    intro x y he
    have hr : r x = r y := congrArg Prod.fst he
    have hv : f ((base S P (r x))⁻¹*u x) = f ((base S P (r y))⁻¹*u y) :=
      congrArg Subtype.val (congrArg Prod.snd he)
    rw [hr] at hv
    exact Subtype.ext ((dest x).symm.trans ((cancel _ _ _ hv).trans (dest y)))
  have c := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_coe] at c

theorem countConjugates (x : A n) (P : Fin q → Fin n)
    (includeDiff : ∀ v ∈ S, ∀ u ∈ S, pins P (v⁻¹*u) → v⁻¹*u ∈ T) :
    (values S (signal x)).card ≤ n^q * (values T (signal x)).card := by
  apply countValues P _ _ includeDiff
  intro a u v e
  have t := congrArg (fun g => a*g*a⁻¹) e
  simpa [signal,mul_assoc] using t

theorem countPoints (P : Fin q → Fin n)
    (includeDiff : ∀ v ∈ S, ∀ u ∈ S, pins P (v⁻¹*u) → v⁻¹*u ∈ T) :
    Fintype.card S ≤ n^q * Fintype.card T := by
  have c := countValues P id (fun _ _ _ e => mul_left_cancel e) includeDiff
  have same (A' : Set (A n)) : (values A' id).card = Fintype.card A' := by
    rw [← Fintype.card_coe]
    have t : ↑(values A' id) = A' := by
      ext u
      simp [values]
    exact Fintype.card_congr (Equiv.cast (congrArg (fun Z : Set (A n) => ↥Z) t))
  rwa [same,same] at c

theorem countFibre (P : Fin q → Fin n) (symm : ∀ w ∈ S, w⁻¹ ∈ S)
    (bound : h+h ≤ k) (large : fibre S k P ⊆ T) :
    (values {u | Path S h u} (signal x)).card ≤ n^q * (values T (signal x)).card := by
  apply countConjugates x P
  intro v hv u hu eq
  exact large ⟨(((Path.reverse hv symm).append hu).mono bound),eq⟩

#print axioms countPoints
#print axioms countFibre
end ShortNormal
end

