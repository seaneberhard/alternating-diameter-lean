import Six.NestGraph
import Six.NestCodes
import Six.NestBranchCost

/-!
# Encoding starts in the list of coincidence diagrams

The list charges all realised patterns and is chosen before the
conjugators. The labels determine each starting tuple, even though
the change of starting point may depend on the conjugators.
-/

noncomputable section
open Equiv Finset Classical Babai.Alt
namespace Six.NestCatalogue
open NestPattern NestGraph NestCodes NestKernel NestPass

variable {n q r t : ℕ} [NeZero q] {ε : ℝ} {X : Type}
variable (s : Script q) (h : Perm (Fin n))

/-- A tuple of starts, with a retained closed tour based at each. -/
def Tours (r : ℕ) (Z : A n × A n → Finset X) : Prop :=
  ∀ g, ∃ f : ↥(Z g) ↪ (Fin r → Fin n), ∀ z, ∃ w : Pos r q → Fin n,
    Function.Injective (fun a => w (a,0)) ∧ (∀ a, w (a,0) = f z a) ∧
    ∀ a, Follows (conj h left g) (conj h right g) s (fun i => w (a,i))

theorem catalogue (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : 1 ≤ n)
    (len : r*q ≤ t) (dist : ((r*q:ℕ):ℝ)^2 ≤ ε * n)
    (cap : (8*(q:ℝ))^44 / n ≤ 1/2)
    (Z : A n × A n → Finset X) (hz : Tours s h r Z) :
    ∃ c : Code h t ε Z, cost c ≤
      1 + 2*((8*(q:ℝ))^44 / n) + (if s.Bad then 2*(q:ℝ)^2 else 0) := by
  let := Fintype.ofFinite (Pattern r q)
  let T := univ.filter (fun P : Pattern r q => Realised s P)
  let N := Fintype.card ↥T
  let e : ↥T ≃ Fin N := Fintype.equivFin _
  have rt (P : ↥T) : Realised s P.val := (mem_filter.mp P.property).2

  let shape : Fin N → Shape n t ε := fun i =>
    let P := e.symm i
    ⟨E P.val, rules s P.val false, rules s P.val true, excess s P.val,
      volume s P.val (rt P), (edges P.val).trans len,
      le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (edges P.val)) 2) dist⟩
  have enc (g : A n × A n) : Nonempty (↥(Z g) ↪ Σ i, ↥((shape i).valid h g)) := by
    obtain ⟨f,walk⟩ := hz g
    let readStart : (Σ i, ↥((shape i).valid h g)) → Fin r → Fin n :=
      fun y a => y.2.val (index (e.symm y.1).val (a,0))
    have total (z : ↥(Z g)) : ∃ y, readStart y = f z := by
      obtain ⟨w,start,eq,hw⟩ := walk z
      let P : ↥T := ⟨Setoid.ker w, mem_filter.mpr ⟨mem_univ _,
        n,conj h left g,conj h right g,w,(fun _ _ => Iff.rfl),start,hw⟩⟩
      obtain ⟨i,hi⟩ := e.symm.surjective P
      have hw' : ∀ x y, (e.symm i).val.r x y ↔ w x = w y := by
        rw [hi]
        exact fun _ _ => Iff.rfl
      obtain ⟨y,hy,fit⟩ := recover s (e.symm i).val hw' hw
      have mem : y ∈ (shape i).valid h g := by
        change y ∈ NestDiagram.labels (rules s (e.symm i).val false)
          (rules s (e.symm i).val true) h g
        simp only [NestDiagram.labels,mem_filter]
        exact ⟨mem_univ _,fit false,fit true⟩
      exact ⟨⟨i,y,mem⟩,funext fun a => (hy (a,0)).trans (eq a)⟩
    choose a ha using total
    exact ⟨⟨a,fun x y hxy => f.injective (by rw [← ha,← ha,hxy])⟩⟩

  refine ⟨⟨N,shape,fun g => Classical.choice (enc g)⟩,?_⟩
  let fee (P : Pattern r q) : ℝ := 1/(n:ℝ)^excess s P
  change ∑ i, fee (e.symm i).val ≤ _
  rw [Equiv.sum_comp e.symm (fun P => fee P.val), sum_coe_sort T fee]
  exact NestBranchCost.pay s hr hr' T (excess s)
    (fun P hP => ⟨H s P, valid s P (rt ⟨P,hP⟩)⟩)
    (fun P hP => cycle s P (rt ⟨P,hP⟩)) n hn cap

/-- The change of starting point is common to all tours. -/
def Reindex (Z : A n × A n → Finset (Fin n)) : Prop :=
  ∀ g, ∃ σ : Perm (Fin n), ∀ x ∈ Z g, ∃ w,
    w (0 : Fin q) = σ x ∧ Follows (conj h left g) (conj h right g) s w

theorem single {Z} (hz : Reindex s h Z) : Tours s h 1 Z := by
  intro g
  obtain ⟨σ,m⟩ := hz g
  refine ⟨⟨fun z _ => σ z.val,fun x y e =>
    Subtype.ext (σ.injective (congrFun e (0 : Fin 1)))⟩,?_⟩
  intro z
  obtain ⟨v,eq,w⟩ := m _ z.property
  exact ⟨fun x => v x.2,fun _ _ _ => Subsingleton.elim _ _,fun _ => eq,fun _ => w⟩

theorem pair {Z} (hz : Reindex s h Z) : Tours s h 2 (fun g => (Z g).offDiag) := by
  intro g
  obtain ⟨σ,m⟩ := hz g
  let f : ↥(Z g).offDiag → Fin 2 → Fin n :=
    fun z => ![σ z.val.1,σ z.val.2]
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (Prod.ext (σ.injective (congrFun e (0:Fin 2)))
      (σ.injective (congrFun e (1:Fin 2))))
  refine ⟨⟨f,inj⟩,?_⟩
  intro z
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp z.property
  obtain ⟨u,eu,hu⟩ := m _ ha
  obtain ⟨v,ev,hv⟩ := m _ hb
  have neq : u 0 ≠ v 0 := by rw [eu,ev]; exact σ.injective.ne hne

  refine ⟨fun x => (![u,v] x.1) x.2,?_,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (neq e).elim
    · exact (neq e.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact eu
    · exact ev
  · intro i
    fin_cases i
    · exact hu
    · exact hv

theorem empty (Z : A n × A n → Finset X) (hz : ∀ g x, x ∉ Z g) :
    ∃ c : Code h t ε Z, cost c = 0 := by
  let shape : Fin 0 → Shape n t ε := Fin.elim0
  have enc (g : A n × A n) : Nonempty (↥(Z g) ↪ Σ i, ↥((shape i).valid h g)) :=
    ⟨⟨fun z => (hz _ _ z.property).elim,fun z _ _ => (hz _ _ z.property).elim⟩⟩
  exact ⟨⟨0,shape,fun g => Classical.choice (enc g)⟩,by simp [cost]⟩

end Six.NestCatalogue

#print axioms Six.NestCatalogue.catalogue
