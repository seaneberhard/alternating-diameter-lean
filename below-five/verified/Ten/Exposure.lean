import Ten.FibreProjection
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Ten.PositiveExpansion
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Independent samples with prescribed coordinates

A partial swap of two independent samples preserves the product mean.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M X : Type*} [Fintype M] [Fintype X]
def splice (S : Finset M) (x y : M → X) : M → X :=
  fun i => if i ∈ S then x i else y i

omit [Fintype M] [Fintype X] in
theorem spliceTwice (S : Finset M) (x y : M → X) :
    splice S (splice S x y) (splice S y x) = x := by
  funext i
  by_cases h : i ∈ S <;> simp [splice,h]

def shuffle (S : Finset M) : Perm ((M → X) × (M → X)) :=
  { toFun := fun p => (splice S p.1 p.2,splice S p.2 p.1)
    invFun := fun p => (splice S p.1 p.2,splice S p.2 p.1)
    left_inv := by rintro ⟨x,y⟩; simp only [spliceTwice]
    right_inv := by rintro ⟨x,y⟩; simp only [spliceTwice] }

theorem partialSwap (S : Finset M) (f : (M → X) → (M → X) → ℝ) :
    U (fun x => U fun y => f (splice S x y) (splice S y x)) =
      U (fun x => U fun y => f x y) := by
  have a := U_equiv (shuffle S) (fun p => f (splice S p.1 p.2) (splice S p.2 p.1))
    (fun p => f p.1 p.2) (fun _ => rfl)
  rwa [U_prod,U_prod (fun p => f p.1 p.2)] at a

theorem spliceMean [Nonempty X] (S : Finset M) (f : (M → X) → ℝ) :
    U (fun x => U fun y => f (splice S x y)) = U f := by
  simpa only [U_const] using partialSwap S (fun x _ => f x)

omit [Fintype M] [Fintype X] in
theorem spliceNest (S T : Finset M) (x y z : M → X) :
    splice T (splice S x y) z = splice (S ∩ T) x (splice T y z) := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [splice,hs,ht]

end Ten.Reload
end

/-!
## Gram kernel for coordinate averages

Two conditional means tested against each other see precisely the
coordinates held in common.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M X : Type*} [Fintype M] [Fintype X]
def expose (S : Finset M) (f : (M → X) → ℝ) (x : M → X) :=
  U fun y => f (splice S x y)

def exposure (f : (M → X) → ℝ) (S : Finset M) :=
  U fun x => (expose S f x)^2

theorem exposeSwap (S : Finset M) (f g : (M → X) → ℝ) :
    U (fun x => expose S f x * g x) = U (fun x => f x * expose S g x) := by
  simpa only [spliceTwice,U_mul,U_mulR,expose] using
    partialSwap S (fun x y => f x * g (splice S x y))

variable [Nonempty X]

theorem exposeNest (S T : Finset M) (f : (M → X) → ℝ) :
    expose S (expose T f) = expose (S ∩ T) f := by
  funext x
  simp only [expose,spliceNest]
  exact spliceMean T (fun z => f (splice (S ∩ T) x z))

theorem exposeGram (S T : Finset M) (f : (M → X) → ℝ) :
    U (fun x => expose S f x * expose T f x) = exposure f (S ∩ T) := by
  simp only [exposure,sq,exposeSwap,exposeNest,inter_self]

theorem exposeAll (f : (M → X) → ℝ) : expose univ f = f := by
  funext x
  have h (y : M → X) : splice univ x y = x := by ext i; simp [splice]
  simp only [expose,h,U_const]

end Ten.Reload
end

/-!
## Symmetric lists

All that matters for a symmetric statistic is how many coordinates
are exposed.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M X : Type*} [Fintype M] [Fintype X]
def SymmList (f : (M → X) → ℝ) :=
  ∀ (x : M → X) (e : Perm M), f (x ∘ e) = f x

omit [Fintype M] in
theorem moveSlots {S T : Finset M} (h : S.card = T.card) :
    ∃ e : Perm M, ∀ i, e i ∈ T ↔ i ∈ S := by
  let e : {i // i ∈ S} ≃ {i // i ∈ T} :=
    Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, fun i =>
    ⟨fun a => Classical.byContradiction fun hi => e.extendSubtype_not_mem i hi a,
      fun hi => e.extendSubtype_mem i hi⟩⟩

theorem relabelSlots (e : Perm M) (f : (M → X) → ℝ) :
    U (fun x => f (x ∘ e)) = U f :=
  U_equiv (e.symm.arrowCongr (Equiv.refl X)) _ _ (fun _ => rfl)

variable {f : (M → X) → ℝ}

theorem exposureSame (hf : SymmList f) {S T : Finset M} (h : S.card = T.card) :
    exposure f S = exposure f T := by
  obtain ⟨e,he⟩ := moveSlots h
  have a (x y : M → X) : splice S (x ∘ e) (y ∘ e) = splice T x y ∘ e := by
    funext i
    simp only [splice,Function.comp_apply,he]
  have b (x : M → X) : expose S f (x ∘ e) = expose T f x := by
    unfold expose
    rw [← relabelSlots e (fun y => f (splice S (x ∘ e) y))]
    simp only [a,hf _ e]
  unfold exposure
  rw [← relabelSlots e (fun x => (expose S f x)^2)]
  simp only [b]

def level (f : (M → X) → ℝ) (k : ℕ) :=
  if h : ∃ S : Finset M, S.card = k then exposure f h.choose else 0

theorem level_eq (hf : SymmList f) (S : Finset M) :
    level f S.card = exposure f S := by
  have h : ∃ T : Finset M, T.card = S.card := ⟨S,rfl⟩
  rw [level,dite_eq_left h]
  exact exposureSame hf h.choose_spec

end Ten.Reload
end

/-!
## Deleting coordinates of a symmetric statistic

This estimate concerns independent samples and includes lists with
repeated letters.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {M X : Type*} [Fintype M] [Fintype X]
variable [Nonempty X] {f : (M → X) → ℝ} {d n : ℕ} {ε C : ℝ}

theorem sizesKernel (hf : SymmList f) :
    GramSizes univ (fun S => expose S f) (level f) := by
  intro S _ T _
  rw [exposeGram,level_eq hf]

theorem deletion (hf : SymmList f) (A : Finset M)
    (small : 2*A.card ≤ Fintype.card M) (hn : Fintype.card M ≤ n) (pos : 1 ≤ n)
    (he : 0 ≤ ε) (low : ∀ S : Finset M, S.card < d → exposure f S ≤ ε)
    (cap : U (fun x => (f x)^2) ≤ C) :
    exposure f A ≤
      ((A.card:ℝ)+1)*((n:ℝ)^d*ε)+(1/2:ℝ)^d*C := by
  have lo (k : ℕ) (hk : k ≤ Fintype.card M) (hd : k < d) : level f k ≤ ε := by
    obtain ⟨S,_,rfl⟩ := exists_subset_card_eq (s:=(univ : Finset M)) (by rwa [card_univ] : k ≤ _)
    rw [level_eq hf]
    exact low S hd
  have l : level f (Fintype.card M) ≤ C := by
    rw [← card_univ,level_eq hf,exposure,exposeAll]
    exact cap
  rw [← level_eq hf]
  apply (gramLoss small hn pos (fun j hj =>
    coefNN (sizesKernel hf) (by rwa [card_univ] : j ≤ _)) he lo).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by positivity))

end Ten.Reload
end

/-!
## Averaging over the second part of a list
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I V X : Type*} [Fintype I] [Fintype V] [Fintype X]
theorem sumSamples {D : Fintype (I ⊕ V → X)} (f : (I ⊕ V → X) → ℝ) :
    @U _ D f = U (fun x : I → X => U (fun y : V → X => f (Sum.elim x y))) := by
  let _ := D
  have a := U_equiv (sumArrowEquivProdArrow I V X).symm
    (fun p => f (Sum.elim p.1 p.2)) f (fun _ => rfl)
  rw [U_prod] at a
  exact a.symm

def leftPart (I V : Type*) [Fintype I] : Finset (I ⊕ V) :=
  univ.map (.inl)

omit [Fintype V] in
theorem leftSize : (leftPart I V).card = Fintype.card I := by
  rw [leftPart,card_map,card_univ]

variable [Nonempty X]

theorem exposeLeft (f : (I ⊕ V → X) → ℝ) (x : I → X) (y : V → X) :
    expose (leftPart I V) f (Sum.elim x y) =
      U fun z : V → X => f (Sum.elim x z) := by
  have b (s : I → X) (t : V → X) :
      splice (leftPart I V) (Sum.elim x y) (Sum.elim s t) = Sum.elim x t := by
    funext i
    cases i <;> simp [splice,leftPart]
  rw [expose,sumSamples]
  simp only [b,U_const]

theorem hasBound {Y : Type*} {D : Fintype Y} [Nonempty Y] {f : Y → ℝ} {a : ℝ}
    (cap : ∀ y, f y ≤ a) : @U _ D f ≤ a := by
  let _ := D
  exact U_le cap

theorem deletionSum {f : (I ⊕ V → X) → ℝ} (hf : SymmList f) {d : ℕ} {ε C : ℝ}
    (small : Fintype.card I ≤ Fintype.card V)
    (hn : Fintype.card I + Fintype.card V ≤ Fintype.card X)
    (he : 0 ≤ ε) (low : ∀ S : Finset (I ⊕ V), S.card < d → exposure f S ≤ ε)
    (cap : ∀ x, (f x)^2 ≤ C) :
    U (fun x : I → X => (U (fun z : V → X => f (Sum.elim x z)))^2) ≤
      ((Fintype.card I:ℝ)+1)*((Fintype.card X:ℝ)^d*ε)+(1/2:ℝ)^d*C := by
  have h := deletion hf (leftPart I V) (by rw [leftSize,Fintype.card_sum]; omega)
    (by rwa [Fintype.card_sum] : _ ≤ Fintype.card X) Fintype.card_pos he low (hasBound (f:=fun x => (f x)^2) cap)
  rw [exposure,sumSamples] at h
  simpa only [leftSize,exposeLeft,U_const] using h

end Ten.Reload
end

#print axioms Ten.Reload.partialSwap
#print axioms Ten.Reload.spliceMean
#print axioms Ten.Reload.exposeNest
#print axioms Ten.Reload.exposeGram
#print axioms Ten.Reload.exposureSame
#print axioms Ten.Reload.level_eq
#print axioms Ten.Reload.sizesKernel
#print axioms Ten.Reload.deletion
#print axioms Ten.Reload.sumSamples
#print axioms Ten.Reload.deletionSum
