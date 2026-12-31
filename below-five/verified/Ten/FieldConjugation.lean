import Ten.TupleSlices
import Ten.FibreProjection
import Mathlib.Data.Fintype.Pi

/-!
# Averaging a pair of permutations conditional on its prefix
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X : Type*} [Fintype I] [Fintype J] [Fintype X]

theorem normalizedConj {R : Type*} [Fintype R] (e : R ≃ Perm X)
    (w : Perm X) (move : 10*(stationary w).card ≤ 6*Fintype.card X)
    (small : 1000*Fintype.card J ≤ Fintype.card X)
    {f : Row J X} (hf : Pure f) :
    U (fun i : R => ∑ y, f y * f (relabel (e i) w y)) ≤
      (4/5:ℝ)^(Fintype.card J)*E f := by
  have a : 0 < (Fintype.card (Perm X):ℝ) := by positivity
  rw [U,Fintype.sum_equiv e _ (fun g => ∑ y, f y * f (relabel g w y)) (fun _ => rfl),
    Fintype.card_congr e,div_le_iff₀ a]
  apply (le_abs_self _).trans
  exact (pairConj w move small hf).trans_eq (by unfold centralFactor;ring)

variable {x : I ↪ X}

def corr (f : Row J (Rest x)) (a b h : Perm X) :=
  ∑ y, ∑ z, f y * f z *
    (if a ∘ (h ∘ plain (x:=x) y) = b ∘ (h ∘ plain (x:=x) z) then (1:ℝ) else 0)

theorem corrForm (f : Row J (Rest x)) {a b h : Perm X} (e : agree a b (place x h))
    (r : Perm (Rest x)) :
    corr f a b (h*extendRest x r) =
      ∑ y, f y * f (relabel r (induced x e) y) := by
  simp only [corr,turnSuffix x e,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem corrSelf (f : Row J (Rest x)) (a h : Perm X) :
    corr f a a h = E f := by
  have eq (y z : J ↪ Rest x) :
      a ∘ (h ∘ plain (x:=x) y) = a ∘ (h ∘ plain (x:=x) z) ↔ y = z := by
    refine ⟨fun e => ?_,fun e => by rw [e]⟩
    exact Function.Embedding.ext fun i =>
      Subtype.ext (h.injective (a.injective (congrFun e i)))
  simp only [corr,eq,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,E,sq]

theorem corrBound {f : Row J (Rest x)} (hf : Pure f)
    {a b h : Perm X} (e : agree a b (place x h))
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : 100*agreeCount a b ≤ 55*Fintype.card X) :
    U (fun r : Perm (Rest x) => corr f a b (h*extendRest x r)) ≤
      (4/5:ℝ)^(Fintype.card J)*E f := by
  simp only [corrForm f e]
  refine normalizedConj (Equiv.refl _) (induced x e) ?_ ?_ hf
  · rw [restCard]
    have := fixBound x e
    omega
  · rw [restCard];omega

end Ten.Reload
end

/-!
## The resampling matrix at a list of exposed points

The list can have repeated entries. Its length alone controls the
diagonal probability in the resampling.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

abbrev Entry (J X : Type*) := (J → X) → (J → X) → ℝ

def evaluate {x : I ↪ X} (f : Row J (Rest x)) (h : Perm X) (M : Entry J X) :=
  ∑ y, ∑ z, f y * f z * M (h ∘ plain (x:=x) y) (h ∘ plain (x:=x) z)

variable (u : G → Perm X) (L : V → X)

def reading (a : G) : V → X := (u a) ∘ L

def fibreRow (Y Z : J → X) (a b : G) : ℝ :=
  if (u a) ∘ Y = (u b) ∘ Z then 1 else 0

def field : Entry J X := fun Y Z =>
  U fun a => ∑ b, pick (reading u L) a b * fibreRow u Y Z a b

omit [Fintype X] in
theorem fieldNN (Y Z : J → X) : 0 ≤ field u L Y Z := by
  refine U_nn fun a => sum_nonneg fun b _ =>
    mul_nonneg (nnPick _ _ _) ?_
  unfold fibreRow
  split <;> norm_num

omit [Fintype X] in
theorem fieldOne [Nonempty G] (Y Z : J → X) : field u L Y Z ≤ 1 := by
  apply U_le
  intro a
  refine le_trans ?_ (pickTotal (reading u L) a).le
  refine sum_le_sum fun b _ => mul_le_of_le_one_right (nnPick _ _ _) ?_
  unfold fibreRow
  split <;> norm_num

omit [Fintype X] in
theorem fieldReindex {V' : Type*} (e : V' ≃ V) :
    field (J:=J) u (L ∘ e) = field u L := by
  have h (b a : G) : reading u (L ∘ e) b = reading u (L ∘ e) a ↔
      reading u L b = reading u L a := by
    constructor
    · intro p
      funext i
      obtain ⟨z,rfl⟩ := e.surjective i
      exact congrFun p z
    · exact fun p => congrArg (fun k => k ∘ e) p
  have e' : pick (reading u (L ∘ e)) = pick (reading u L) := by
    funext a b
    simp only [pick,cell,h]
  unfold field
  rw [e']

theorem scoreField {x : I ↪ X} (f : Row J (Rest x)) (h : Perm X) :
    evaluate f h (field u L) =
      U fun a => ∑ b, pick (reading u L) a b * corr f (u a) (u b) h := by
  simp only [evaluate,field,← U_mul,← U_sum]
  congr 1
  funext a
  simp only [corr,fibreRow,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun b y =>
    ∑ z, pick (reading u L) a b *
      (f y * f z * (if u a ∘ (h ∘ plain y) = u b ∘ (h ∘ plain z) then (1:ℝ) else 0)))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => ?_
  exact mul_left_comm _ _ _

theorem rare [Fintype V] :
    U (fun a => pick (reading u L) a a) ≤
      (Fintype.card X:ℝ)^Fintype.card V / Fintype.card G := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa [Fintype.card_fun] using pickTrace (reading u L)

end Ten.Reload
end

/-!
## The contribution of resampling, before averaging over prefixes

Pairs of distinct elements are controlled by harmonic contraction.
On the diagonal we keep the exact resampling probability.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable {x : I ↪ X} {f : Row J (Rest x)}
  {u : G → Perm X} {L : V → X}

def factor (J : Type*) [Fintype J] := (4/5:ℝ)^(Fintype.card J)

theorem averagedPair (hf : Pure f) (h : Perm X) (a b : G)
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X)
    (reads : ∀ i j, reading u L i = reading u L j → agree (u i) (u j) (place x h)) :
    U (fun r : Perm (Rest x) => pick (reading u L) a b *
      corr f (u a) (u b) (h*extendRest x r)) ≤
        pick (reading u L) a b * (factor J * E f) +
        (if a = b then pick (reading u L) a a * E f else 0) := by
  rw [U_mul]
  by_cases eq : a = b
  · subst b
    simp only [corrSelf,U_const,ite_true]
    have := nnPick (reading u L) a a
    have := nn f
    apply le_add_of_nonneg_left
    unfold factor
    positivity
  rw [ite_eq_right eq,add_zero]
  by_cases e : pick (reading u L) a b = 0
  · rw [e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    (corrBound hf (reads a b (pickOn _ e).symm) size (moves a b eq)) (nnPick _ a b)

theorem averagedRow (hf : Pure f) (h : Perm X) (a : G)
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X)
    (reads : ∀ i j, reading u L i = reading u L j → agree (u i) (u j) (place x h)) :
    U (fun r : Perm (Rest x) => ∑ b, pick (reading u L) a b *
      corr f (u a) (u b) (h*extendRest x r)) ≤
      factor J * E f + pick (reading u L) a a * E f := by
  rw [U_sum]
  refine (sum_le_sum (fun b _ => averagedPair hf h a b size moves reads)).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,pickTotal,one_mul]
  simp

theorem averagedField [Fintype V] [Nonempty G] (hf : Pure f) (h : Perm X)
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X)
    (reads : ∀ i j, reading u L i = reading u L j → agree (u i) (u j) (place x h)) :
    U (fun r : Perm (Rest x) => evaluate f (h*extendRest x r) (field u L)) ≤
      (factor J + (Fintype.card X:ℝ)^Fintype.card V / Fintype.card G) * E f := by
  simp only [scoreField]
  rw [U_comm]
  refine (U_mono (fun a => averagedRow hf h a size moves reads)).trans ?_
  rw [U_add,U_const,U_mulR,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (rare _ _) (nn _))

end Ten.Reload
end

/-!
## Harmonic contraction for the uniformly averaged field

Use an independent list of extra letters. This includes repetitions.
The bound is uniform even after fixing the additional list.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty G] [Fintype V] {x : I ↪ X} {f : Row J (Rest x)}
    {u : G → Perm X}

def premium (X G I V J : Type*) [Fintype X] [Fintype G] [Fintype I] [Fintype V]
    [Fintype J] :=
  factor J + (Fintype.card X:ℝ)^(Fintype.card I + Fintype.card V) / Fintype.card G

theorem U_shift {R A : Type*} [Fintype A] [Group A] [Fintype R] [Nonempty R]
    (p : A → ℝ) (v : R → A) :
    U p = U (fun a => U fun r => p (a * v r)) := by
  rw [U_comm]
  have e (r : R) : U (fun a => p (a * v r)) = U p :=
    U_equiv (Equiv.mulRight (v r)) _ _ (fun _ => rfl)
  simp only [e,U_const]

omit [Fintype I] [Fintype X] [Fintype G] [Fintype V] [Nonempty G] in
theorem fromReading (x : I ↪ X) (h : Perm X) (z : V → X) (a b : G)
    (e : reading u (Sum.elim (place x h) z) a = reading u (Sum.elim (place x h) z) b) :
    agree (u a) (u b) (place x h) :=
  fun i => congrFun e (.inl i)

theorem uniformAt (hf : Pure f)
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X) (z : V → X) :
    U (fun h => evaluate f h (field u (Sum.elim (place x h) z))) ≤
      premium X G I V J * E f := by
  rw [U_shift _ (extendRest x)]
  refine U_le fun h => ?_
  simp only [stablePlace]
  simpa only [premium,Fintype.card_sum] using
    averagedField hf h size moves (fromReading x h z)

def erased (u : G → Perm X) (V : Type*) [Fintype V] (a : I → X) : Entry J X :=
  fun y z => U fun d : V → X => field u (Sum.elim a d) y z

omit [Nonempty G] in
theorem evalErased (f : Row J (Rest x)) (h : Perm X) :
    evaluate f h (erased u V (place x h)) =
      U fun d : V → X => evaluate f h (field u (Sum.elim (place x h) d)) := by
  simp only [evaluate,erased,← U_mul,← U_sum]

theorem uniformField [Nonempty X] (hf : Pure f)
    (size : 1000*(Fintype.card I + Fintype.card J) ≤ Fintype.card X)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (u i) (u j) ≤ 55*Fintype.card X) (V : Type*)
    [Fintype V] :
    U (fun h => evaluate f h (erased u V (place x h))) ≤
      premium X G I V J * E f := by
  simp only [evalErased]
  rw [U_comm]
  exact U_le fun d => uniformAt hf size moves d

end Ten.Reload
end

#print axioms Ten.Reload.corrSelf
#print axioms Ten.Reload.corrBound
#print axioms Ten.Reload.scoreField
#print axioms Ten.Reload.rare
#print axioms Ten.Reload.averagedField
#print axioms Ten.Reload.uniformField
