import Ten.RowMoves
import Ten.PowerGrowth
import Mathlib.Logic.Equiv.Fintype
import Ten.Exposure
import Ten.GoodPrefixes

/-!
# Testing with a bounded function of prescribed images

Repeated letters cost no extra dimensions. Only the number of
distinct letters on which the test depends enters the bound.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable {k : ℕ} (w : Perm X → ℝ) (x : Fin k ↪ X)

def selectMove (y : Fin k ↪ X) : Perm X :=
  (Perm.exists_extending_pair x y x.injective y.injective).choose

omit [Fintype X] in
theorem selectAt (y : Fin k ↪ X) (i : Fin k) : selectMove x y (x i) = y i :=
  (Perm.exists_extending_pair x y x.injective y.injective).choose_spec _

theorem weightedColumn (f : Perm X → ℝ)
    (fixed : ∀ g h : Perm X, (∀ i, g (x i) = h (x i)) → f g = f h) :
    ∑ g, w g * f g = ∑ y, Twist.matrix (Fin k) w id y x * f (selectMove x y) := by
  simp only [Twist.matrix, Matrix.of_apply,id_eq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single (act g x)]
  · rw [ite_eq_left (show ∀ i, act g x i = g (x i) from fun _ => rfl)]
    exact congrArg (w g * ·) (fixed g _ (fun i => (selectAt x (act g x) i).symm))
  · intro y _ hy
    rw [ite_eq_right (fun h : ∀ a, y a = g (x a) => hy (Function.Embedding.ext h)),zero_mul]
  · simp

def HS (w : Perm X → ℝ) (k : ℕ) :=
  ∑ y, ∑ x, (Twist.matrix (Fin k) w id y x)^2

theorem testColumn (f : Perm X → ℝ)
    (fixed : ∀ g h : Perm X, (∀ i, g (x i) = h (x i)) → f g = f h)
    (bounded : ∀ g, |f g| ≤ 1) :
    (∑ g, w g * f g)^2 ≤ HS w k * (Fintype.card X:ℝ)^k := by
  rw [weightedColumn w x f fixed]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have u : Fintype.card (Fin k ↪ X) ≤ Fintype.card X^k := by
    have a := Fintype.card_le_of_injective (fun y : Fin k ↪ X => (y : Fin k → X))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    simpa [Fintype.card_fun] using a
  refine mul_le_mul (sum_le_sum fun y _ => single_le_sum
    (f:=fun z => (Twist.matrix (Fin k) w id y z)^2)
    (fun _ _ => sq_nonneg _) (mem_univ x)) ?_ (by positivity) ?_
  · have a := cap (fun y => f (selectMove x y)) (fun _ => bounded _)
    simpa only [E,one_pow,mul_one] using a.trans
      (show _ * (1:ℝ)^2 ≤ (Fintype.card X:ℝ)^k by simpa using (show
        (Fintype.card (Fin k ↪ X):ℝ) ≤ (Fintype.card X:ℝ)^k by exact_mod_cast u))
  · unfold HS
    positivity

end Ten.Reload
end

/-!
## A signed mass with small tuple entries controls all small tests
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype G]

variable {w : Perm X → ℝ} {D : ℕ} {a : ℝ}

def Thin (w : Perm X → ℝ) (D : ℕ) (a : ℝ) : Prop :=
  ∀ k ≤ D, HS w k ≤ a

theorem testFew [Nonempty X] (thin : Thin w D a) (f : Perm X → ℝ)
    (T : Finset X) (small : T.card ≤ D)
    (fixed : ∀ g h : Perm X, (∀ i ∈ T, g i = h i) → f g = f h)
    (bounded : ∀ g, |f g| ≤ 1) :
    (∑ g, w g*f g)^2 ≤ a * (Fintype.card X:ℝ)^D := by
  let e := T.equivFin.symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  have kept (g h : Perm X) (eq : ∀ i, g (x i) = h (x i)) : f g = f h := by
    apply fixed
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have ha : x j = i := congrArg Subtype.val hj
    rw [← ha,eq]
  apply (testColumn w x f kept bounded).trans
  have hp : 0 ≤ HS w T.card := by unfold HS; positivity
  exact mul_le_mul (thin T.card small)
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=X) : 1 ≤ (Fintype.card X:ℝ))
      small) (by positivity) (hp.trans (thin _ small))

end Ten.Reload
end

/-!
## Symmetric statistics for a resampling field

Push the relabelling inside the field before exposure. Averages
over the unused letters are invariant under this relabelling.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V M : Type*} [Fintype I] [Fintype M] [Fintype J] [Fintype X] [Fintype G]

variable (u : G → Perm X) (w : Perm X → ℝ) (y z : J → X)

def statistic (L : M → X) :=
  ∑ h, w h * field u (h ∘ L) (h ∘ y) (h ∘ z)

omit [Fintype M] in
theorem statisticSymm : SymmList (statistic (M:=M) u w y z) := by
  intro L e
  unfold statistic
  refine sum_congr rfl fun h _ => ?_
  exact congrArg (w h * ·) (congrFun (congrFun
    (fieldReindex (J:=J) u (h ∘ L) e) (h ∘ y)) (h ∘ z))

theorem changeFree (h : Perm X) (f : (M → X) → ℝ) :
    U (fun x => f (h ∘ x)) = U f :=
  U_equiv ((Equiv.refl M).arrowCongr h) _ _ (fun _ => rfl)

def localTest (S : Finset M) (x d : M → X) (h : Perm X) :=
  field u (splice S (h ∘ x) d) (h ∘ y) (h ∘ z)

theorem statisticExposed (S : Finset M) (x : M → X) :
    expose S (statistic u w y z) x =
      U fun d => ∑ h, w h * localTest u y z S x d h := by
  simp only [expose,statistic,U_sum,U_mul]
  refine sum_congr rfl fun h _ => congrArg (w h * ·) ?_
  rw [← changeFree h (fun d => localTest u y z S x d h)]
  have e (d : M → X) : h ∘ splice S x d = splice S (h ∘ x) (h ∘ d) := by
    funext i
    by_cases hi : i ∈ S <;> simp [splice,hi]
  simp only [e,localTest]

variable (V : Type*) [Fintype V]

omit [Fintype I] in
theorem statisticErased (x : I → X) :
    U (fun d : V → X => statistic u w y z (Sum.elim x d)) =
      tail u V w x y z := by
  simp only [statistic,tail,erased,U_sum,U_mul]
  refine sum_congr rfl fun h _ => congrArg (w h * ·) ?_
  rw [← changeFree h (fun d => field u (Sum.elim (h ∘ x) d) (h ∘ y) (h ∘ z))]
  have e (d : V → X) : h ∘ Sum.elim x d = Sum.elim (h ∘ x) (h ∘ d) := by
    funext i
    cases i <;> rfl
  simp only [e]

end Ten.Reload
end

/-!
## Exposing a small set of slots costs at most two suffixes
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V M : Type*} [Fintype I] [Fintype M] [Fintype J] [Fintype X] [Fintype G]

variable (u : G → Perm X) (y z : J → X) (S : Finset M) (x d : M → X)

def seen := S.image x ∪ univ.image y ∪ univ.image z

omit [Fintype M] [Fintype X] in
theorem seenSize : (seen y z S x).card ≤ S.card + 2*Fintype.card J := by
  have a : (S.image x ∪ univ.image y).card ≤ S.card + Fintype.card J :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le (by simpa using
      (card_image_le (f:=y) (s:=univ))))
  rw [seen,two_mul,← add_assoc]
  exact (card_union_le _ _).trans (Nat.add_le_add a
    (by simpa using (card_image_le (f:=z) (s:=univ))))

omit [Fintype M] [Fintype X] in
theorem localTestFixed (g h : Perm X) (eq : ∀ i ∈ seen y z S x, g i = h i) :
    localTest u y z S x d g = localTest u y z S x d h := by
  have ey : g ∘ y = h ∘ y := funext fun j => eq (y j) (by simp [seen])
  have ez : g ∘ z = h ∘ z := funext fun j => eq (z j) (by simp [seen])
  have ex : splice S (g ∘ x) d = splice S (h ∘ x) d := by
    funext i
    by_cases hi : i ∈ S
    · simp only [splice,hi,ite_true,Function.comp_apply]
      exact eq (x i) (mem_union_left _ (mem_union_left _ (mem_image_of_mem x hi)))
    · simp [splice,hi]
  rw [localTest,ey,ez,ex,localTest]

theorem exposureBound [Nonempty X] [Nonempty G] {w : Perm X → ℝ}
    {D : ℕ} {a : ℝ} (thin : Thin w D a) (small : S.card + 2*Fintype.card J ≤ D) :
    exposure (statistic u w y z) S ≤ a * (Fintype.card X:ℝ)^D := by
  apply U_le
  intro X₀
  rw [statisticExposed]
  apply (U_cs _).trans
  refine U_le fun v => testFew thin _ (seen y z S X₀)
    ((seenSize y z S X₀).trans small) (localTestFixed _ _ _ _ _ _) ?_
  intro g
  rw [localTest,abs_of_nonneg (fieldNN _ _ _ _)]
  apply fieldOne

end Ten.Reload
end

/-!
## Averaged error for all suffix entries after erasure
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X G V M : Type*} [Fintype I] [Fintype M] [Fintype J] [Fintype X] [Fintype G]

variable [Nonempty X] [Nonempty G]
    (u : G → Perm X) (w : Perm X → ℝ) (y z : J → X)

omit [Fintype M] [Nonempty X] in
theorem statisticBound (L : M → X) :
    (statistic u w y z L)^2 ≤ (∑ h, |w h|)^2 := by
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) _
  refine sum_le_sum fun h _ => ?_
  rw [abs_mul,abs_of_nonneg (fieldNN _ _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (fieldOne _ _ _ _)

def allowance (i n d D : ℕ) (a B : ℝ) :=
  ((i:ℝ)+1)*((n:ℝ)^d*(a*(n:ℝ)^D))+(1/2:ℝ)^d*B^2

theorem tailError (I V : Type*) [Fintype I] [Fintype V]
    (half : Fintype.card I ≤ Fintype.card V)
    (size : Fintype.card I + Fintype.card V ≤ Fintype.card X)
    {d D : ℕ} {a B : ℝ} (ha : 0 ≤ a) (thin : Thin w D a)
    (tv : ∑ h, |w h| ≤ B) (early : d + 2*Fintype.card J ≤ D) :
    U (fun x : I → X => (tail u V w x y z)^2) ≤
      allowance (Fintype.card I) (Fintype.card X) d D a B := by
  have e := deletionSum (statisticSymm u w y z) half size
    (show 0 ≤ a * (Fintype.card X:ℝ)^D by positivity)
    (fun s (h : s.card < d) => exposureBound u y z s thin (by omega))
    (fun x => (statisticBound u w y z x).trans
      (pow_le_pow_left₀ (by positivity) tv 2))
  simpa only [statisticErased,allowance] using e

end Ten.Reload
end

#print axioms Ten.Reload.weightedColumn
#print axioms Ten.Reload.testColumn
#print axioms Ten.Reload.testFew
#print axioms Ten.Reload.statisticSymm
#print axioms Ten.Reload.statisticExposed
#print axioms Ten.Reload.statisticErased
#print axioms Ten.Reload.seenSize
#print axioms Ten.Reload.localTestFixed
#print axioms Ten.Reload.exposureBound
#print axioms Ten.Reload.statisticBound
#print axioms Ten.Reload.tailError
