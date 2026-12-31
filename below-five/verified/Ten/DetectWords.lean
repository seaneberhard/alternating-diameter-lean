import Ten.OrbitEnergy

/-!
# The support condition needed by the commutation argument
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

def depth (n : ℕ) := ⌈64*log (n:ℝ)⌉₊
def space (n : ℕ) := 4*n+2*(n*depth n)
def moves (T : Walk.Cost (A n)) := ∀ g : A n, g ≠ 1 → T.len g ≤ 4*space n →
    n ≤ 8*g.val.support.card

theorem miss (ne : x*y ≠ y*x) : 1 ≤ (misses x y).card := by
  by_contra! h
  have e := card_eq_zero.mp (show (misses x y).card = 0 by omega)
  apply ne
  apply Subtype.ext
  apply Equiv.ext
  intro z
  by_contra f
  have m : z ∈ misses x y := mem_filter.mpr ⟨mem_univ _,f⟩
  simp [e] at m

theorem manyMiss (m : moves T) (a : T.len x ≤ space n) (b : T.len y ≤ space n)
    (ne : x*y ≠ y*x) : (n:ℝ)/8 ≤ (misses x y).card := by
  let g := (y*x)⁻¹*(x*y)
  have small : T.len g ≤ 4*space n := by
    have h := T.mul (y*x)⁻¹ (x*y)
    rw [T.symm] at h
    unfold g
    have l := T.mul y x
    have u := T.mul x y
    omega
  have eq : g.val.support = misses x y := by
    ext z
    rw [Perm.mem_support,misses,mem_filter,and_iff_right (mem_univ _)]
    change (y*x).val.symm ((x*y).val z) ≠ z ↔ _
    rw [ne_eq,Equiv.symm_apply_eq]
    rfl
  have t := m g (fun e => ne (inv_mul_eq_one.mp e).symm) small
  rw [eq] at t
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm]
  exact_mod_cast t

theorem lengthBound {x₀ y₀ : ℕ → A n} (h : ∀ i j, i < j → j < d → x₀ i * y₀ j = y₀ j * x₀ i)
    {M : ℝ} (l : ∀ i < d, M ≤ (misses (x₀ i) (y₀ i)).card) :
    (d:ℝ)*M ≤ 8*n*log (n:ℝ) := by
  have e := sum_le_sum (s:=range d) (fun i hi => l i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul] at e
  exact e.trans (triangular x₀ y₀ h)

theorem depthBound (hn : 1 ≤ n) (m : moves T)
    (X Y : ℕ → A n) (h : ∀ i j, i < j → j < d → X i*Y j = Y j*X i)
    (lim : ∀ i < d, T.len (X i) ≤ space n ∧ T.len (Y i) ≤ space n ∧
      X i*Y i ≠ Y i*X i) : d ≤ depth n := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have e := lengthBound h (fun i hi =>
    manyMiss m (lim i hi).1 (lim i hi).2.1 (lim i hi).2.2)
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  apply le_of_mul_le_mul_left _ pos
  linarith only [e]

theorem signalCost (T : Walk.Cost (A n)) (x g : A n) :
    T.len (signal x g) ≤ T.len x+2*T.len g := by
  have e := T.mul (g*x) g⁻¹
  rw [T.symm] at e
  unfold signal
  have := T.mul g x
  omega

end Ten.LocalBreak
end

/-!
## Logarithmic length suffices to break commutation
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

theorem cheapConjugate (hn : 5 ≤ n) (gen : spans T) (m : moves T)
    (hx : x ≠ 1) (hy : y ≠ 1) (a : T.len x ≤ 2*n) (b : T.len y ≤ 2*n) :
    ∃ g, T.len g ≤ depth n ∧ x * signal y g ≠ signal y g * x := by
  obtain ⟨d,u,v,⟨g,c,ne⟩,cross,test⟩ := shortest hn gen hx hy
  have e := lengthBound cross (M:=1) (fun i hi =>
    show (1:ℝ) ≤ (misses (signal x (u i)⁻¹) (signal y (v i))).card from
      Nat.one_le_cast.mpr (miss (test i hi).2.2))
  have finite : d ≤ n*depth n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    have up : 64*log (n:ℝ) ≤ depth n := Nat.le_ceil _
    have t := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg n)
    linarith only [e,t,Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨g,c.trans (depthBound (by omega) m _ _ cross ?_),ne⟩
  intro i hi
  obtain ⟨p,q,t⟩ := test i hi
  have v₁ := signalCost T x (u i)⁻¹
  rw [T.symm] at v₁
  have v₂ := signalCost T y (v i)
  unfold space
  exact ⟨by omega,by omega,t⟩

end Ten.LocalBreak
end

/-!
## Detecting a nonidentity element by a short list of conjugates
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

theorem detector (hn : 5 ≤ n) (gen : spans T) (m : moves T)
    (hx : x ≠ 1) (a : T.len x ≤ n) (r : depth n ≤ n) :
    ∃ f : ℕ → A n, (∀ i, T.len (f i) ≤ depth n) ∧
      ∀ y, T.len y ≤ 2*n → (∀ i < depth n, signal x (f i)*y = y*signal x (f i)) → y=1 := by
  by_contra! e
  have run (j : ℕ) (hj : j ≤ depth n+1) : ∃ f Y : ℕ → A n,
      (∀ i, T.len (f i) ≤ depth n) ∧
      (∀ i < j, T.len (Y i) ≤ 2*n ∧ signal x (f i)*Y i ≠ Y i*signal x (f i)) ∧
      ∀ i l, i < l → l < j → signal x (f i)*Y l = Y l*signal x (f i) := by
    induction j with
    | zero => exact ⟨fun _ => 1,fun _ => 1,fun _ => by rw [T.unit];omega,
        fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ j ih =>
      obtain ⟨f,Y,hf,hY,c⟩ := ih (by omega)
      obtain ⟨y,hy,all,ne⟩ := e f hf
      obtain ⟨b,hb,test⟩ := cheapConjugate hn gen m ne hx hy (by omega)
      refine ⟨Function.update f j b,Function.update Y j y,?_,?_,?_⟩
      · intro i
        by_cases q : i = j
        · subst i; simpa using hb
        simpa [q] using hf i
      · intro i hi
        by_cases q : i = j
        · subst i; simpa using And.intro hy test.symm
        simpa [q] using hY i (by omega)
      intro i l il lj
      have u : i ≠ j := by omega
      by_cases q : l = j
      · subst l; simpa [u] using all i (by omega)
      simpa [q,u] using c i l il (by omega)
  obtain ⟨f,Y,hf,hY,cross⟩ := run _ le_rfl
  have no := depthBound (by omega : 1 ≤ n) m (fun i => signal x (f i)) Y cross
    (fun i hi => by
      obtain ⟨p,q⟩ := hY i hi
      have s := signalCost T x (f i)
      have t := hf i
      unfold space
      exact ⟨by omega,by omega,q⟩)
  omega

end Ten.LocalBreak
end

/-!
## Encoding short words by a bounded list of conjugates
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

def ringSet (T : Walk.Cost (A n)) (R : ℕ) : Set (A n) := {g | T.len g ≤ R}

def tests (T : Walk.Cost (A n)) (B : ℕ) : Set (A n) :=
  {g | g ≠ 1 ∧ T.len g ≤ B}

def orbitSet (T : Walk.Cost (A n)) (R : ℕ) (x : A n) :=
  univ.image (fun u => Walk.conj (ringSet T (2*R)) u x)

theorem equivComm (x u v : A n) :
    u⁻¹*x*u = v⁻¹*x*v ↔ x*(u*v⁻¹) = u*v⁻¹*x := by
  have it : Function.Injective (fun z : A n => u*z*v⁻¹) :=
    fun _ _ h => mul_left_cancel (mul_right_cancel h)
  rw [← it.eq_iff]
  simp only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left]

theorem encoded {u v : ringSet T R} :
    Walk.conj (ringSet T R) u x = Walk.conj (ringSet T R) v x ↔
      x*(u.val*v.val⁻¹) = u.val*v.val⁻¹*x := by
  change u.val⁻¹*x*(u.val⁻¹)⁻¹ = v.val⁻¹*x*(v.val⁻¹)⁻¹ ↔ _
  rw [inv_inv,inv_inv,equivComm]

theorem coded_mem (x : A n) (u : ringSet T R) (h : T.len g ≤ R) :
    u.val⁻¹*signal x g*u.val ∈ orbitSet T R x := by
  have a : T.len (g⁻¹*u.val) ≤ 2*R := by
    have p := T.mul g⁻¹ u.val
    rw [T.symm] at p
    have q : T.len u.val ≤ R := u.property
    omega
  refine mem_image.mpr ⟨⟨g⁻¹*u.val,a⟩,mem_univ _,?_⟩
  change (g⁻¹*u.val)⁻¹*x*((g⁻¹*u.val)⁻¹)⁻¹ = _
  unfold signal
  group

theorem orbitCount (hn : 5 ≤ n) (gen : spans T) (m : moves T)
    (hx : x ≠ 1) (a : T.len x ≤ n) (h : depth n ≤ R) (r : R ≤ n) :
    Fintype.card (ringSet T R) ≤ (orbitSet T R x).card ^ depth n := by
  obtain ⟨f,c,test⟩ := detector hn gen m hx a (h.trans r)
  let code (u : ringSet T R) (i : Fin (depth n)) : orbitSet T R x :=
    ⟨_,coded_mem x u ((c i).trans h)⟩
  have inj : Function.Injective code := by
    intro u v e
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply test
    · have l := T.mul u.val v.val⁻¹
      rw [T.symm] at l
      have p : T.len u.val ≤ R := u.property
      have q : T.len v.val ≤ R := v.property
      omega
    intro i hi
    apply (equivComm _ _ _).mp
    exact congrArg Subtype.val (congrFun e ⟨i,hi⟩)
  have z := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at z

end Ten.LocalBreak
end

/-!
## Bounding the triangular parameter for the simultaneous walk
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

theorem sparseDepth (hn : 1 ≤ n) (m : moves T)
    (X Y : ℕ → A n) (J : Finset ℕ)
    (size : ∀ i ∈ J, T.len (X i) ≤ space n ∧ T.len (Y i) ≤ space n)
    (diag : ∀ i ∈ J, X i * Y i ≠ Y i * X i)
    (up : ∀ i ∈ J, ∀ j ∈ J, i < j → X i * Y j = Y j * X i) :
    J.card ≤ depth n := by
  let e := J.orderEmbOfFin rfl
  let f (i : ℕ) := if h : i < J.card then e ⟨i,h⟩ else 0
  have fe (i : ℕ) (h : i < J.card) : f i = e ⟨i,h⟩ := dite_eq_left h
  have mem (i : ℕ) (h : i < J.card) : f i ∈ J := by
    rw [fe i h]
    exact J.orderEmbOfFin_mem rfl _
  refine depthBound hn m (X ∘ f) (Y ∘ f) ?_ ?_
  · intro i j ij bound
    have small := ij.trans bound
    refine up _ (mem _ small) _ (mem _ bound) ?_
    rw [fe i small,fe j bound]
    exact e.strictMono (show (⟨i,small⟩ : Fin J.card) < ⟨j,bound⟩ from ij)
  · intro i hi
    obtain ⟨a,b⟩ := size _ (mem i hi)
    exact ⟨a,b,diag _ (mem _ hi)⟩

theorem walkDepth (hn : 1 ≤ n) (m : moves T) (r : R ≤ n) (b : B ≤ n) :
    Walk.Triangular (fun (x : tests T B) a => Walk.conj (ringSet T (2*R)) a x.val) (depth n) := by
  intro J x u v diag off
  apply sparseDepth hn m (fun i => (u i).val*(v i).val⁻¹) (fun i => (x i).val) J
  · intro i _
    have a : T.len (u i).val ≤ 2*R := (u i).property
    have c : T.len (v i).val ≤ 2*R := (v i).property
    have z := T.mul (u i).val (v i).val⁻¹
    rw [T.symm] at z
    have d := (x i).property.2
    unfold space
    exact ⟨by omega,by omega⟩
  · exact fun i h => Ne.symm (mt encoded.mpr (diag i h))
  · exact fun i h j l ij => (encoded.mp (off i h j l ij)).symm

end Ten.LocalBreak
end

#print axioms Ten.LocalBreak.miss
#print axioms Ten.LocalBreak.manyMiss
#print axioms Ten.LocalBreak.lengthBound
#print axioms Ten.LocalBreak.depthBound
#print axioms Ten.LocalBreak.signalCost
#print axioms Ten.LocalBreak.cheapConjugate
#print axioms Ten.LocalBreak.detector
#print axioms Ten.LocalBreak.equivComm
#print axioms Ten.LocalBreak.encoded
#print axioms Ten.LocalBreak.coded_mem
#print axioms Ten.LocalBreak.orbitCount
#print axioms Ten.LocalBreak.sparseDepth
#print axioms Ten.LocalBreak.walkDepth
