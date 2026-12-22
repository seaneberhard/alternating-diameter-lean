import Reduction.ReadPlainPins
import Reduction.Pairs
import Reduction.StartColumns

/-! §4 for arbitrary permutations. Extend a union of pinned components
one letter at a time, then apply it to both choices of rows and columns.
The conjugate test compares the two hit counts in the original alphabet. -/

open Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading.Plain
open Slot

section Transport
variable {n t a k : ℕ} {S : Finset (Perms n)} {R r s : ℝ}
  {T U V W : Finset (Fin n)} {w₀ g₀ : Perms n}

def Carries (S : Finset (Perms n)) (r : ℝ) (G H : Rel n t) :=
  ∀ w ∈ ball S (3*r), ∀ P, G P → H (move w P)

lemma Carries.sub {G H : Rel n t} (c : Plain.Carries S r G H) (P) : G P → H P :=
  c 1 (one_ball _ _) P

lemma move_unmove (w : Perms n) (P : Listing n t) : move (w⁻¹) (move w P) = P :=
  funext fun _ => w.symm_apply_apply _

lemma arc_move {H D : Rel n (a+2)} {P : Listing n a} {x z : Fin n}
    (c : Plain.Carries S r H D) (hw : w₀ ∈ ball S (3*r))
    (e : arc H P x z) : arc D (move w₀ P) (w₀ x) (w₀ z) := by
  have u := c _ hw _ e
  rw [put_move,put_move] at u
  exact u

lemma permutes {w : Perms n} (h : ∀ i ∈ W, w i ∈ W) : W.image w = W :=
  eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (card_image_of_injective W w.injective).ge

lemma stable_more (p : Plain.Preserved S R T U) (s : T ⊆ V) : Plain.Preserved S R V U :=
  fun w c h => p w c (fun i hi => h i (s hi))

structure Tracks (S : Finset (Perms n)) (R : ℝ) (T : Finset (Fin n)) (w : Perms n) : Prop where
  pins : Plain.Pins w T
  keeps : ∀ X, Plain.Preserved S R T X → ∀ x ∈ X, w x ∈ X

lemma Tracks.step (p : Tracks S R T g₀) (m : w₀ ∈ ball S (2*R))
    (h : Plain.Pins w₀ T) : Tracks S R T (w₀*g₀) := by
  refine ⟨?_,fun X q x hx => q w₀ m h _ (p.keeps X q x hx)⟩
  intro x hx
  change w₀ (g₀ x) = x
  rw [p.pins _ hx,h _ hx]

def From (S : Finset (Perms n)) (R r : ℝ) (T U V : Finset (Fin n)) :=
  ∀ y ∈ V, ∃ x ∈ U, ∃ w ∈ ball S r, Tracks S R T w ∧ w x = y

lemma From.mono (h : From S R r T U V) (e : r ≤ s) : From S R s T U V := by
  intro y hy
  obtain ⟨x,hx,w,m,t,d⟩ := h y hy
  exact ⟨x,hx,w,ball_mono e m,t,d⟩

lemma From.extend (hr : 0 ≤ R) (a : U ⊆ V) (h : From S R (k*(2*R)) T U V)
    (c : ¬Plain.Preserved S R T V) :
    ∃ D : Finset (Fin n), U ⊆ D ∧ V.card < D.card ∧
      From S R ((k+1:ℕ)*(2*R)) T U D := by
  unfold Plain.Preserved at c
  push Not at c
  obtain ⟨w,m,l,y,o,u⟩ := c
  refine ⟨insert (w y) V,a.trans (subset_insert _ _),by rw [card_insert_of_notMem u];omega,?_⟩
  intro z hz
  rw [Nat.cast_succ,add_mul,one_mul,add_comm]
  rcases mem_insert.mp hz with rfl|r
  · obtain ⟨x,hx,g,b,t,d⟩ := h _ o
    exact ⟨x,hx,w*g,mem_ball_mul (by positivity) (by positivity) m b,t.step m l,
      congrArg w d⟩
  exact h.mono (le_add_of_nonneg_left (by positivity)) _ r

lemma From.close {k : ℕ} {V : Finset (Fin n)} (hr : 0 ≤ R) (c : k ≤ V.card) (e : k ≤ n) (a : U ⊆ V)
    (h : From S R (k*(2*R)) T U V) :
    ∃ D, U ⊆ D ∧ Plain.Preserved S R T D ∧ From S R ((n:ℝ)*(2*R)) T U D := by
  by_cases q : Plain.Preserved S R T V
  · exact ⟨V,a,q,h.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (by positivity))⟩
  obtain ⟨D,d,g,b⟩ := h.extend hr a q
  have z : D.card ≤ n := by simpa using card_le_univ D
  exact From.close (k:=k+1) hr (by omega) (by omega) d b
termination_by n-k

lemma From.subset (h : From S R r T U V) (a : U ⊆ W) (b : Plain.Preserved S R T W) : V ⊆ W := by
  intro y hy
  obtain ⟨x,hx,w,_,p,rfl⟩ := h _ hy
  exact p.keeps W b _ (a hx)

end Transport

namespace Closure

variable {n a M : ℕ} {S B₀ : Finset (Perms n)} {R r : ℝ}
    {T W Z U : Finset (Fin n)} {v g : Perms n}

/-- Only one letter needs to be reached at a time. From.close adds one
reachable point at each step, so the budget is n times 2R. The last
condition says this really is the least preserved superset. -/
theorem component (hR : 0 ≤ R) (hr : n*(2*R) ≤ r) (Z U : Finset (Fin n)) :
    ∃ D, U ⊆ D ∧ Plain.Preserved S R Z D ∧ From S R r Z U D ∧
      ∀ F, U ⊆ F → Plain.Preserved S R Z F → D ⊆ F := by
  have start : From S R ((0:ℕ)*(2*R)) Z U U :=
    fun x hx => ⟨x,hx,1,one_ball _ _,⟨fun _ _ => rfl,fun _ _ _ hy => hy⟩,rfl⟩
  obtain ⟨D,sub,stab,reach⟩ := start.close hR (Nat.zero_le _) (Nat.zero_le _) (Subset.refl _)
  exact ⟨D,sub,stab,reach.mono hr,fun _ h p => reach.subset h p⟩

section Columns
variable {J I Ω : Type} [Fintype J] [Fintype I]

def active (X : J → I → Ω → Prop) (w : Ω) := univ.filter (fun j => ∃ i, X j i w)

/-- L pulls column indices back to the original letters. A path may change
both the test and its column. -/
theorem column_inclusions (hR : 0 ≤ R) (hr : n*(2*R) ≤ r)
    (Z : Finset (Fin n)) (X Y : J → I → Ω → Prop) (w : Ω) (L : J → Fin n)
    (step : ∀ g ∈ ball S r, Tracks S R Z g →
      ∀ j i, X j i w → ∃ j' i', Y j' i' w ∧ g (L j) = L j') :
    ∃ D, Plain.Preserved S R Z D ∧ (active X w).image L ⊆ D ∧ D ⊆ (active Y w).image L := by
  obtain ⟨D,sub,stable,reach,_⟩ := component (S:=S) hR hr Z ((active X w).image L)
  refine ⟨D,stable,sub,?_⟩
  intro y hy
  obtain ⟨x,hx,g,hg,t,rfl⟩ := reach _ hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
  obtain ⟨j',i',h,e⟩ := step g hg t j i hi
  exact mem_image.mpr ⟨j',mem_filter.mpr ⟨mem_univ _,i',h⟩,e.symm⟩

theorem column_bounds (hR : 0 ≤ R) (hr : n*(2*R) ≤ r)
    (Z : Finset (Fin n)) (X Y : J → I → Ω → Prop) (w : Ω) (L : J → Fin n)
    (inj : Function.Injective L)
    (step : ∀ g ∈ ball S r, Tracks S R Z g →
      ∀ j i, X j i w → ∃ j' i', Y j' i' w ∧ g (L j) = L j') :
    ∃ D, Plain.Preserved S R Z D ∧ Opening.columns X w ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns Y w := by
  obtain ⟨D,p,l,u⟩ := column_inclusions hR hr Z X Y w L step
  have cnt (F : J → I → Ω → Prop) :
      Opening.columns F w = (((active F w).image L).card:ℝ) := by
    rw [card_image_of_injective _ inj]
    exact bit_sum univ (fun j => ∃ i, F j i w)
  rw [cnt, cnt]
  exact ⟨D,p,Nat.cast_le.mpr (card_le_card l),Nat.cast_le.mpr (card_le_card u)⟩
end Columns

def labels (Q : Slot.Grid (Fin n) a 2) :=
  univ.image (fun z : Fin a × Fin 2 => Q z.1 z.2)

def newPins (T : Finset (Fin n)) (Q : Slot.Grid (Fin n) a 2) (v : Perms n)
    (E : Finset (Fin n)) := T ∪ (labels Q ∪ E).image v.symm

lemma pin_bound (T : Finset (Fin n)) (Q : Slot.Grid (Fin n) a 2) (v : Perms n)
    {E : Finset (Fin n)} (he : E.card ≤ 1) :
    (newPins T Q v E).card ≤ T.card + 2*a + 1 := by
  have l : (labels Q).card ≤ a*2 := card_image_le.trans (by simp)
  have h : ((labels Q ∪ E).image v.symm).card ≤ (labels Q).card + E.card :=
    card_image_le.trans (card_union_le _ _)
  exact (card_union_le _ _).trans (by omega)

lemma conjugate_pins {Q : Slot.Grid (Fin n) a 2} {E : Finset (Fin n)}
    (p : Plain.Pins g (newPins T Q v E)) : Plain.Pins (v*g*v⁻¹) (labels Q ∪ E) := by
  intro i hi
  change v (g (v.symm i)) = i
  rw [p _ (mem_union_right _ (mem_image_of_mem _ hi)), Equiv.apply_symm_apply]

lemma conjugate_value (v g : Perms n) (x : Fin n) :
    (v*g*v⁻¹) (v x) = v (g x) := by
  change v (g (v.symm (v x))) = _
  rw [Equiv.symm_apply_apply]

section Matrices
variable {G H : Listing n a → Fin n → Fin n → Prop}

lemma transmit (hr : 0 ≤ r) (hv : v ∈ ball S r) (hg : g ∈ ball S r)
    (c : ∀ w ∈ ball S (3*r), ∀ P x y, G P x y → H (w ∘ P) (w x) (w y))
    {Q : Slot.Grid (Fin n) a 2} {E : Finset (Fin n)}
    (p : Plain.Pins g (newPins T Q v E)) (i : Slot.Pick a 2) (x y : Fin n)
    (hit : G (Slot.view i Q) x y) :
    H (Slot.view i Q) ((v*g*v⁻¹) x) ((v*g*v⁻¹) y) := by
  have len : v*g*v⁻¹ ∈ ball S (3*r) :=
    ball_mono (by linarith only : r+2*r ≤ 3*r) (Plain.conjugate_length hr hr hg hv)
  have same : (v*g*v⁻¹) ∘ Slot.view i Q = Slot.view i Q := by
    funext j
    exact conjugate_pins p _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (j,i j))))
  have h := c _ len _ _ _ hit
  rw [same] at h
  exact h

abbrev Outcome (n a : ℕ) := Slot.Grid (Fin n) a 2 × (Perms n × Sym n)

def wide (W : Finset (Fin n)) (θ : Fin M ↪ Slot.Pick a 2)
    (F : Listing n a → Fin n → Fin n → Prop)
    (j : Fin n) (i : ↥W × Fin M) (w : Outcome n a) :=
  F (Slot.view (θ i.2) w.1) (w.2.1 i.1.val) (w.2.2 j)

def narrow [NeZero n] (W : Finset (Fin n)) (θ : Fin M ↪ Slot.Pick a 2)
    (F : Listing n a → Fin n → Fin n → Prop)
    (j : ↥W) (i : Fin M) (w : Outcome n a) :=
  F (Slot.view (θ i) w.1) (w.2.2 0) (w.2.1 j.val)

/-- Before passing the seam use all columns and the translated rows of W. -/
theorem expand (hR : 0 ≤ R) (hr : n*(2*R) ≤ r) (hB : B₀ ⊆ ball S r)
    (c : ∀ g ∈ ball S (3*r), ∀ P x y, G P x y → H (g ∘ P) (g x) (g y))
    (ps : Plain.Preserved S R T W) (θ : Fin M ↪ Slot.Pick a 2) :
    ∀ w ∈ (univ ×ˢ (B₀ ×ˢ univ) : Finset (Outcome n a)), ∃ Z D : Finset (Fin n),
      Z.card ≤ T.card + 2*a + 1 ∧ T ⊆ Z ∧ Plain.Preserved S R Z D ∧
      Opening.columns (wide W θ G) w ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (wide W θ H) w := by
  rintro ⟨Q,v,σ⟩ hw
  have hv := hB (mem_product.mp (mem_product.mp hw).2).1
  let Z := newPins T Q v ∅
  refine ⟨Z,?_⟩
  suffices h : ∃ D, Plain.Preserved S R Z D ∧
      Opening.columns (wide W θ G) (Q,v,σ) ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (wide W θ H) (Q,v,σ) by
    obtain ⟨D,p,l,u⟩ := h
    exact ⟨D,pin_bound T Q v (E:=∅) (by simp),subset_union_left,p,l,u⟩
  apply column_bounds hR hr Z _ _ _ (fun j => v.symm (σ j))
    (v.symm.injective.comp σ.injective)
  intro g hg tr j i hit
  let z : ↥W := ⟨g i.1.val,tr.keeps W (stable_more ps subset_union_left) _ i.1.property⟩
  let b := σ.symm ((v*g*v⁻¹) (σ j))
  refine ⟨b,(z,i.2),?_,?_⟩
  · have h := transmit ((by positivity : 0 ≤ (n:ℝ)*(2*R)).trans hr)
      hv hg c tr.pins (θ i.2) (v i.1.val) (σ j) hit
    change H (Slot.view (θ i.2) Q) (v (g i.1.val)) (σ (σ.symm _))
    rw [Equiv.apply_symm_apply]
    rwa [conjugate_value] at h
  · unfold b
    rw [Equiv.apply_symm_apply]
    change g (v.symm (σ j)) = v.symm (v (g (v.symm (σ j))))
    rw [Equiv.symm_apply_apply]

/-- Across the seam the row is pinned and the columns are indexed by W. -/
theorem shrink [NeZero n] (hR : 0 ≤ R) (hr : n*(2*R) ≤ r) (hB : B₀ ⊆ ball S r)
    (c : ∀ g ∈ ball S (3*r), ∀ P x y, G P x y → H (g ∘ P) (g x) (g y))
    (ps : Plain.Preserved S R T W) (θ : Fin M ↪ Slot.Pick a 2) :
    ∀ w ∈ (univ ×ˢ (B₀ ×ˢ univ) : Finset (Outcome n a)), ∃ Z D : Finset (Fin n),
      Z.card ≤ T.card + 2*a + 1 ∧ T ⊆ Z ∧ Plain.Preserved S R Z D ∧
      Opening.columns (narrow W θ G) w ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (narrow W θ H) w := by
  rintro ⟨Q,v,σ⟩ hw
  have hv := hB (mem_product.mp (mem_product.mp hw).2).1
  let Z := newPins T Q v {σ 0}
  refine ⟨Z,?_⟩
  suffices h : ∃ D, Plain.Preserved S R Z D ∧
      Opening.columns (narrow W θ G) (Q,v,σ) ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (narrow W θ H) (Q,v,σ) by
    obtain ⟨D,p,l,u⟩ := h
    exact ⟨D,pin_bound T Q v (E:={σ 0}) (by simp),subset_union_left,p,l,u⟩
  apply column_bounds hR hr Z _ _ _ (fun j : ↥W => j.val) Subtype.val_injective
  intro g hg tr j i hit
  let z : ↥W := ⟨g j.val,tr.keeps W (stable_more ps subset_union_left) _ j.property⟩
  refine ⟨z,i,?_,rfl⟩
  have h := transmit ((by positivity : 0 ≤ (n:ℝ)*(2*R)).trans hr)
    hv hg c tr.pins (θ i) (σ 0) (v j.val) hit
  have fixrow : (v*g*v⁻¹) (σ 0) = σ 0 :=
    conjugate_pins tr.pins _ (mem_union_right _ (mem_singleton_self _))
  rwa [fixrow,conjugate_value] at h
end Matrices

section LastTest
variable {G H : Rel n (a+2)} {P : Listing n a} {x y : Fin n}

/-- The last test only needs one direction of transfer. No Window
assumption or comparison between two auxiliary layers is required. -/
theorem compare_hits (hr : 0 ≤ r) (hR : 0 ≤ R) (hrr : 2*R ≤ r)
    (c : Plain.Carries S r G H) (ps : Plain.Preserved S R T W)
    (e : Plain.Edge S R (T ∪ univ.image P) x y) (hv : v ∈ ball S r) :
    Slot.Pair.hits G W x P v ≤ Slot.Pair.hits H W y P v := by
  obtain ⟨g,hg,pin,hxy⟩ := e
  have same := Plain.permutes (ps g hg (fun i hi => pin i (mem_union_left _ hi)))
  unfold Slot.Pair.hits
  nth_rw 2 [← same]
  rw [sum_image g.injective.injOn]
  apply sum_le_sum
  intro z _
  apply bit_mono
  have len : v*g*v⁻¹ ∈ ball S (3*r) :=
    ball_mono (by linarith only [hrr] : 2*R+2*r ≤ 3*r)
      (Plain.conjugate_length (by positivity) hr hg hv)
  have fixedP : move (v*g*v⁻¹) (move v P) = move v P := by
    funext i
    exact (conjugate_value _ _ _).trans (congrArg v (pin _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ i)))))
  intro h
  have a₀ := Plain.arc_move c len h
  rwa [fixedP, conjugate_value, conjugate_value, hxy] at a₀

theorem product_nonpos (hr : 0 ≤ r) (hR : 0 ≤ R) (hrr : 2*R ≤ r)
    (c : Plain.Carries S r G H) (ps : Plain.Preserved S R T W)
    (e : Plain.Edge S R (T ∪ univ.image P) x y) (hv : v ∈ ball S r) :
    Slot.Pair.hits G W x P v * (1 - Slot.Pair.hits H W y P v) ≤ 0 := by
  by_cases hit : ∃ z ∈ W, arc G (move v P) (v x) (v z)
  · obtain ⟨z,hz,h⟩ := hit
    have one : 1 ≤ Slot.Pair.hits G W x P v :=
      (bit_yes h).ge.trans (single_le_sum
        (f:=fun i => Slot.Pair.flag G P x i v) (fun i _ => Slot.Pair.flag_pos _ _ _ _ _) hz)
    exact mul_nonpos_of_nonneg_of_nonpos (Slot.Pair.hits_pos _ _ _ _ _)
      (sub_nonpos.mpr (one.trans (compare_hits hr hR hrr c ps e hv)))
  push Not at hit
  have zero : Slot.Pair.hits G W x P v = 0 :=
    sum_eq_zero fun i hi => bit_no (hit i hi)
  rw [zero,zero_mul]
end LastTest

#print axioms component
#print axioms expand
#print axioms shrink
#print axioms product_nonpos

end Closure
end Babai.Alt.Reading.Plain
end

