import Reduction.SmallDegrees
import Reduction.StartColumns

/-! §4. Close all minus columns under the short words fixing the old pins
and the inverse images of the two-column array. The budget charges the
array only once, irrespective of the number of selections. -/

open Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading.Closure
open Slot Slot.Build

variable {n a M : ℕ} {S B₀ : Finset (A n)} {R r : ℝ}
    {T W Z U : Finset (Fin n)} {v g : A n}

/-- Only one letter needs to be reached at a time. From.close adds one
reachable point at each step, so the budget is n times 2R. The last
condition says this really is the least preserved superset. -/
theorem component (hR : 0 ≤ R) (hr : n*(2*R) ≤ r) (Z U : Finset (Fin n)) :
    ∃ D, U ⊆ D ∧ Preserved S R Z D ∧ From S R r Z U D ∧
      ∀ F, U ⊆ F → Preserved S R Z F → D ⊆ F := by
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
      ∀ j i, X j i w → ∃ j' i', Y j' i' w ∧ g.val (L j) = L j') :
    ∃ D, Preserved S R Z D ∧ (active X w).image L ⊆ D ∧ D ⊆ (active Y w).image L := by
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
      ∀ j i, X j i w → ∃ j' i', Y j' i' w ∧ g.val (L j) = L j') :
    ∃ D, Preserved S R Z D ∧ Opening.columns X w ≤ (D.card:ℝ) ∧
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

def newPins (T : Finset (Fin n)) (Q : Slot.Grid (Fin n) a 2) (v : A n)
    (E : Finset (Fin n)) := T ∪ (labels Q ∪ E).image v.val.symm

lemma pin_bound (T : Finset (Fin n)) (Q : Slot.Grid (Fin n) a 2) (v : A n)
    {E : Finset (Fin n)} (he : E.card ≤ 1) :
    (newPins T Q v E).card ≤ T.card + 2*a + 1 := by
  have l : (labels Q).card ≤ a*2 := card_image_le.trans (by simp)
  have h : ((labels Q ∪ E).image v.val.symm).card ≤ (labels Q).card + E.card :=
    card_image_le.trans (card_union_le _ _)
  exact (card_union_le _ _).trans (by omega)

lemma conjugate_pins {Q : Slot.Grid (Fin n) a 2} {E : Finset (Fin n)}
    (p : Pins g (newPins T Q v E)) : Pins (v*g*v⁻¹) (labels Q ∪ E) := by
  intro i hi
  change v.val (g.val (v.val.symm i)) = i
  rw [p _ (mem_union_right _ (mem_image_of_mem _ hi)), Equiv.apply_symm_apply]

lemma conjugate_value (v g : A n) (x : Fin n) :
    (v*g*v⁻¹).val (v.val x) = v.val (g.val x) := by
  change v.val (g.val (v.val.symm (v.val x))) = _
  rw [Equiv.symm_apply_apply]

section Matrices
variable {G H : Listing n a → Fin n → Fin n → Prop}

lemma transmit (hr : 0 ≤ r) (hv : v ∈ ball S r) (hg : g ∈ ball S r)
    (c : ∀ w ∈ ball S (3*r), ∀ P x y, G P x y → H (w.val ∘ P) (w.val x) (w.val y))
    {Q : Slot.Grid (Fin n) a 2} {E : Finset (Fin n)}
    (p : Pins g (newPins T Q v E)) (i : Slot.Pick a 2) (x y : Fin n)
    (hit : G (Slot.view i Q) x y) :
    H (Slot.view i Q) ((v*g*v⁻¹).val x) ((v*g*v⁻¹).val y) := by
  have len : v*g*v⁻¹ ∈ ball S (3*r) :=
    ball_mono (by linarith only : r+2*r ≤ 3*r) (conjugate_length hr hr hg hv)
  have same : (v*g*v⁻¹).val ∘ Slot.view i Q = Slot.view i Q := by
    funext j
    exact conjugate_pins p _ (mem_union_left _ (mem_image_of_mem _ (mem_univ (j,i j))))
  have h := c _ len _ _ _ hit
  rw [same] at h
  exact h

abbrev Outcome (n a : ℕ) := Slot.Grid (Fin n) a 2 × (A n × Sym n)

def wide (W : Finset (Fin n)) (θ : Fin M ↪ Slot.Pick a 2)
    (F : Listing n a → Fin n → Fin n → Prop)
    (j : Fin n) (i : ↥W × Fin M) (w : Outcome n a) :=
  F (Slot.view (θ i.2) w.1) (w.2.1.val i.1.val) (w.2.2 j)

def narrow [NeZero n] (W : Finset (Fin n)) (θ : Fin M ↪ Slot.Pick a 2)
    (F : Listing n a → Fin n → Fin n → Prop)
    (j : ↥W) (i : Fin M) (w : Outcome n a) :=
  F (Slot.view (θ i) w.1) (w.2.2 0) (w.2.1.val j.val)

/-- Before passing the seam use all columns and the translated rows of W. -/
theorem expand (hR : 0 ≤ R) (hr : n*(2*R) ≤ r) (hB : B₀ ⊆ ball S r)
    (c : ∀ g ∈ ball S (3*r), ∀ P x y, G P x y → H (g.val ∘ P) (g.val x) (g.val y))
    (ps : Preserved S R T W) (θ : Fin M ↪ Slot.Pick a 2) :
    ∀ w ∈ (univ ×ˢ (B₀ ×ˢ univ) : Finset (Outcome n a)), ∃ Z D : Finset (Fin n),
      Z.card ≤ T.card + 2*a + 1 ∧ T ⊆ Z ∧ Preserved S R Z D ∧
      Opening.columns (wide W θ G) w ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (wide W θ H) w := by
  rintro ⟨Q,v,σ⟩ hw
  have hv := hB (mem_product.mp (mem_product.mp hw).2).1
  let Z := newPins T Q v ∅
  refine ⟨Z,?_⟩
  suffices h : ∃ D, Preserved S R Z D ∧
      Opening.columns (wide W θ G) (Q,v,σ) ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (wide W θ H) (Q,v,σ) by
    obtain ⟨D,p,l,u⟩ := h
    exact ⟨D,pin_bound T Q v (E:=∅) (by simp),subset_union_left,p,l,u⟩
  apply column_bounds hR hr Z _ _ _ (fun j => v.val.symm (σ j))
    (v.val.symm.injective.comp σ.injective)
  intro g hg tr j i hit
  let z : ↥W := ⟨g.val i.1.val,tr.keeps W (stable_more ps subset_union_left) _ i.1.property⟩
  let b := σ.symm ((v*g*v⁻¹).val (σ j))
  refine ⟨b,(z,i.2),?_,?_⟩
  · have h := transmit ((by positivity : 0 ≤ (n:ℝ)*(2*R)).trans hr)
      hv hg c tr.pins (θ i.2) (v.val i.1.val) (σ j) hit
    change H (Slot.view (θ i.2) Q) (v.val (g.val i.1.val)) (σ (σ.symm _))
    rw [Equiv.apply_symm_apply]
    rwa [conjugate_value] at h
  · unfold b
    rw [Equiv.apply_symm_apply]
    change g.val (v.val.symm (σ j)) = v.val.symm (v.val (g.val (v.val.symm (σ j))))
    rw [Equiv.symm_apply_apply]

/-- Across the seam the row is pinned and the columns are indexed by W. -/
theorem shrink [NeZero n] (hR : 0 ≤ R) (hr : n*(2*R) ≤ r) (hB : B₀ ⊆ ball S r)
    (c : ∀ g ∈ ball S (3*r), ∀ P x y, G P x y → H (g.val ∘ P) (g.val x) (g.val y))
    (ps : Preserved S R T W) (θ : Fin M ↪ Slot.Pick a 2) :
    ∀ w ∈ (univ ×ˢ (B₀ ×ˢ univ) : Finset (Outcome n a)), ∃ Z D : Finset (Fin n),
      Z.card ≤ T.card + 2*a + 1 ∧ T ⊆ Z ∧ Preserved S R Z D ∧
      Opening.columns (narrow W θ G) w ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (narrow W θ H) w := by
  rintro ⟨Q,v,σ⟩ hw
  have hv := hB (mem_product.mp (mem_product.mp hw).2).1
  let Z := newPins T Q v {σ 0}
  refine ⟨Z,?_⟩
  suffices h : ∃ D, Preserved S R Z D ∧
      Opening.columns (narrow W θ G) (Q,v,σ) ≤ (D.card:ℝ) ∧
      (D.card:ℝ) ≤ Opening.columns (narrow W θ H) (Q,v,σ) by
    obtain ⟨D,p,l,u⟩ := h
    exact ⟨D,pin_bound T Q v (E:={σ 0}) (by simp),subset_union_left,p,l,u⟩
  apply column_bounds hR hr Z _ _ _ (fun j : ↥W => j.val) Subtype.val_injective
  intro g hg tr j i hit
  let z : ↥W := ⟨g.val j.val,tr.keeps W (stable_more ps subset_union_left) _ j.property⟩
  refine ⟨z,i,?_,rfl⟩
  have h := transmit ((by positivity : 0 ≤ (n:ℝ)*(2*R)).trans hr)
    hv hg c tr.pins (θ i) (σ 0) (v.val j.val) hit
  have fixrow : (v*g*v⁻¹).val (σ 0) = σ 0 :=
    conjugate_pins tr.pins _ (mem_union_right _ (mem_singleton_self _))
  rwa [fixrow,conjugate_value] at h
end Matrices

section LastTest
variable {G H : Rel n (a+2)} {P : Listing n a} {x y : Fin n}

/-- The last test only needs one direction of transfer. No Window
assumption or comparison between two auxiliary layers is required. -/
theorem compare_hits (hr : 0 ≤ r) (hR : 0 ≤ R) (hrr : 2*R ≤ r)
    (c : Carries S r G H) (ps : Preserved S R T W)
    (e : Edge S R (T ∪ univ.image P) x y) (hv : v ∈ ball S r) :
    Pair.hits G W x P v.val ≤ Pair.hits H W y P v.val := by
  obtain ⟨g,hg,pin,hxy⟩ := e
  have same := Pair.permutes (ps g hg (fun i hi => pin i (mem_union_left _ hi)))
  unfold Pair.hits
  nth_rw 2 [← same]
  rw [sum_image g.val.injective.injOn]
  apply sum_le_sum
  intro z _
  apply bit_mono
  have len : v*g*v⁻¹ ∈ ball S (3*r) :=
    ball_mono (by linarith only [hrr] : 2*R+2*r ≤ 3*r)
      (conjugate_length (by positivity) hr hg hv)
  have fixedP : move (v*g*v⁻¹).val (move v.val P) = move v.val P := by
    funext i
    exact (conjugate_value _ _ _).trans (congrArg v.val (pin _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ i)))))
  intro h
  have a₀ := arc_move c len h
  rwa [fixedP, conjugate_value, conjugate_value, hxy] at a₀

theorem product_nonpos (hr : 0 ≤ r) (hR : 0 ≤ R) (hrr : 2*R ≤ r)
    (c : Carries S r G H) (ps : Preserved S R T W)
    (e : Edge S R (T ∪ univ.image P) x y) (hv : v ∈ ball S r) :
    Pair.hits G W x P v.val * (1 - Pair.hits H W y P v.val) ≤ 0 := by
  by_cases hit : ∃ z ∈ W, arc G (move v.val P) (v.val x) (v.val z)
  · obtain ⟨z,hz,h⟩ := hit
    have one : 1 ≤ Pair.hits G W x P v.val :=
      (bit_yes h).ge.trans (single_le_sum
        (f:=fun i => Pair.flag G P x i v.val) (fun i _ => Pair.flag_pos _ _ _ _ _) hz)
    exact mul_nonpos_of_nonneg_of_nonpos (Pair.hits_pos _ _ _ _ _)
      (sub_nonpos.mpr (one.trans (compare_hits hr hR hrr c ps e hv)))
  push Not at hit
  have zero : Pair.hits G W x P v.val = 0 :=
    sum_eq_zero fun i hi => bit_no (hit i hi)
  rw [zero,zero_mul]
end LastTest

end Babai.Alt.Reading.Closure
