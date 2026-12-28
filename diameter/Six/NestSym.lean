import Six.NestTour
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting symmetric signed circuits

Paper lines 929–935. For a given cyclic symmetry, omit the signs at
all comparable centres moving in the majority direction in the linear
ordering. A disagreement would propagate to a strictly larger (or
strictly smaller) disagreement. Consequently at least half the comparable
centres can be omitted from an injective code.
-/

noncomputable section
namespace Six.NestSym
open Finset Classical NestPattern NestKernel

variable {q l : ℕ} [NeZero q] {Ω : Type*}

/-- The only properties of the expansion used for sign counting. -/
structure Layout (s : Ω → Script q) (l : ℕ) where
  centres : Finset (Fin q)
  doubles : Finset (Fin q)
  num : centres.card ≤ 2*l
  two : doubles.card ≤ 2
  units : ∀ a, ∀ j ∉ doubles, (s a).unit j
  separate : ∀ j ∈ centres, j ∉ doubles
  fixed : ∀ a b, ∀ j ∉ doubles, j ∉ centres → (s a).jump j = (s b).jump j
  read : ∀ a b, (∀ j ∈ centres, (s a).jump j = (s b).jump j) → a = b

private theorem reflection_fixed (C : Finset (Fin q)) (c : Fin q) :
    (C.filter (fun j => c - j = j)).card ≤ 2 := by
  let f (j : Fin q) := decide (q ≤ j.val + j.val)
  have inj : Set.InjOn f ↑(C.filter (fun j => c - j = j)) := by
    intro i hi j hj eq
    have hi' := sub_eq_iff_eq_add.mp (mem_filter.mp hi).2
    have hj' := sub_eq_iff_eq_add.mp (mem_filter.mp hj).2
    have val := congrArg Fin.val (hi'.symm.trans hj')
    rw [Fin.val_add_eq_ite,Fin.val_add_eq_ite] at val
    unfold f at eq
    apply Fin.ext
    split_ifs at val <;> simp_all
    all_goals omega
  simpa using card_le_card_of_injOn f (fun _ _ => mem_univ _) inj

omit [NeZero q] in
private theorem direction (C D : Finset (Fin q)) (p : Fin q → Fin q)
    (hinj : Function.Injective p) (hfix : (C.filter (fun j => p j = j)).card ≤ 2)
    (hc : C.card ≤ 2*l) (hd : D.card ≤ 2) :
    ∃ M : Finset (Fin q), (C \ M).card ≤ l+2 ∧
      (∀ j ∈ M, p j ∉ D) ∧
      ((∀ j ∈ M, j < p j) ∨ (∀ j ∈ M, p j < j)) := by
  let A := C.filter (fun j => p j ∉ D ∧ j < p j)
  let B := C.filter (fun j => p j ∉ D ∧ p j < j)
  let F := C.filter (fun j => p j = j)
  let E := C.filter (fun j => p j ∈ D)
  have he : E.card ≤ D.card :=
    card_le_card_of_injOn p (fun _ h => (mem_filter.mp h).2) hinj.injOn
  have hsub : C ⊆ A ∪ B ∪ F ∪ E := by
    intro j hj
    by_cases h : p j ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
    apply mem_union_left
    rcases lt_trichotomy (p j) j with h'|h'|h'
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,h,h'⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h'⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,h,h'⟩))
  have htot : C.card ≤ A.card + B.card + 2 + 2 := by
    have h1 := card_le_card hsub
    have h2 := card_union_le (A ∪ B ∪ F) E
    have h3 := card_union_le (A ∪ B) F
    have h4 := card_union_le A B
    change F.card ≤ 2 at hfix
    omega
  rcases le_total B.card A.card with h|h
  · refine ⟨A,?_,fun _ hj => (mem_filter.mp hj).2.1,Or.inl fun _ hj => (mem_filter.mp hj).2.2⟩
    rw [card_sdiff_of_subset (show A ⊆ C from filter_subset _ _)]
    omega
  · refine ⟨B,?_,fun _ hj => (mem_filter.mp hj).2.1,Or.inr fun _ hj => (mem_filter.mp hj).2.2⟩
    rw [card_sdiff_of_subset (show B ⊆ C from filter_subset _ _)]
    omega


variable {s : Ω → Script q}

/-- A single prescribed rotation or reflection. The comparison rule
is respectively the identity or negation on unit jumps. -/
theorem prescribed (L : Layout s l) (p : Fin q → Fin q) (op : ℤ → ℤ)
    (hinj : Function.Injective p)
    (hfix : (L.centres.filter (fun j => p j = j)).card ≤ 2)
    (S : Finset Ω)
    (good : ∀ a ∈ S, ∀ j, (s a).unit j → (s a).unit (p j) →
      (s a).jump j = op ((s a).jump (p j))) : S.card ≤ 2^(l+2) := by
  obtain ⟨M,hm,clean,direction⟩ := direction L.centres L.doubles p hinj hfix L.num L.two
  let code (a : ↥S) (j : ↥(L.centres \ M)) := decide ((s a.val).jump j.val = 1)
  have inj : Function.Injective code := by
    intro a b e
    apply Subtype.ext
    apply L.read
    let T := L.centres.filter fun j => (s a.val).jump j ≠ (s b.val).jump j
    have missing : T ⊆ M := by
      intro j hj
      obtain ⟨hc,ne⟩ := mem_filter.mp hj
      by_contra no
      have eq := congrFun e ⟨j,mem_sdiff.mpr ⟨hc,no⟩⟩
      change decide ((s a.val).jump j = 1) = decide ((s b.val).jump j = 1) at eq
      have ha := L.units a.val j (L.separate j hc)
      have hb := L.units b.val j (L.separate j hc)
      unfold Script.unit at ha hb
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb] at eq ne
    have step : ∀ j ∈ T, p j ∈ T := by
      intro j hj
      obtain ⟨hc,ne⟩ := mem_filter.mp hj
      have hj' := clean j (missing hj)
      have diff : (s a.val).jump (p j) ≠ (s b.val).jump (p j) := by
        intro eq
        apply ne
        rw [good a.val a.property j (L.units _ j (L.separate _ hc)) (L.units _ _ hj'),
          good b.val b.property j (L.units _ j (L.separate _ hc)) (L.units _ _ hj'),eq]
      exact mem_filter.mpr ⟨byContradiction fun bad => diff (L.fixed _ _ _ hj' bad),diff⟩
    intro j hj
    by_contra ne
    have ht : T.Nonempty := ⟨j,mem_filter.mpr ⟨hj,ne⟩⟩
    rcases direction with up|down
    · have hi := T.max'_mem ht
      exact (up _ (missing hi)).not_ge (T.le_max' _ (step _ hi))
    · have hi := T.min'_mem ht
      exact (down _ (missing hi)).not_ge (T.min'_le _ (step _ hi))
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) hm)


/-- Summing over the possible offsets and orientations costs at most 2q. -/
theorem bad_count [Fintype Ω] (L : Layout s l) :
    (univ.filter fun a => (s a).Bad).card ≤ 2*q*2^(l+2) := by
  let R (c : Fin q) := univ.filter (fun a => c ≠ 0 ∧ ∀ i, (s a).unit i →
    (s a).unit (c+i) → (s a).jump i = (s a).jump (c+i))
  let F (c : Fin q) := univ.filter (fun a => ∀ i, (s a).unit i →
    (s a).unit (c-i) → (s a).jump i = -(s a).jump (c-i))
  have hr (c : Fin q) : (R c).card ≤ 2^(l+2) := by
    by_cases e : c = 0
    · simp [R,e]
    refine prescribed L (fun j => c + j) id (fun _ _ => add_left_cancel) ?_ (R c)
      (fun _ h => (mem_filter.mp h).2.2)
    have h (j : Fin q) : c + j ≠ j := by simpa using e
    simp [h]
  have hf (c : Fin q) : (F c).card ≤ 2^(l+2) := by
    refine prescribed L (fun j => c - j) Neg.neg (fun _ _ => sub_right_inj.mp)
      (reflection_fixed _ _) (F c) (fun _ h => (mem_filter.mp h).2)
  have sub : (univ.filter fun a => (s a).Bad) ⊆ univ.biUnion R ∪ univ.biUnion F := by
    intro a ha
    rcases (mem_filter.mp ha).2 with ⟨c,hc,h⟩ | ⟨c,h⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,hc,h⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have h1 := card_biUnion_le_card_mul univ R _ (fun c _ => hr c)
  have h2 := card_biUnion_le_card_mul univ F _ (fun c _ => hf c)
  simpa [two_mul,add_mul] using Nat.add_le_add h1 h2


open NestTour

abbrev span (i l : ℕ) := 2 * ((l+1) * 2^i)

def Bad (i : ℕ) {m : ℕ} (u v : Signs m) : Prop :=
  ∃ (p z : List Bool) (s t c : Bool) (a b : List Bool) (h : a.length = b.length),
    signs u = p ++ s :: (a ++ t :: z) ∧ signs v = p ++ (!s) :: (b ++ (!t) :: z) ∧
    (script (q := 2*((a.length+1)*2^i)) i c s t a b h rfl).Bad

def family (i l : ℕ) (c s t : Bool) (a : Signs l × Signs l) :
    Script (span i l) :=
  script i c s t (List.ofFn a.1) (List.ofFn a.2) (by simp) (by simp [span])

private def doubles (q : ℕ) : Finset (Fin q) :=
  univ.filter fun j => j.val = 0 ∨ j.val = q/2

private def centres (q i : ℕ) : Finset (Fin q) :=
  univ.filter fun j => j ∉ doubles q ∧ 2^i ∣ j.val

private theorem doubles_card (q : ℕ) : (doubles q).card ≤ 2 := by
  let f (j : Fin q) := decide (j.val = 0)
  have inj : Set.InjOn f ↑(doubles q) := by
    intro x hx y hy e
    simp [doubles] at hx hy
    unfold f at e
    apply Fin.ext
    by_cases a : x.val = 0 <;> by_cases b : y.val = 0 <;> simp_all
  simpa using card_le_card_of_injOn f (fun _ _ => mem_univ _) inj

private theorem centres_card (i l : ℕ) :
    (centres (span i l) i).card ≤ 2*l := by
  let R := (Ioo (0:ℕ) (2*(l+1))).erase (l+1)
  let f (j : Fin (span i l)) := j.val / 2^i
  have h (j) (hj : j ∈ centres (span i l) i) : f j * 2^i = j.val :=
    Nat.div_mul_cancel (mem_filter.mp hj).2.2
  have inj : Set.InjOn f ↑(centres (span i l) i) := by
    intro x hx y hy eq
    apply Fin.ext
    rw [← h x hx, ← h y hy,eq]
  have maps (j) (hj : j ∈ centres (span i l) i) : f j ∈ R := by
    have hd : j.val ≠ 0 ∧ j.val ≠ (l+1)*2^i := by
      simpa [doubles,span] using (mem_filter.mp hj).2.1
    have hh := h j hj
    apply mem_erase.mpr
    refine ⟨fun e => hd.2 (hh.symm.trans (by rw [e])),mem_Ioo.mpr ⟨?_,?_⟩⟩
    · apply Nat.pos_of_ne_zero
      intro e
      exact hd.1 (by rw [← hh,e,zero_mul])
    · apply Nat.lt_of_mul_lt_mul_right (a := 2^i)
      rw [hh,mul_assoc]
      exact j.isLt
  have size : R.card = 2*l := by
    unfold R
    rw [card_erase_of_mem (mem_Ioo.mpr (by omega)),Nat.card_Ioo]
    omega
  exact (card_le_card_of_injOn f maps inj).trans_eq size


/-- For each split the two changed endpoint signs, the initial colour and
both common outer sign lists are free. -/
private abbrev Outside (p z : ℕ) := Signs p × Signs z × Bool × Bool × Bool

private def splice {p z l : ℕ} (x : Outside p z) (a : Signs l × Signs l) :
    List Bool × List Bool :=
  let u := List.ofFn x.1
  let v := List.ofFn x.2.1
  let s := x.2.2.1
  let t := x.2.2.2.1
  (u ++ s :: (List.ofFn a.1 ++ t :: v), u ++ (!s) :: (List.ofFn a.2 ++ (!t) :: v))

private def marked (i l : ℕ) {p z : ℕ} (x : Outside p z) : Finset (List Bool × List Bool) :=
  (univ.filter (fun a => (family i l x.2.2.2.2 x.2.2.1 x.2.2.2.1 a).Bad)).image (splice x)

private def batch (i m p z : ℕ) : Finset (List Bool × List Bool) :=
  if p + z + 1 ≤ m then
    (univ : Finset (Outside p z)).biUnion (marked i (m-p-z-1))
  else ∅

private theorem batch_le (i m p z Q : ℕ) (hQ : 2*m*2^i ≤ Q)
    (lay : ∀ l c s t, Layout (family i l c s t) l) :
    (batch i m p z).card ≤ Q * 2^(m+5) := by
  unfold batch
  split
  · rename_i hp
    let l := m-p-z-1
    have hq : span i l ≤ Q := by
      unfold span
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ (by unfold l; omega : 2*(l+1) ≤ 2*m)).trans hQ
    have hmarked (x : Outside p z) : (marked i l x).card ≤ 2 * Q * 2^(l+2) := by
      refine card_image_le.trans ((bad_count (lay l _ _ _)).trans ?_)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)
    refine (card_biUnion_le_card_mul _ _ _ (fun x _ => hmarked x)).trans ?_
    rw [card_univ]
    simp only [Outside,Signs,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    have eq : m+5 = p+z+(l+2)+4 := by unfold l; omega
    rw [eq,pow_add,pow_add,pow_add]
    exact le_of_eq (by ring)
  · simp

private theorem realize (x : List Bool) {p : ℕ} (h : x.length = p) :
    ∃ a : Signs p, List.ofFn a = x := by
  subst p
  exact ⟨x.get, List.ofFn_get x⟩

private theorem exchange {q' : ℕ} [NeZero q'] (i : ℕ) (c s t : Bool)
    (a b : List Bool) (h : a.length = b.length)
    (hq : q = span i a.length) (hq' : q' = span i a.length) :
    (script (q := q) i c s t a b h hq).Bad → (script (q := q') i c s t a b h hq').Bad := by
  have eq : q' = q := hq'.trans hq.symm
  cases eq
  exact fun h => h


private theorem covers {m : ℕ} (i : ℕ) (w : Signs m × Signs m) (bad : Bad i w.1 w.2) :
    (signs w.1, signs w.2) ∈
      (univ : Finset (Fin (m+1) × Fin (m+1))).biUnion (fun j => batch i m j.1 j.2) := by
  obtain ⟨P,Z,s,t,c,A,B,h,e,f,hs⟩ := bad
  have len := congrArg List.length e
  simp only [signs_length,List.length_append,List.length_cons] at len
  let p := P.length
  let z := Z.length
  have room : p+z+1 ≤ m := by unfold p z; omega
  refine mem_biUnion.mpr ⟨(⟨p,by omega⟩,⟨z,by omega⟩),mem_univ _,?_⟩
  change _ ∈ batch i m p z
  rw [batch,ite_eq_left room]
  let l := m-p-z-1
  have he : A.length = l := by unfold l p z; omega
  obtain ⟨u,hu⟩ := realize P (rfl : P.length = p)
  obtain ⟨v,hv⟩ := realize Z (rfl : Z.length = z)
  obtain ⟨a,ha⟩ := realize A he
  obtain ⟨b,hb⟩ := realize B (h.symm.trans he)
  refine mem_biUnion.mpr ⟨(u,v,s,t,c),mem_univ _,mem_image.mpr ⟨(a,b),?_,?_⟩⟩
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (family i l c s t (a,b)).Bad
    unfold family
    dsimp only
    subst A B
    exact exchange i c s t _ _ h rfl (by rw [he]) hs
  · simp only [splice,hu,hv,ha,hb,e,f]

private theorem exceptional_of_layout (i m Q : ℕ) (hQ : 2*m*2^i ≤ Q)
    (lay : ∀ l c s t, Layout (family i l c s t) l) :
    (univ.filter fun w : Signs m × Signs m => Bad i w.1 w.2).card ≤
      (m+1)^2 * Q * 2^(m+5) := by
  let f (w : Signs m × Signs m) := (signs w.1,signs w.2)
  have inj : Function.Injective f := by
    intro u v h
    exact Prod.ext (signs_injective m (congrArg Prod.fst h))
      (signs_injective m (congrArg Prod.snd h))
  refine (card_le_card_of_injOn f (fun w h => covers i w (mem_filter.mp h).2) inj.injOn).trans ?_
  have h := card_biUnion_le_card_mul (univ : Finset (Fin (m+1) × Fin (m+1)))
    (fun j => batch i m j.1 j.2) _ (fun j _ => batch_le i m _ _ Q hQ lay)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,pow_two,mul_assoc] using h


/-- Positions of the two independent lists of interior signs. -/
private theorem slots (i l : ℕ) (j : Fin l) :
    ∃ x ∈ centres (span i l) i, ∃ y ∈ centres (span i l) i,
      x.val = (j.val+1)*2^i ∧ y.val = span i l - (j.val+1)*2^i := by
  have h1 : (j.val+1)*2^i < (l+1)*2^i :=
    Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ j.isLt) (by positivity)
  have h2 : 0 < (j.val+1)*2^i := by positivity
  have h3 : 2^i ∣ span i l := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h4 : 2^i ∣ (j.val+1)*2^i := dvd_mul_left _ _
  let x : Fin (span i l) := ⟨(j.val+1)*2^i,by unfold span; omega⟩
  let y : Fin (span i l) := ⟨span i l - (j.val+1)*2^i,by unfold span; omega⟩
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_,h4⟩,
    y,mem_filter.mpr ⟨mem_univ _,?_,Nat.dvd_sub h3 h4⟩,rfl,rfl⟩
  · simp only [doubles,mem_filter,mem_univ,true_and,x,span]
    omega
  · simp only [doubles,mem_filter,mem_univ,true_and,y,span]
    omega

private theorem read_first (i l : ℕ) (c s t : Bool) (a : Signs l × Signs l)
    (x : Fin (span i l)) (j : Fin l) (hx : x.val = (j.val+1)*2^i) :
    (family i l c s t a).jump x = if a.1 j then (-1:ℤ) else 1 := by
  unfold family
  rw [script_left _ _ _ _ _ _ _ _ x j.val (by simp) hx]
  simp

private theorem read_second (i l : ℕ) (c s t : Bool) (a : Signs l × Signs l)
    (x : Fin (span i l)) (j : Fin l) (hx : x.val = span i l - (j.val+1)*2^i) :
    (family i l c s t a).jump x = if a.2 j then (1:ℤ) else -1 := by
  unfold family
  rw [script_right _ _ _ _ _ _ _ _ x j.val (by simp) hx]
  simp

def layout (i l : ℕ) (c s t : Bool) : Layout (family i l c s t) l where
  centres := centres (span i l) i
  doubles := doubles (span i l)
  num := centres_card i l
  two := doubles_card _
  units := by
    intro a j hj
    simp only [doubles,mem_filter,mem_univ,true_and,not_or] at hj
    exact script_unit _ _ _ _ _ _ _ _ _ hj.1 hj.2
  separate := fun _ hj => (mem_filter.mp hj).2.1
  fixed := by
    intro a b j hd hc
    unfold family
    apply script_fixed
    exact fun he => hc (mem_filter.mpr ⟨mem_univ _,hd,he⟩)
  read := by
    intro a b eq
    apply Prod.ext
    · funext j
      obtain ⟨x,hx,_,_,e,-⟩ := slots i l j
      have same := eq x hx
      rw [read_first i l c s t a x j e,read_first i l c s t b x j e] at same
      cases h : a.1 j <;> cases h' : b.1 j <;> simp [h,h'] at same ⊢
    · funext j
      obtain ⟨_,_,x,hx,-,e⟩ := slots i l j
      have same := eq x hx
      rw [read_second i l c s t a x j e,read_second i l c s t b x j e] at same
      cases h : a.2 j <;> cases h' : b.2 j <;> simp [h,h'] at same ⊢

/-- Exceptional sign pairs in the complete sample space of 2^(2m) pairs. -/
theorem exceptional (i m Q : ℕ) (hQ : 2*m*2^i ≤ Q) :
    (univ.filter fun w : Signs m × Signs m => Bad i w.1 w.2).card ≤
      (m+1)^2 * Q * 2^(m+5) :=
  exceptional_of_layout i m Q hQ (layout i)

/-- A bad script from the split in NestTour.sign_plan contributes to
the exceptional event, for any choice of the equal length index q. -/
theorem bad_of_split {i m : ℕ} {u v : Signs m} {p z : List Bool}
    {s t c : Bool} {a b : List Bool} {h : a.length = b.length}
    {hq : q = 2*((a.length+1)*2^i)}
    (hu : signs u = p ++ s :: (a ++ t :: z))
    (hv : signs v = p ++ (!s) :: (b ++ (!t) :: z))
    (bad : (script i c s t a b h hq).Bad) : Bad i u v :=
  ⟨p,z,s,t,c,a,b,h,hu,hv,exchange i c s t a b h hq rfl bad⟩

#print axioms exceptional
end Six.NestSym
