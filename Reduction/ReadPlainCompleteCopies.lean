import Reduction.ReadPlainCopies
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fintype

/-! Exact copies in §5. A partial copy is an ordered list of complete
orbits. We count extensions as lists, then identify the whole family with
all injective tuples realising a single action on the positions. -/
open Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading.Plain.Copies

variable {n k q t : ℕ} {a : Perms n} {b : Bool} {U D : Finset (Fin n)}
  {x : Fin n} {l : List (Fin n)} {P : Finset (List (Fin n))}

private def pool (a : Perms n) (b : Bool) := if b then fixed a else moved a
private def width (b : Bool) : ℕ := if b then 1 else 2

private lemma in_pool :
    x ∈ pool a b ↔ (a x = x ↔ b = true) := by
  cases b
  · change x ∈ moved a ↔ _
    rw [show x ∈ moved a ↔ x ∉ fixed a by simp [fixed]]
    simp [mem_fixed]
  · change x ∈ fixed a ↔ _
    simp [mem_fixed]

private lemma put_mem :
    putBlock a x l ∈ completions a (t+1) D ↔
      x ∈ D ∧ a x ∈ D ∧ l ∈ completions a t (dropBlock a D x) := by
  rw [completions, mem_biUnion]
  constructor
  · rintro ⟨y, hy, hy'⟩
    obtain ⟨l', hl', he⟩ := mem_image.mp hy'
    have e : y = x := (List.cons.inj he).1
    subst y
    have e' : l' = l := by
      by_cases h : a x = x <;> simpa [putBlock,h] using he
    subst l'
    exact ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2, hl'⟩
  · rintro ⟨hx,hax,hl⟩
    exact ⟨x,mem_filter.mpr ⟨hx,hax⟩,mem_image_of_mem _ hl⟩

private lemma in_put {z : Fin n} :
    z ∈ putBlock a x l ↔ z = x ∨ z = a x ∨ z ∈ l := by
  by_cases h : a x = x <;> simp [putBlock, h]

private lemma shape (sq : a^2 = 1) (sub : D ⊆ pool a b) (hl : l ∈ completions a t D) :
    l.length = width b * t ∧ l.Nodup ∧ ∀ z ∈ l, z ∈ D ∧ a z ∈ l := by
  induction t generalizing l D with
  | zero =>
    simp only [completions, mem_singleton] at hl
    subst l
    simp
  | succ t ih =>
    rw [completions,mem_biUnion] at hl
    obtain ⟨x,hx,hy⟩ := hl
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have hs : dropBlock a D x ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨hw₁,hw₂,hw₃⟩ := ih (hs.trans sub) hw
    have hx' : x ∉ w := fun h => (mem_erase.mp (mem_erase.mp (hw₃ x h).1).2).1 rfl
    have ha' : a x ∉ w := fun h => (mem_erase.mp (hw₃ _ h).1).1 rfl
    have hp := in_pool.mp (sub h₁)
    refine ⟨?_,?_,?_⟩
    · rw [Nat.mul_succ]
      cases b <;> simp [putBlock,hp,width,hw₁]
    · by_cases he : a x = x
      · simp [putBlock, he, hx', hw₂]
      · simp [putBlock, he, Ne.symm he, hx', ha', hw₂]
    · intro z hz
      rcases in_put.mp hz with rfl|rfl|h
      · exact ⟨h₁,in_put.mpr (.inr (.inl rfl))⟩
      · exact ⟨h₂,in_put.mpr (.inl (twice sq x))⟩
      · exact ⟨hs (hw₃ z h).1,in_put.mpr (.inr (.inr (hw₃ z h).2))⟩

/-- The letters in each block determine the action on its positions. -/
private lemma mapped {E : Finset (Fin n)} (sq : a^2 = 1) (v : Equiv.Perm (Fin n))
    (sd : D ⊆ pool a b) (se : E ⊆ pool a b)
    (agree : ∀ y, v (a y) = a (v y) → (y ∈ D ↔ v y ∈ E))
    (hl : l ∈ completions a t D) :
    l.map v ∈ completions a t E ↔ ∀ y ∈ l, v (a y) = a (v y) := by
  induction t generalizing D E l with
  | zero =>
    simp only [completions,mem_singleton] at hl
    subst l
    simp [completions]
  | succ t ih =>
    rw [completions,mem_biUnion] at hl
    obtain ⟨x,hx,hy⟩ := hl
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨hd,hda⟩ := mem_filter.mp hx
    have head : (putBlock a x w).map v ∈ completions a (t+1) E →
        v (a x) = a (v x) := by
      intro hm
      rw [completions,mem_biUnion] at hm
      obtain ⟨y,he,hz⟩ := hm
      obtain ⟨w',_,eq⟩ := mem_image.mp hz
      have ey : y = v x := (List.cons.inj eq).1
      subst y
      have same := (in_pool.mp (sd hd)).trans (in_pool.mp (se (mem_filter.mp he).1)).symm
      by_cases h : a x = x
      · rw [h, same.mp h]
      · have h' := mt same.mpr h
        simp only [putBlock,h,h',↓reduceIte,List.map_cons] at eq
        exact (List.cons.inj (List.cons.inj eq).2).1.symm
    by_cases h : v (a x) = a (v x)
    · have h' : v (a (a x)) = a (v (a x)) := by
        rw [twice sq x,h,twice sq]
      have e : (putBlock a x w).map v = putBlock a (v x) (w.map v) := by
        have hiff : a (v x) = v x ↔ a x = x := by rw [← h, v.injective.eq_iff]
        simp only [putBlock,hiff,List.map_cons]
        split <;> simp [h]
      have hx' := (agree x h).mp hd
      have ha' := (agree _ h').mp hda
      rw [h] at ha'
      have d' : dropBlock a D x ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
      have e' : dropBlock a E (v x) ⊆ E := (erase_subset _ _).trans (erase_subset _ _)
      have next : ∀ y, v (a y) = a (v y) →
          (y ∈ dropBlock a D x ↔ v y ∈ dropBlock a E (v x)) := by
        intro y hy
        simp only [dropBlock, mem_erase, ← h, Ne, v.injective.eq_iff, agree y hy]
      rw [e,put_mem,ih (d'.trans sd) (e'.trans se) next hw]
      constructor
      · rintro ⟨_,_,hrest⟩ y hy
        rcases in_put.mp hy with rfl|rfl|hw'
        · exact h
        · exact h'
        · exact hrest y hw'
      · intro all
        exact ⟨hx',ha',fun y hy => all y (in_put.mpr (.inr (.inr hy)))⟩
    · exact iff_of_false (mt head h) fun hall => h (hall x (in_put.mpr (.inl rfl)))

private lemma mapped_pool (sq : a^2 = 1) (v : Equiv.Perm (Fin n))
    (hl : l ∈ completions a t (pool a b \ U)) :
    l.map v ∈ completions a t (pool a b \ U.map v.toEmbedding) ↔
      ∀ y ∈ l, v (a y) = a (v y) := by
  refine mapped sq v sdiff_subset sdiff_subset ?_ hl
  intro y hy
  simp only [mem_sdiff,mem_map_equiv,Equiv.symm_apply_apply,in_pool,← hy,v.injective.eq_iff]

private structure Family (a : Perms n) (k : ℕ) (P : Finset (List (Fin n))) : Prop where
  len : ∀ l ∈ P, l.length = k
  nd : ∀ l ∈ P, l.Nodup
  closed : ∀ l ∈ P, ∀ x ∈ l, a x ∈ l
  test : ∀ l ∈ P, ∀ v : Equiv.Perm (Fin n),
    l.map v ∈ P ↔ ∀ y ∈ l, v (a y) = a (v y)

private lemma base (sq : a^2 = 1) (b : Bool) (t : ℕ) :
    Family a (width b * t) (completions a t (pool a b)) := by
  refine ⟨fun _ h => (shape sq (Subset.refl _) h).1,
          fun _ h => (shape sq (Subset.refl _) h).2.1,
          fun _ h x hx => ((shape sq (Subset.refl _) h).2.2 x hx).2, ?_⟩
  intro l hl v
  apply mapped sq v (Subset.refl (pool a b)) (Subset.refl _) _ hl
  intro y hy
  simp only [in_pool, ← hy, v.injective.eq_iff]

private def extendBy (a : Perms n) (P : Finset (List (Fin n))) (b : Bool) (t : ℕ) :=
  P.biUnion fun l => (completions a t (pool a b \ l.toFinset)).image (l ++ ·)

private lemma len_cancel (fam : Family a k P) (b : Bool) (t : ℕ) {w : List (Fin n)}
    (hl : l.length = k) :
    l ++ w ∈ extendBy a P b t ↔ l ∈ P ∧ w ∈ completions a t (pool a b \ l.toFinset) := by
  rw [extendBy,mem_biUnion]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := List.append_inj e ((fam.len _ hz).trans hl.symm)
    exact ⟨hz,hu⟩
  · rintro ⟨h,h'⟩
    exact ⟨l,h,mem_image_of_mem _ h'⟩

private lemma extend_family (sq : a^2 = 1) (fam : Family a k P) (b : Bool) (t : ℕ) :
    Family a (k + width b * t) (extendBy a P b t) := by
  constructor <;> intro z hz <;> rw [extendBy,mem_biUnion] at hz <;>
    obtain ⟨l,hl,hin⟩ := hz <;> obtain ⟨w,hw,rfl⟩ := mem_image.mp hin
  · rw [List.length_append, fam.len _ hl, (shape sq sdiff_subset hw).1]
  · obtain ⟨_,hn,hz⟩ := shape sq sdiff_subset hw
    apply (fam.nd _ hl).append hn
    intro x hx hx'
    exact (mem_sdiff.mp (hz x hx').1).2 (List.mem_toFinset.mpr hx)
  · intro x hx
    rw [List.mem_append] at hx ⊢
    exact hx.imp (fam.closed _ hl x) (fun hx' => ((shape sq sdiff_subset hw).2.2 x hx').2)
  · intro v
    have em : (l.map v).toFinset = l.toFinset.map v.toEmbedding := by
      ext x
      rw [List.mem_toFinset,List.mem_map,mem_map]
      simp only [List.mem_toFinset,Equiv.toEmbedding_apply]
    rw [List.map_append,len_cancel fam b t (l:=l.map v) (by rw [List.length_map,fam.len _ hl]),
        fam.test _ hl, em, mapped_pool sq v hw]
    simp only [List.mem_append, or_imp, forall_and]

private lemma extend_count (fam : Family a k P) (b : Bool) (t : ℕ) :
    (extendBy a P b t).card =
      ∑ i ∈ P, (completions a t (pool a b \ i.toFinset)).card := by
  have hd : (P : Set (List (Fin n))).PairwiseDisjoint (fun l =>
      (completions a t (pool a b \ l.toFinset)).image (l ++ ·)) := by
    intro l hl w hw hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,_,eq⟩ := mem_image.mp hz'
    exact hne (List.append_inj_left eq ((fam.len _ hw).trans (fam.len _ hl).symm)).symm
  rw [extendBy, card_biUnion hd]
  apply sum_congr rfl
  intro l hl
  exact card_image_of_injective _ (fun _ _ eq => List.append_inj_right eq rfl)

/-- Every family satisfying the list test gives *all* injective tuples of
a single prescribed type. The relation determines the position map by
reading one representative. -/
private lemma exact_fibre (fam : Family a k P) (hne : P.Nonempty) :
    ∃ (X : Finset (Tuples n k)) (π : Fin k → Fin k),
      (∀ x, x ∈ X ↔ ∀ i, a (x i) = x (π i)) ∧ X.card = P.card ∧ X.Nonempty := by
  let word : Tuples n k → List (Fin n) := fun x => List.ofFn x
  let X := univ.filter fun x => word x ∈ P
  have mem (x : Tuples n k) : x ∈ X ↔ word x ∈ P := by simp [X]
  have img : X.image word = P := by
    ext w
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (mem x).mp hx
    · intro hw
      have ex : ∀ (d : ℕ), w.length = d → ∃ x : Tuples n d, List.ofFn x = w := by
        rintro _ rfl
        exact ⟨⟨w.get,(fam.nd _ hw).injective_get⟩,List.ofFn_get _⟩
      obtain ⟨x,hx⟩ := ex k (fam.len _ hw)
      exact ⟨x,(mem x).mpr (by change List.ofFn x ∈ P; rwa [hx]),hx⟩
  have inj : Function.Injective word := by
    intro x y h
    exact Function.Embedding.ext fun i => congrFun (List.ofFn_injective h) i
  have card : X.card = P.card := (card_image_of_injective X inj).symm.trans (congrArg _ img)
  have xn : X.Nonempty := card_pos.mp (card.symm ▸ card_pos.mpr hne)
  obtain ⟨x,hx⟩ := xn
  have wx := (mem x).mp hx
  have pos (i : Fin k) : ∃ j, x j = a (x i) :=
    List.mem_ofFn.mp (fam.closed _ wx _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  choose π hπ using pos
  refine ⟨X,π,?_,card,⟨x,hx⟩⟩
  intro y
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
  have eq : word y = (word x).map v := by
    unfold word
    rw [List.map_ofFn, show (v ∘ x) = (y : Fin k → Fin n) from funext hv]
  rw [mem,eq,fam.test _ wx]
  constructor
  · intro h i
    rw [← hv i,← hv (π i),hπ]
    exact (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).symm
  · intro h z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    rw [← hπ i, hv, hv, h i]

/-- Use as many transpositions as possible in the common partial copy.
Its last position is fixed exactly when the number of positions is odd. -/
private lemma partial_family (sq : a^2 = 1) (hq : 16 ≤ q) (hqk : q ≤ k)
    (hk : 8*k ≤ n) (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card) :
    ∃ P, Family a (k-2*(q/4)) P ∧ P.Nonempty ∧
      ∀ i ∈ P, (i.toFinset ∩ fixed a).card ≤ 1 := by
  let r := k-2*(q/4)
  let t := r/2
  let e := r%2
  let W := completions a t (moved a)
  have fam : Family a (2*t) W := base sq false t
  have he : e ≤ 1 := by unfold e; omega
  have ht : 2*t ≤ k := by unfold t r; omega
  have closed : ∀ x ∈ moved a, a x ∈ moved a := by
    intro y hy
    by_contra h
    have h' : a y ∈ fixed a := mem_compl.mpr h
    have hy' := mem_fixed.mpr (a.injective (mem_fixed.mp h'))
    exact (mem_compl.mp hy') hy
  have hw : W.Nonempty := by
    have lo := count_bounds (d:=t) sq 1 1 2 (by decide) closed (.inl le_rfl) (by omega)
    apply card_pos.mp
    exact Nat.pos_of_mul_pos_left ((pow_pos (by decide : 0 < (1 : ℕ)) _).trans_le lo.1)
  have dis (z) (hz : z ∈ W) : fixed a \ z.toFinset = fixed a := by
    ext x
    rw [mem_sdiff,and_iff_left_iff_imp]
    intro h hx
    exact (mem_compl.mp h) (((shape sq (b:=false) (Subset.refl _) hz).2.2 x
      (List.mem_toFinset.mp hx)).1)
  have hfix : (completions a e (fixed a)).Nonempty := by
    have hc : ∀ x ∈ fixed a, a x ∈ fixed a := fun x hx => (mem_fixed.mp hx).symm ▸ hx
    have lo := count_bounds (d:=e) sq 1 1 1 (by decide) hc (.inr (Subset.refl _)) (by omega)
    apply card_pos.mp
    exact Nat.pos_of_mul_pos_left ((pow_pos (by decide : 0 < (1 : ℕ)) _).trans_le lo.1)
  refine ⟨extendBy a W true e, ?_, ?_, ?_⟩
  · have eq : 2*t + width true * e = k-2*(q/4) := by
      simp only [width,↓reduceIte,one_mul]
      unfold t e r
      omega
    exact eq ▸ extend_family sq fam true e
  · obtain ⟨z,hz⟩ := hw
    obtain ⟨l,hl⟩ := hfix
    refine ⟨z ++ l,(len_cancel fam true e (fam.len _ hz)).mpr ⟨hz,?_⟩⟩
    change l ∈ completions a e (fixed a \ z.toFinset)
    rwa [dis z hz]
  · intro z hz
    obtain ⟨w,hw,h'⟩ := mem_biUnion.mp hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h'
    have sub : (w ++ l).toFinset ∩ fixed a ⊆ l.toFinset := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      rcases List.mem_append.mp (List.mem_toFinset.mp h₁) with h|h
      · have h₃ : x ∈ fixed a \ w.toFinset := by rwa [dis w hw]
        exact ((mem_sdiff.mp h₃).2 (List.mem_toFinset.mpr h)).elim
      exact List.mem_toFinset.mpr h
    apply (card_le_card sub).trans
    obtain ⟨len,nd,_⟩ := shape sq sdiff_subset hl
    rw [List.toFinset_card_of_nodup nd,len]
    simpa [width] using he

/-- The ratio for the actual two sets of tuple copies in §5. -/
theorem complete_ratio (sq : a^2 = 1) (hq : 16 ≤ q) (hqk : q ≤ k)
    (hk : 8*k ≤ n) (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card) :
    ∃ (X Y : Finset (Tuples n k)) (π σ : Fin k → Fin k),
      (∀ x, x ∈ X ↔ ∀ i, a (x i) = x (π i)) ∧
      (∀ y, y ∈ Y ↔ ∀ i, a (y i) = y (σ i)) ∧ X.Nonempty ∧ Y.Nonempty ∧
      (((fixed a).card:ℝ)^2/(9*n))^(q/4) ≤ (X.card:ℝ)/Y.card ∧
      (X.card:ℝ)/Y.card ≤ (8*((fixed a).card:ℝ)^2/n)^(q/4) := by
  obtain ⟨P,fam,hP,one⟩ := partial_family sq hq hqk hk hf hm
  have size : ∀ l ∈ P, l.toFinset.card = k-2*(q/4) := fun l hl =>
    (List.toFinset_card_of_nodup (fam.nd _ hl)).trans (fam.len _ hl)
  have stable : ∀ l ∈ P, ∀ x ∈ l.toFinset, a x ∈ l.toFinset :=
    fun l hl x hx => List.mem_toFinset.mpr (fam.closed _ hl x (List.mem_toFinset.mp hx))
  have ratio := batch_ratio P List.toFinset hP sq hq hqk hk hf hm size stable one
  have xfam := extend_family sq fam true (2*(q/4))
  have yfam := extend_family sq fam false (q/4)
  have ex : k-2*(q/4) + width true * (2*(q/4)) = k := by simp [width]; omega
  have ey : k-2*(q/4) + width false * (q/4) = k := by simp [width]; omega
  rw [ex] at xfam
  rw [ey] at yfam
  obtain ⟨l,hl⟩ := hP
  have both := partial_copy_batch sq hq hqk hk hf hm (size _ hl) (stable _ hl) (one _ hl)
  have nx : (extendBy a P true (2*(q/4))).Nonempty := by
    obtain ⟨w,hw⟩ := card_pos.mp both.1
    exact ⟨l ++ w,(len_cancel fam true _ (fam.len _ hl)).mpr ⟨hl,hw⟩⟩
  have ny : (extendBy a P false (q/4)).Nonempty := by
    obtain ⟨w,hw⟩ := card_pos.mp both.2.1
    exact ⟨l ++ w,(len_cancel fam false _ (fam.len _ hl)).mpr ⟨hl,hw⟩⟩
  obtain ⟨X,π,hπ,cx,hx⟩ := exact_fibre xfam nx
  obtain ⟨Y,σ,hσ,cy,hy⟩ := exact_fibre yfam ny
  refine ⟨X,Y,π,σ,hπ,hσ,hx,hy,?_⟩
  rw [cx,cy,extend_count fam,extend_count fam]
  exact ratio.2

/-- In the paper q in this file is K, and q/4 is the number of pairs
of reserved places. Each action on the positions really is a permutation:
applying it twice fixes every position in one injective copy. -/
theorem complete_ratio_perms (sq : a^2 = 1) (hq : 16 ≤ q) (hqk : q ≤ k)
    (hk : 8*k ≤ n) (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card) :
    ∃ (X Y : Finset (Tuples n k)) (π σ : Equiv.Perm (Fin k)),
      (∀ x, x ∈ X ↔ ∀ i, a (x i) = x (π i)) ∧
      (∀ y, y ∈ Y ↔ ∀ i, a (y i) = y (σ i)) ∧ X.Nonempty ∧ Y.Nonempty ∧
      (((fixed a).card:ℝ)^2/(9*n))^(q/4) ≤ (X.card:ℝ)/Y.card ∧
      (X.card:ℝ)/Y.card ≤ (8*((fixed a).card:ℝ)^2/n)^(q/4) := by
  obtain ⟨X,Y,π,σ,hπ,hσ,nx,ny,bounds⟩ := complete_ratio sq hq hqk hk hf hm
  have inv {Z : Finset (Tuples n k)} {p : Fin k → Fin k}
      (spec : ∀ z, z ∈ Z ↔ ∀ i, a (z i) = z (p i))
      (nz : Z.Nonempty) : Function.Involutive p := by
    obtain ⟨z,hz⟩ := nz
    have e := (spec z).mp hz
    intro i
    apply z.injective
    rw [← e (p i),← e i,twice sq]
  exact ⟨X,Y,⟨π,π,inv hπ nx,inv hπ nx⟩,⟨σ,σ,inv hσ ny,inv hσ ny⟩,
    hπ,hσ,nx,ny,bounds⟩

#print axioms complete_ratio
#print axioms complete_ratio_perms

end Babai.Alt.Reading.Plain.Copies
end
