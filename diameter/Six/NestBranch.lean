import Six.NestBranchBase
import Mathlib.Data.Fintype.Option

/-! Counting diagrams with positive excess (paper.tex lines 922–931).
A first visit in a component of size two uses two previously unused
incidences. Only exceptional first visits need recording. -/

noncomputable section
open Classical Finset Six.NestPattern
namespace Six.NestBranch

variable {q r b : ℕ} [NeZero q] {S : Script q} {D : Pattern r q}
    {H : Finset (Bool × Pos r q)} {x y : Pos r q}

lemma prev_lt (hx : x.2 ≠ 0) : tick (prev x) < tick x := by
  simp only [tick, prev, Fin.val_sub_one_of_ne_zero hx]
  have h := Fin.val_ne_zero_iff.mpr hx
  omega

private def roots (r q : ℕ) [NeZero q] : Finset (Pos r q) :=
  univ.filter fun x => x.2 = 0

private lemma roots_card : (roots r q).card ≤ r := by
  have sub : roots r q ⊆ univ.image (fun a : Fin r => (a, (0 : Fin q))) := by
    intro x hx
    exact mem_image.mpr ⟨x.1, mem_univ _, Prod.ext rfl (mem_filter.mp hx).2.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

private def letters (D : Pattern r q) : Finset (Pos r q) :=
  univ.filter fun x => label D x = x

omit [NeZero q] in
private lemma mem_letters (D : Pattern r q) (x : Pos r q) : label D x ∈ letters D :=
  mem_filter.mpr ⟨mem_univ _, label_label D x⟩

/-- A low source with no previous incoming or outgoing jump of this colour. -/
private def firstLow (S : Script q) (D : Pattern r q) (H : Finset (Bool × Pos r q))
    (x : Pos r q) : Prop :=
  x.2 ≠ 0 ∧ (colour S x, label D (prev x)) ∉ H ∧
    ∀ y : Pos r q, y.2 ≠ 0 → tick y < tick x → colour S x = colour S y →
      label D (prev x) ≠ label D (prev y) ∧ label D (prev x) ≠ label D y

private def visits (S : Script q) (D : Pattern r q) (H : Finset (Bool × Pos r q)) :=
  univ.filter (firstLow S D H)

private def incidence (S : Script q) (D : Pattern r q) (p : Pos r q × Bool) :
    Bool × Pos r q :=
  (colour S p.1, if p.2 then label D (prev p.1) else label D p.1)

private lemma first_order (h : Valid S b D H)
    (hx : firstLow S D H x) (hy : firstLow S D H y)
    (a c : Bool) (he : incidence S D (x, a) = incidence S D (y, c)) :
    tick x ≤ tick y := by
  by_contra! hyx
  have hc : colour S x = colour S y := congrArg Prod.fst he
  obtain ⟨hs, ht⟩ := hx.2.2 y hy.1 hyx hc
  have eq := congrArg Prod.snd he
  cases a <;> cases c <;> simp only [incidence, Bool.false_eq_true, ite_false, ite_true] at eq
  · exact hs (h.reverse x y hc hx.2.1 eq)
  · exact ht ((h.forced y x hc.symm hy.2.1).2 eq.symm).symm
  · exact ht eq
  · exact hs eq

private lemma visits_size (h : Valid S b D H) :
    2 * (visits S D H).card + H.card ≤ 2 * (letters D).card := by
  let V := visits S D H ×ˢ (univ : Finset Bool)
  let L := (univ : Finset Bool) ×ˢ letters D
  have sub : H ⊆ L := fun a ha => mem_product.mpr ⟨mem_univ _,
    mem_filter.mpr ⟨mem_univ _, h.labels a ha⟩⟩
  have hits : ∀ p ∈ V, firstLow S D H p.1 :=
    fun _ hp => (mem_filter.mp (mem_product.mp hp).1).2
  have maps : Set.MapsTo (incidence S D) V ((L \ H : Finset _) : Set _) := by
    rintro ⟨x,a⟩ hp
    have hn := (hits _ hp).2.1
    apply mem_sdiff.mpr
    cases a
    · exact ⟨mem_product.mpr ⟨mem_univ _, mem_letters D x⟩, fun he => hn ((h.symmetric x).mpr he)⟩
    · exact ⟨mem_product.mpr ⟨mem_univ _, mem_letters D (prev x)⟩, hn⟩
  have inj : (V : Set (Pos r q × Bool)).InjOn (incidence S D) := by
    rintro ⟨x,a⟩ hx ⟨y,c⟩ hy he
    have eq : x = y := tick_injective (le_antisymm
      (first_order h (hits _ hx) (hits _ hy) a c he)
      (first_order h (hits _ hy) (hits _ hx) c a he.symm))
    subst y
    have val := congrArg Prod.snd he
    cases a <;> cases c
    · rfl
    · exact False.elim ((h.distinct x) val.symm)
    · exact False.elim ((h.distinct x) val)
    · rfl
  have bound := card_le_card_of_injOn _ maps inj
  have card := card_sdiff_add_card_eq_card sub
  simp only [V, L, card_product, card_univ, Fintype.card_bool] at bound card
  omega


private lemma low_fresh (h : Valid S b D H) (hx : x.2 ≠ 0)
    (hl : (colour S x, label D (prev x)) ∉ H) (he : label D x = x) :
    firstLow S D H x := by
  refine ⟨hx, hl, fun y hy hyx hc => ?_⟩
  have earlier : label D x ≠ label D y := by
    rw [he]
    exact fun eq => (lt_of_le_of_lt (label_le D y) hyx).ne (congrArg tick eq.symm)
  have earlier' : label D x ≠ label D (prev y) := by
    rw [he]
    exact fun eq => (lt_of_le_of_lt (label_le D (prev y))
      ((prev_lt hy).trans hyx)).ne (congrArg tick eq.symm)
  exact ⟨fun e => earlier ((h.forced x y hc hl).1 e),
    fun e => earlier' ((h.forced x y hc hl).2 e)⟩

private def extras (S : Script q) (D : Pattern r q) (H : Finset (Bool × Pos r q)) :=
  roots r q ∪ (visits S D H \ letters D)

/-- Each letter is either a starting letter, incident with a high vertex,
or introduced at a low first visit. Low first visits each use two ends. -/
private lemma extras_size (h : Valid S b D H) (hr : r ≤ 2) :
    (extras S D H).card ≤ 3*b + 4 := by
  have sub : letters D ⊆ (roots r q ∪ H.image Prod.snd) ∪ (visits S D H ∩ letters D) := by
    intro x hx
    have he := (mem_filter.mp hx).2
    by_cases hz : x.2 = 0
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hz⟩))
    by_cases hl : (colour S x, label D (prev x)) ∈ H
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨_, (h.symmetric x).mp hl, he⟩))
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, low_fresh h hz hl he⟩, hx⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have few := (card_union_le (roots r q) (H.image Prod.snd)).trans
    (Nat.add_le_add roots_card card_image_le)
  have count := card_sdiff_add_card_inter (visits S D H) (letters D)
  have use := visits_size h
  apply (card_union_le _ _).trans
  have sz := h.size
  have rt := roots_card (r := r) (q := q)
  omega

private def signCode (d : ℤ) : Fin 4 :=
  if d = -2 then 0 else if d = -1 then 1 else if d = 1 then 2 else 3

private lemma signCode_inj (S : Script q) (x y : Pos r q)
    (he : signCode (jump S x) = signCode (jump S y)) : jump S x = jump S y := by
  unfold jump at *
  rcases S.valid (prev x).2 with h|h|h|h <;>
    rcases S.valid (prev y).2 with g|g|g|g <;> norm_num [h, g, signCode] at he <;> rw [h, g]

private def table (S : Script q) (D : Pattern r q) (a : Bool × Pos r q) (d : Fin 4) :
    Option (Pos r q) :=
  if h : ∃ x : Pos r q, (colour S x, label D (prev x)) = a ∧ signCode (jump S x) = d
  then some (label D h.choose)
  else none

private def records (S : Script q) (D : Pattern r q) (H : Finset (Bool × Pos r q)) :=
  H.image fun a => (a, table S D a)

private def notes (S : Script q) (D : Pattern r q) (H : Finset (Bool × Pos r q)) :=
  (extras S D H).image fun x => (x, label D x)

private lemma table_hit (h : Valid S b D H) (x : Pos r q) :
    table S D (colour S x, label D (prev x)) (signCode (jump S x)) = some (label D x) := by
  have ex : ∃ y : Pos r q, (colour S y, label D (prev y)) = (colour S x, label D (prev x)) ∧
      signCode (jump S y) = signCode (jump S x) := ⟨x, rfl, rfl⟩
  rw [table, dite_eq_left ex]
  obtain ⟨eq, es⟩ := ex.choose_spec
  exact congrArg some (h.signed _ _ (congrArg Prod.fst eq) (signCode_inj S _ _ es)
    (congrArg Prod.snd eq))

variable {D' : Pattern r q} {H' : Finset (Bool × Pos r q)}

private lemma high_recover (h : Valid S b D H) (h' : Valid S b D' H')
    (hs : records S D H = records S D' H')
    (hx : (colour S x, label D (prev x)) ∈ H)
    (he : label D (prev x) = label D' (prev x)) : label D x = label D' x := by
  let a := (colour S x, label D (prev x))
  have m : (a, table S D a) ∈ records S D' H' := hs ▸ mem_image_of_mem _ hx
  obtain ⟨a', _, e⟩ := mem_image.mp m
  have ea : a' = a := congrArg Prod.fst e
  subst a'
  have et : table S D' a = table S D a := congrArg Prod.snd e
  have f := congrFun et (signCode (jump S x))
  unfold a at f
  rw [table_hit h, he, table_hit h'] at f
  exact Option.some.inj f.symm

private lemma extra_recover (hs : notes S D H = notes S D' H')
    (hx : x ∈ extras S D H) : label D x = label D' x := by
  have m : (x, label D x) ∈ notes S D' H' := hs ▸ mem_image_of_mem _ hx
  obtain ⟨y, _, e⟩ := mem_image.mp m
  have ea : y = x := congrArg Prod.fst e
  subst y
  exact (congrArg Prod.snd e).symm

/-- If a low prior edge has already appeared, its other endpoint is known.
At a first visit, an unrecorded label must be the new position itself. -/
private lemma recover_at (h : Valid S b D H) (h' : Valid S b D' H')
    (hs : records S D H = records S D' H') (hn : notes S D H = notes S D' H')
    (ih : ∀ y, tick y < tick x → label D y = label D' y) :
    label D x = label D' x := by
  by_cases hz : x.2 = 0
  · exact extra_recover hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hz⟩))
  have hp := ih _ (prev_lt hz)
  by_cases big : (colour S x, label D (prev x)) ∈ H
  · exact high_recover h h' hs big hp
  by_cases big' : (colour S x, label D' (prev x)) ∈ H'
  · exact (high_recover h' h hs.symm big' hp.symm).symm
  by_cases low : firstLow S D H x
  · have low' : firstLow S D' H' x := by
      refine ⟨hz, big', fun y hy hyx hc => ?_⟩
      rw [← hp, ← ih _ hyx, ← ih _ ((prev_lt hy).trans hyx)]
      exact low.2.2 y hy hyx hc
    by_cases old : x ∉ letters D
    · exact extra_recover hn (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, low⟩, old⟩))
    by_cases old' : x ∉ letters D'
    · exact (extra_recover hn.symm (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, low'⟩, old'⟩))).symm
    exact (mem_filter.mp (not_not.mp old)).2.trans (mem_filter.mp (not_not.mp old')).2.symm
  · by_contra contra
    apply low
    refine ⟨hz, big, fun y hy hyx hc => ?_⟩
    have ht := ih _ hyx
    have hpy := ih _ ((prev_lt hy).trans hyx)
    obtain ⟨hf, hr⟩ := h.forced x y hc big
    obtain ⟨hf', hr'⟩ := h'.forced x y hc big'
    constructor
    · intro e
      exact contra ((hf e).trans (ht.trans (hf' (hp.symm.trans (e.trans hpy))).symm))
    · intro e
      exact contra ((hr e).trans (hpy.trans (hr' (hp.symm.trans (e.trans ht))).symm))

private lemma recover (h : Valid S b D H) (h' : Valid S b D' H')
    (hs : records S D H = records S D' H') (hn : notes S D H = notes S D' H') :
    D = D' := by
  have eq (x : Pos r q) : label D x = label D' x := by
    induction x using (measure tick).wf.induction with
    | h x ih => exact recover_at h h' hs hn ih
  apply Setoid.ext
  intro x y
  rw [← label_eq, ← label_eq, eq x, eq y]


/-- Pack a set of at most k records in a fixed-size array by padding
unused slots with none. The enumeration need not have any canonicity. -/
private def pack {T : Type} (k : ℕ) (U : Finset T) (i : Fin k) : Option T :=
  if h : i.val < U.card then some (U.equivFin.symm ⟨i.val, h⟩).val else none

private lemma packed {T : Type} {k : ℕ} (U : Finset T) (hu : U.card ≤ k) (x : T) :
    x ∈ U ↔ ∃ i, pack k U i = some x := by
  constructor
  · intro hx
    let a := U.equivFin ⟨x,hx⟩
    refine ⟨⟨a.val, lt_of_lt_of_le a.isLt hu⟩, ?_⟩
    rw [pack, dite_eq_left a.isLt]
    simp [a]
  · rintro ⟨i,hi⟩
    unfold pack at hi
    split at hi
    · rename_i h
      rw [← Option.some.inj hi]
      exact (U.equivFin.symm ⟨i.val,h⟩).property
    · contradiction

private lemma pack_eq {T : Type} {k : ℕ} {U V : Finset T} (hu : U.card ≤ k)
    (hv : V.card ≤ k) (he : pack k U = pack k V) : U = V := by
  ext x
  rw [packed U hu, packed V hv, he]

private lemma record_base {a q : ℕ} (ha : a ≤ 2*q) (hq : 0 < q) :
    2*a*(a+1)^4 + 1 ≤ (8*q)^5 := by
  have h : 1 ≤ (a+1)^4 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (2*a + 1) * (a+1)^4 := by rw [add_mul, one_mul]; omega
    _ ≤ (8*q) * (8*q)^4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [pow_succ _ 4, Nat.mul_comm]

private lemma note_base {a q : ℕ} (ha : a ≤ 2*q) (hq : 0 < q) :
    a*a + 1 ≤ (8*q)^2 := by
  calc
    _ ≤ (a+1)^2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

/-- There are at most 6b high incidences, each with four possible jump
types. There are at most 3b+4 exceptions including the initial letters.
This gives 36b+8 scalar positions, at most 44b for positive excess. -/
theorem branch_count (S : Script q) (hr : r ≤ 2) (hb : 0 < b) (T : Finset (Pattern r q))
    (hv : ∀ D ∈ T, ∃ H, Valid S b D H) : T.card ≤ (8*q)^(44*b) := by
  let ends (d : T) := (hv d.val d.property).choose
  have h (d : T) : Valid S b d.val (ends d) := (hv d.val d.property).choose_spec
  let code (d : T) :=
    (pack (6*b) (records S d.val (ends d)), pack (3*b+4) (notes S d.val (ends d)))
  have inj : Function.Injective code := by
    intro d f he
    have hrec (d : T) : (records S d.val (ends d)).card ≤ 6*b :=
      card_image_le.trans (h d).size
    have hnotes (d : T) : (notes S d.val (ends d)).card ≤ 3*b + 4 :=
      card_image_le.trans (extras_size (h d) hr)
    exact Subtype.ext (recover (h d) (h f)
      (pack_eq (hrec d) (hrec f) (congrArg Prod.fst he))
      (pack_eq (hnotes d) (hnotes f) (congrArg Prod.snd he)))
  have bound := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fin, Pos] at bound
  have ha := Nat.mul_le_mul_right q hr
  have hq := NeZero.pos q
  apply bound.trans
  calc
    _ ≤ ((8*q)^5)^(6*b) * ((8*q)^2)^(3*b+4) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (record_base ha hq) _)
        (Nat.pow_le_pow_left (note_base ha hq) _)
    _ = (8*q)^(36*b + 8) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Six.NestBranch
