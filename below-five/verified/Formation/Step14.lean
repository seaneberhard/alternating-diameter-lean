import Formation.Step13
import Improved.Trial
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Reduction.Laws

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CycleRead.lean -/
/-!
## Recovering a pair of commuters and a conjugate from a masked product

Paper, lines 93–174. The tests can depend only on the observations available at
their respective stages. The probability input is a lower bound on the mean
number of letters read correctly by *both* tests. No independence of letters
or uniformity of the mask distribution is required for this part.
-/

noncomputable section

namespace Six.CycleRead

open Equiv Finset

variable {α : Type*}

abbrev Masks (α : Type*) := Perm α × Perm α
abbrev Triple (α : Type*) := Perm α × Perm α × Perm α

/-- The masks are ordered as W, V₀. The triple is ordered as a, c, v. -/
def word (m : Masks α) (t : Triple α) : Perm α :=
  t.1 * m.2 * t.2.1 * (m.1 * t.2.2 * m.1⁻¹)

/-- The first test uses V₀ and Z, the second uses Z(V₀c)⁻¹.
Both tests must accept precisely the correct image of the letter. -/
def reads (first : Perm α → Perm α → α → α → Prop)
    (second : Perm α → α → α → Prop) (m : Masks α) (t : Triple α) (x : α) : Prop :=
  (∀ y, first m.2 (word m t) x y ↔ y = t.2.1 x) ∧
    (∀ y, second (word m t * (m.2 * t.2.1)⁻¹) x y ↔ y = t.1 x)

section Tests
open Function

/-- Lemma used in the definition of Q (paper, line 112). -/
theorem period_commutes {w c : Perm α} (hc : c * w = w * c) (x : α) :
    minimalPeriod w (c x) = minimalPeriod w x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro i
  change w^[i] (c x) = c x ↔ w^[i] x = x
  have h : c ((w ^ i) x) = (w ^ i) (c x) :=
    congrArg (fun f : Perm α => f x) (Commute.pow_right hc i).eq
  rw [← Perm.coe_pow, ← h, c.injective.eq_iff]

def segment [DecidableEq α] (w : Perm α) (T : ℕ) (x : α) : Finset α :=
  (range T).image fun i => (w ^ i) x

/-- There is no dependence on which representative was chosen for dx.
A wrong image gives a disagreement at every letter of the segment. -/
theorem segment_agree_iff [DecidableEq α] {w c d : Perm α} {T : ℕ} {x z : α}
    (hc : c * w = w * c) (hd : d * w = w * d) (hz : z ∈ segment w T x) :
    c z = d z ↔ c x = d x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  have comm {a : Perm α} (ha : a * w = w * a) : a ((w ^ i) x) = (w ^ i) (a x) :=
    congrArg (fun f : Perm α => f x) (Commute.pow_right ha i).eq
  rw [comm hc, comm hd, (w ^ i).injective.eq_iff]

/-- Q(x,y) in the first reading. -/
def matched (w : Perm α) (N : ℕ) (x y : α) : Prop :=
  minimalPeriod w x = minimalPeriod w y ∧ minimalPeriod w x ≤ N

/-- The score at a pair A,B is the cardinality of this set. Index i
in range T represents the shift i+1. -/
def hits (w : Perm α) (N T : ℕ) (V₀ Z : Perm α) (A B : α) : Finset ℕ := by
  classical
  exact (range T).filter fun i =>
    matched w N (V₀⁻¹ ((w ^ (i+1)) A)) (Z⁻¹ ((w ^ (i+1)) B))

/-- Remove the unknown commuter a from the second coordinate and absorb c
into the mask in the first coordinate (paper, lines 122–126). -/
theorem hits_transport {w a c : Perm α} (ha : a * w = w * a) (hc : c * w = w * c)
    (N T : ℕ) (V₀ σ : Perm α) (A B' : α) :
    hits w N T V₀ (a * V₀ * c * σ) A (a B') =
      hits w N T (V₀ * c) (V₀ * c * σ) A B' := by
  classical
  ext i
  have ha' : (w ^ (i+1)) (a B') = a ((w ^ (i+1)) B') :=
    congrArg (fun f : Perm α => f B') (Commute.pow_right ha (i+1)).eq.symm
  have hc' : c⁻¹ * w = w * c⁻¹ := (Commute.inv_left hc).eq
  simp only [hits, mem_filter, matched, ha', mul_inv_rev, Perm.mul_apply,
    Perm.coe_inv, Equiv.symm_apply_apply]
  have hp (x : α) : minimalPeriod w (c.symm x) = minimalPeriod w x :=
    period_commutes hc' x
  simp only [hp]

/-- Test of the image of x under c, paper lines 114–121. The integer b
stands for the ceiling of the real score threshold. -/
def firstTest [DecidableEq α] (C : Finset (Perm α)) (w : Perm α) (N T h b : ℕ)
    (V₀ Z : Perm α) (x y : α) : Prop :=
  ∃ d ∈ C, d x = y ∧ ∃ E ⊆ segment w T x, 3*h + 12 ≤ E.card ∧
    (∀ z ∈ E, T < minimalPeriod w (V₀ (d z)) ∧ matched w N (V₀ (d z)) (Z z) ∧
      b ≤ (hits w N T V₀ Z (V₀ (d z)) (Z z)).card) ∧
    ∀ z ∈ E, ∀ z' ∈ E, z ≠ z' →
      ¬w.SameCycle (V₀ (d z)) (V₀ (d z')) ∧ ¬w.SameCycle (Z z) (Z z')

/-- The exact-agreement test after decoding c, paper line 170. -/
def secondTest [DecidableEq α] (C : Finset (Perm α)) (w : Perm α) (T : ℕ)
    (R : Perm α) (x y : α) : Prop :=
  ∃ d ∈ C, d x = y ∧ 12 ≤ ((segment w T x).filter fun z => R z = d z).card

end Tests

section Disjoint

open Classical

/-- Each chosen pair rules out at most three indices. The relation may be
equality of vertices or membership of the same cycle (lines 140–147). -/
theorem disjoint_pairs {ι β : Type*} {R : β → β → Prop} (hr : Equivalence R)
    (A B : ι → β) {E : Finset ι}
    (ha : ∀ i ∈ E, ∀ j ∈ E, R (A i) (A j) → i = j)
    (hb : ∀ i ∈ E, ∀ j ∈ E, R (B i) (B j) → i = j)
    {k : ℕ} (hk : 3 * k ≤ E.card) :
    ∃ F ⊆ E, F.card = k ∧ ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬R (A i) (B j) := by
  induction k generalizing E with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨a,he⟩ := card_pos.mp (show 0 < E.card by omega)
    let L := E.filter fun i => R (A i) (B a)
    let H := E.filter fun i => R (B i) (A a)
    have bound (f : ι → β) (hf : ∀ i ∈ E, ∀ j ∈ E, R (f i) (f j) → i = j)
        (b : β) : (E.filter fun i => R (f i) b).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      exact hf i hi j hj (hr.trans hi' (hr.symm hj'))
    have hl : L.card ≤ 1 := bound A ha _
    have hh : H.card ≤ 1 := bound B hb _
    let D := insert a (L ∪ H)
    have hd : D.card ≤ 3 :=
      (card_insert_le _ _).trans (by have := card_union_le L H; omega)
    have hs : E \ D ⊆ E := sdiff_subset
    obtain ⟨F,hF,hkF,hcross⟩ := ih (E := E \ D)
      (fun i hi j hj => ha i (hs hi) j (hs hj))
      (fun i hi j hj => hb i (hs hi) j (hs hj))
      (by have := card_le_card_sdiff_add_card (s := E) (t := D); omega)
    have out {j} (hj : j ∈ F) : j ∉ D := (mem_sdiff.mp (hF hj)).2
    have han : a ∉ F := fun h => out h (mem_insert_self _ _)
    refine ⟨insert a F, insert_subset he (hF.trans hs), by rw [card_insert_of_notMem han,hkF], ?_⟩
    intro i hi j hj hij h
    rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
    · exact hij rfl
    · exact out hj' (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hs (hF hj'),hr.symm h⟩)))
    · exact out hi' (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hs (hF hi'),h⟩)))
    · exact hcross i hi' j hj' hij h

/-- The four disjoint arrows needed for a wrong candidate. -/
def fourArrows (w σ : Perm α) (T : ℕ) (x : α) (c d : Perm α) : Prop :=
  ∃ F ⊆ segment w T x, F.card = 4 ∧
    (∀ z ∈ F, d z = c (σ z)) ∧ ∀ z ∈ F, ∀ z' ∈ F, z ≠ σ z'

theorem four_arrows {w σ c d : Perm α} {T : ℕ} {x : α}
    (hc : c * w = w * c) (hd : d * w = w * d) (wrong : d x ≠ c x)
    {E : Finset α} (hE : E ⊆ segment w T x) (big : 12 ≤ E.card)
    (coincide : ∀ z ∈ E, d z = c (σ z)) :
    fourArrows w σ T x c d := by
  obtain ⟨F,hF,hcard,hdis⟩ := disjoint_pairs (R := Eq) ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
    id σ (E := E) (fun _ _ _ _ h => h) (fun _ _ _ _ h => σ.injective h) (k := 4) big
  refine ⟨F,hF.trans hE,hcard,fun z hz => coincide z (hF hz),?_⟩
  intro z hz z' hz' he
  by_cases e : z = z'
  · subst z'
    exact wrong ((segment_agree_iff hd hc (hE (hF hz))).mp
      ((coincide z (hF hz)).trans (congrArg c he.symm)))
  exact hdis z hz z' hz' e he

/-- A false positive in the second test gives a four-arrow witness for
ρ = VσV⁻¹ (paper, line 170). -/
theorem wrong_second {C : Finset (Perm α)} {w a ρ : Perm α} {T : ℕ} {x y : α}
    (comm : ∀ d ∈ C, d * w = w * d) (ha : a ∈ C)
    (wrong : y ≠ a x) (pass : secondTest C w T (a * ρ) x y) :
    ∃ d ∈ C, d x = y ∧ fourArrows w ρ T x a d := by
  obtain ⟨d,hd,rfl,pass⟩ := pass
  refine ⟨d,hd,rfl,four_arrows (comm a ha) (comm d hd) wrong (filter_subset _ _) pass ?_⟩
  exact fun z hz => (mem_filter.mp hz).2.symm

/-- Either the wrong image creates four disjoint coincidences or one can
choose h noncoincident passing rows with pairwise disjoint pairs of cycles.
Here V = V₀c, so the second cycle starts at Vσz after removing a. -/
theorem wrong_first {C : Finset (Perm α)} {w a c σ V₀ : Perm α}
    {N T h b : ℕ} {x y : α} (comm : ∀ d ∈ C, d * w = w * d) (ha : a ∈ C) (hc : c ∈ C)
    (wrong : y ≠ c x) (pass : firstTest C w N T h b V₀ (a * V₀ * c * σ) x y) :
    ∃ d ∈ C, d x = y ∧ (fourArrows w σ T x c d ∨
      ∃ F ⊆ segment w T x, F.card = h ∧
        (∀ z ∈ F, d z ≠ c (σ z) ∧ T < Function.minimalPeriod w (V₀ (d z)) ∧
          matched w N (V₀ (d z)) (V₀ (c (σ z))) ∧
          b ≤ (hits w N T (V₀ * c) (V₀ * c * σ) (V₀ (d z)) (V₀ (c (σ z)))).card) ∧
        ∀ z ∈ F, ∀ z' ∈ F, z ≠ z' →
          ¬w.SameCycle (V₀ (d z)) (V₀ (d z')) ∧
          ¬w.SameCycle (V₀ (c (σ z))) (V₀ (c (σ z'))) ∧
          ¬w.SameCycle (V₀ (d z)) (V₀ (c (σ z')))) := by
  obtain ⟨d,hd,rfl,E,he,large,score,pairs⟩ := pass
  refine ⟨d,hd,rfl,?_⟩
  let L := E.filter fun z => d z = c (σ z)
  by_cases hl : 12 ≤ L.card
  · exact Or.inl (four_arrows (comm c hc) (comm d hd) wrong
      ((filter_subset _ _).trans he) hl (fun z hz => (mem_filter.mp hz).2))
  right
  let A (z : α) := V₀ (d z)
  let B (z : α) := V₀ (c (σ z))
  have hA : ∀ z ∈ E, ∀ z' ∈ E, w.SameCycle (A z) (A z') → z = z' := by
    intro z hz z' hz' hh
    exact by_contra fun hne => (pairs z hz z' hz' hne).1 hh
  have hB : ∀ z ∈ E, ∀ z' ∈ E, w.SameCycle (B z) (B z') → z = z' := by
    intro z hz z' hz' hh
    by_contra hne
    apply (pairs z hz z' hz' hne).2
    have hj := hh.conj (g := a)
    rw [comm a ha, mul_inv_cancel_right] at hj
    exact hj
  have hs : E \ L ⊆ E := sdiff_subset
  obtain ⟨F,hF,hk,hcross⟩ := disjoint_pairs (Perm.SameCycle.equivalence w) A B (E := E \ L)
    (fun z hz z' hz' => hA z (hs hz) z' (hs hz'))
    (fun z hz z' hz' => hB z (hs hz) z' (hs hz'))
    (k := h) (by have := card_le_card_sdiff_add_card (s := E) (t := L); omega)
  have sub := hF.trans hs
  refine ⟨F,sub.trans he,hk,?_,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := score z (sub hz)
    have hn : d z ≠ c (σ z) := fun h => (mem_sdiff.mp (hF hz)).2 (mem_filter.mpr ⟨sub hz,h⟩)
    refine ⟨hn,h₁,?_,?_⟩
    · change matched w N (A z) (a (B z)) at h₂
      unfold matched at h₂
      rw [period_commutes (comm a ha)] at h₂
      exact h₂
    · change b ≤ (hits w N T V₀ (a * V₀ * c * σ) (A z) (a (B z))).card at h₃
      rw [hits_transport (comm a ha) (comm c hc)] at h₃
      exact h₃
  · exact fun z hz z' hz' hne =>
      ⟨fun h => hne (hA z (sub hz) z' (sub hz') h),
       fun h => hne (hB z (sub hz) z' (sub hz') h), hcross z hz z' hz' hne⟩

end Disjoint

section Matching

open Classical

variable {ι β : Type*}

private theorem one_fiber {E : Finset ι} {A : ι → β} (ha : Set.InjOn A E)
    (b : β) : (E.filter fun i => A i = b).card ≤ 1 :=
  card_le_one.mpr fun _ hi _ hj =>
    ha (mem_filter.mp hi).1 (mem_filter.mp hj).1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- Greedily colour a family of directed edges with at most one incoming
and one outgoing edge per vertex. Parallel edges in opposite directions
are allowed. -/
theorem three_colours (E : Finset ι) {A B : ι → β}
    (ha : Set.InjOn A E) (hb : Set.InjOn B E) (hn : ∀ i ∈ E, A i ≠ B i) :
    ∃ f : ι → Fin 3, ∀ i ∈ E, ∀ j ∈ E, A i = B j → f i ≠ f j := by
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a E he ih =>
    have sub : (E : Set ι) ⊆ ↑(insert a E) := fun _ hi => mem_insert_of_mem hi
    obtain ⟨f,hf⟩ := ih (ha.mono sub) (hb.mono sub) (fun i hi => hn i (sub hi))
    let D := (E.filter fun i => A i = B a) ∪ (E.filter fun i => B i = A a)
    have bd : (D.image f).card < (univ : Finset (Fin 3)).card := by
      rw [card_fin]
      exact lt_of_le_of_lt (card_image_le.trans ((card_union_le _ _).trans
        (Nat.add_le_add (one_fiber (ha.mono sub) _) (one_fiber (hb.mono sub) _)))) (by decide)
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card bd
    let g (i : ι) := if i = a then c else f i
    have ga : g a = c := by simp [g]
    have ge {i} (hi : i ∈ E) : g i = f i := by
      have hn : i ≠ a := fun h => he (h ▸ hi)
      simp [g,hn]
    refine ⟨g,?_⟩
    intro i hi j hj h
    rcases mem_insert.mp hi with hia | hi' <;> rcases mem_insert.mp hj with hja | hj'
    · subst i j
      exact (hn a (mem_insert_self _ _) h).elim
    · subst i
      rw [ga, ge hj']
      intro e
      exact hc (mem_image.mpr ⟨j,mem_union_right _ (mem_filter.mpr ⟨hj',h.symm⟩),e.symm⟩)
    · subst j
      rw [ge hi', ga]
      intro e
      exact hc (mem_image.mpr ⟨i,mem_union_left _ (mem_filter.mpr ⟨hi',h⟩),e⟩)
    · rw [ge hi',ge hj']
      exact hf i hi' j hj' h

/-- If the colouring is fixed before the hits are seen, one colour class
still has the required excess. The allowance 2 pays for discarded edges. -/
private theorem heavy_colour [DecidableEq ι] {E H : Finset ι} (f : ι → Fin 3)
    (few : (H \ E).card ≤ 2) {p d : ℝ}
    (score : (E.card : ℝ) * p + 2 + 3*d < H.card) :
    ∃ c : Fin 3, ((E.filter fun i => f i = c).card : ℝ) * p + d <
      ((E.filter fun i => f i = c) ∩ H).card := by
  by_contra! h
  have up := sum_le_sum (s := (univ : Finset (Fin 3))) (fun c _ => h c)
  have card (X : Finset ι) :
      ∑ c : Fin 3, (↑(X.filter fun i => f i = c).card : ℝ) = X.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := X) (t := univ) (f := f)
      (fun i _ => mem_univ _)).symm
  have inter (c : Fin 3) :
      (E.filter fun i => f i = c) ∩ H = ((H ∩ E).filter fun i => f i = c) := by
    ext j
    simp [and_comm,and_left_comm,and_assoc]
  simp only [inter, sum_add_distrib, ← sum_mul, card, sum_const, card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at up
  have eq : ((H \ E).card : ℝ) + (H ∩ E).card = H.card := by
    exact_mod_cast card_sdiff_add_card_inter H E
  have h2 : ((H \ E).card : ℝ) ≤ 2 := by exact_mod_cast few
  linarith only [up,eq,h2,score]

/-- For a conditioned pair A,B, construct three matchings before observing
any hits (paper, lines 151–153). Each matching avoids both starting points.
The last conclusion applies to d = λ/7 once 2+3d < λ/2. -/
theorem shifted_matchings (w : Perm α) (T : ℕ) (A B : α)
    (ha : T < Function.minimalPeriod w A) (hb : T < Function.minimalPeriod w B)
    (hne : A ≠ B) :
    ∃ F : Fin 3 → Finset ℕ,
      (∀ c, F c ⊆ range T ∧
        (∀ i ∈ F c, (w ^ (i+1)) A ≠ A ∧ (w ^ (i+1)) A ≠ B ∧
          (w ^ (i+1)) B ≠ A ∧ (w ^ (i+1)) B ≠ B) ∧
        Set.InjOn (fun i : ℕ => (w ^ (i+1)) A) (F c) ∧
        Set.InjOn (fun i : ℕ => (w ^ (i+1)) B) (F c) ∧
        ∀ i ∈ F c, ∀ j ∈ F c, (w ^ (i+1)) A ≠ (w ^ (j+1)) B) ∧
      ∀ H ⊆ range T, ∀ p d : ℝ, 0 ≤ p → (T : ℝ) * p + 2 + 3*d < H.card →
        ∃ c, ((F c).card : ℝ) * p + d < (F c ∩ H).card := by
  let L (x : α) (i : ℕ) := (w ^ (i+1)) x
  have eq {x : α} (hx : T < Function.minimalPeriod w x) {i j : ℕ}
      (hi : i ≤ T) (hj : j ≤ T) (h : (w ^ i) x = (w ^ j) x) : i = j := by
    rw [Perm.coe_pow,Perm.coe_pow] at h
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (hi.trans_lt hx) (hj.trans_lt hx)).mp h
  have inj {x : α} (hx : T < Function.minimalPeriod w x) :
      Set.InjOn (L x) (range T) :=
    fun _ hi _ hj h => Nat.succ.inj (eq hx (mem_range.mp hi) (mem_range.mp hj) h)
  have miss {x : α} (hx : T < Function.minimalPeriod w x) (i) (hi : i ∈ range T) :
      L x i ≠ x := by
    intro h
    have hn := eq hx (i := i+1) (j := 0) (mem_range.mp hi) (Nat.zero_le _) (by simpa [L] using h)
    omega
  let D := ((range T).filter fun i => L A i = B) ∪ ((range T).filter fun i => L B i = A)
  let E := range T \ D
  have hd : D.card ≤ 2 := (card_union_le _ _).trans
    (Nat.add_le_add (one_fiber (inj ha) B) (one_fiber (inj hb) A))
  have hs : E ⊆ range T := sdiff_subset
  obtain ⟨f,hf⟩ := three_colours E ((inj ha).mono hs) ((inj hb).mono hs)
    (fun i _ h => hne ((w ^ (i+1)).injective h))
  refine ⟨fun c => E.filter fun i => f i = c,?_,?_⟩
  · intro c
    have sub := (filter_subset (fun i => f i = c) E).trans hs
    refine ⟨sub,?_,(inj ha).mono sub,(inj hb).mono sub,?_⟩
    · intro i hi
      have out : i ∉ D := (mem_sdiff.mp (mem_filter.mp hi).1).2
      exact ⟨miss ha i (sub hi),
        fun h => out (mem_union_left _ (mem_filter.mpr ⟨sub hi,h⟩)),
        fun h => out (mem_union_right _ (mem_filter.mpr ⟨sub hi,h⟩)),miss hb i (sub hi)⟩
    · intro i hi j hj h
      exact hf i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · intro H hH p d hp hscore
    have few : H \ E ⊆ D := by
      intro i hi
      by_contra h
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨hH (mem_sdiff.mp hi).1,h⟩)
    have size : (E.card : ℝ) ≤ T := by exact_mod_cast (card_le_card hs).trans (card_range T).le
    have score : (E.card : ℝ) * p + 2 + 3*d < H.card := by
      linarith only [hscore,mul_le_mul_of_nonneg_right size hp]
    obtain ⟨c,hc⟩ := heavy_colour (E := E) (H := H) f ((card_le_card few).trans hd)
      (p := p) (d := d) score
    exact ⟨c,hc⟩

end Matching

variable [Fintype α]

def letters (first : Perm α → Perm α → α → α → Prop)
    (second : Perm α → α → α → Prop) (m : Masks α) (t : Triple α) : Finset α := by
  classical
  exact univ.filter (reads first second m t)

@[simp]
theorem mem_letters {first : Perm α → Perm α → α → α → Prop}
    {second : Perm α → α → α → Prop} {m : Masks α} {t : Triple α} {x : α} :
    x ∈ letters first second m t ↔ reads first second m t x := by
  classical
  simp [letters]

variable [DecidableEq α]

/-- Separation is needed only on differences of two members of the smaller
centraliser. The factor 5 comes from twice the 3/5 threshold minus 1. -/
def Separated (C : Finset (Perm α)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
    5 * (univ.filter fun x => (a⁻¹ * b) x = x).card ≤ Fintype.card α

private theorem agree {C : Finset (Perm α)} (sep : Separated C)
    {a b : Perm α} (ha : a ∈ C) (hb : b ∈ C) {I : Finset α}
    (big : Fintype.card α < 5 * I.card) (h : ∀ x ∈ I, a x = b x) : a = b := by
  by_contra hne
  have hs : I ⊆ univ.filter fun x => (a⁻¹ * b) x = x := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, Perm.inv_eq_iff_eq.mpr (h x hx).symm⟩
  exact big.not_ge ((Nat.mul_le_mul_left 5 (card_le_card hs)).trans (sep a ha b hb hne))

/-- Pointwise decoding, paper lines 170–172. First recover c, so that the
input to the second test agrees, then recover a and cancel to obtain v. -/
theorem recover {C : Finset (Perm α)} (sep : Separated C)
    {first : Perm α → Perm α → α → α → Prop}
    {second : Perm α → α → α → Prop} {m : Masks α} {t u : Triple α}
    (ha : t.1 ∈ C) (hc : t.2.1 ∈ C) (hb : u.1 ∈ C) (hd : u.2.1 ∈ C)
    (ht : 3 * Fintype.card α < 5 * (letters first second m t).card)
    (hu : 3 * Fintype.card α < 5 * (letters first second m u).card)
    (hz : word m t = word m u) : t = u := by
  let I := letters first second m t ∩ letters first second m u
  have hI : Fintype.card α < 5 * I.card := by
    have h1 := card_union_add_card_inter (letters first second m t) (letters first second m u)
    have h2 := card_le_univ (letters first second m t ∪ letters first second m u)
    unfold I
    omega
  have hcu : t.2.1 = u.2.1 := by
    apply agree sep hc hd hI
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
    have pass := ((mem_letters.mp hx₁).1 (t.2.1 x)).mpr rfl
    rw [hz] at pass
    exact ((mem_letters.mp hx₂).1 _).mp pass
  have hau : t.1 = u.1 := by
    apply agree sep ha hb hI
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
    have pass := ((mem_letters.mp hx₁).2 (t.1 x)).mpr rfl
    rw [hz,hcu] at pass
    exact ((mem_letters.mp hx₂).2 _).mp pass
  unfold word at hz
  rw [hcu,hau] at hz
  have hv : t.2.2 = u.2.2 := mul_left_cancel (mul_right_cancel (mul_left_cancel hz))
  exact Prod.ext hau (Prod.ext hcu hv)

section Averaging

variable {ι κ : Type*} {M : Finset ι} {q : ι → ℝ}

/-- A mean of at least 4/5 gives probability at least 1/2 of exceeding 3/5. -/
theorem many_masks {n : ℕ} (hn : 0 < n) (hpos : ∀ m ∈ M, 0 ≤ q m)
    (k : ι → ℕ) (cap : ∀ m ∈ M, k m ≤ n)
    (mean : 4 * (n : ℝ) * (∑ m ∈ M, q m) ≤ 5 * ∑ m ∈ M, q m * k m) :
    (∑ m ∈ M, q m) ≤ 2 * ∑ m ∈ M with 3 * n < 5 * k m, q m := by
  have up : 5 * (∑ m ∈ M, q m * k m) ≤
      3 * (n : ℝ) * (∑ m ∈ M, q m) +
        2 * (n : ℝ) * (∑ m ∈ M with 3 * n < 5 * k m, q m) := by
    rw [sum_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    split
    · have h : (k m : ℝ) ≤ n := by exact_mod_cast cap m hm
      linarith only [mul_le_mul_of_nonneg_left h (hpos m hm)]
    · next h =>
        have h' : 5 * (k m : ℝ) ≤ 3 * n := by exact_mod_cast le_of_not_gt h
        linarith only [mul_le_mul_of_nonneg_left h' (hpos m hm)]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast hn)
  linarith only [mean,up]

/-- Swap sums over masks and triples, charging an injective image per mask. -/
theorem average_card {δ : Type*} {T : Finset κ} {D : Finset δ}
    (hpos : ∀ m ∈ M, 0 ≤ q m) (hmass : 0 < ∑ m ∈ M, q m)
    (P : ι → κ → Prop) [∀ m t, Decidable (P m t)] (E : ι → κ → δ)
    (often : ∀ t ∈ T, (∑ m ∈ M, q m) ≤ 2 * ∑ m ∈ M with P m t, q m)
    (maps : ∀ m ∈ M, ∀ t ∈ T, E m t ∈ D)
    (inj : ∀ m ∈ M, ∀ t ∈ T, ∀ u ∈ T, P m t → P m u → E m t = E m u → t = u) :
    T.card ≤ 2 * D.card := by
  have hcard (m : ι) (hm : m ∈ M) : (T.filter (P m)).card ≤ D.card := by
    refine card_le_card_of_injOn (E m) ?_ ?_
    · exact fun t ht => maps m hm t (mem_filter.mp ht).1
    · exact fun t ht u hu => inj m hm t (mem_filter.mp ht).1 u (mem_filter.mp hu).1
        (mem_filter.mp ht).2 (mem_filter.mp hu).2
  have h : (T.card : ℝ) * (∑ m ∈ M, q m) ≤ (2 * D.card : ℝ) * (∑ m ∈ M, q m) := by
    calc
      _ = ∑ _t ∈ T, ∑ m ∈ M, q m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, 2 * ∑ m ∈ M with P m t, q m := sum_le_sum often
      _ = 2 * ∑ m ∈ M, (↑(T.filter (P m)).card : ℝ) * q m := by
        simp only [← mul_sum, sum_filter]
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun m _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ 2 * ∑ m ∈ M, (D.card : ℝ) * q m := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard m hm) (hpos m hm)
      _ = _ := by rw [← mul_sum, mul_assoc]
  exact_mod_cast le_of_mul_le_mul_right h hmass

end Averaging

/-- The masked word inequality (paper, lines 93–174). Apply with C the
commuters of radius 6s, U the conjugates, D the ball of radius 12s+2t+4r,
and q the product law on mask pairs. The remaining probabilistic input is
the expected number of common correct letters for each triple. -/
theorem read_card [Nonempty α] {C U D : Finset (Perm α)}
    (sep : Separated C) {M : Finset (Masks α)} {q : Masks α → ℝ}
    (hpos : ∀ m ∈ M, 0 ≤ q m) (hmass : 0 < ∑ m ∈ M, q m)
    (first : Perm α → Perm α → α → α → Prop)
    (second : Perm α → α → α → Prop)
    (maps : ∀ m ∈ M, ∀ a ∈ C, ∀ c ∈ C, ∀ v ∈ U, word m (a,c,v) ∈ D)
    (mean : ∀ a ∈ C, ∀ c ∈ C, ∀ v ∈ U,
      4 * (Fintype.card α : ℝ) * (∑ m ∈ M, q m) ≤
        5 * ∑ m ∈ M, q m * (letters first second m (a,c,v)).card) :
    C.card ^ 2 * U.card ≤ 2 * D.card := by
  classical
  let T := C ×ˢ C ×ˢ U
  let P (m : Masks α) (t : Triple α) :=
    3 * Fintype.card α < 5 * (letters first second m t).card
  have size : C.card ^ 2 * U.card = T.card := by
    simp only [T,card_product,pow_two,mul_assoc]
  rw [size]
  refine average_card hpos hmass P word ?_ ?_ ?_
  · rintro ⟨a,c,v⟩ ht
    simp only [T,mem_product] at ht
    exact many_masks Fintype.card_pos hpos (fun m => (letters first second m (a,c,v)).card)
      (fun _ _ => card_le_univ _) (mean a ht.1 c ht.2.1 v ht.2.2)
  · rintro m hm ⟨a,c,v⟩ ht
    simp only [T,mem_product] at ht
    exact maps m hm a ht.1 c ht.2.1 v ht.2.2
  · intro m _ t ht u hu
    simp only [T,mem_product] at ht hu
    exact recover (first := first) (second := second) (m := m) (t := t) (u := u)
      sep ht.1 ht.2.1 hu.1 hu.2.1

section Probability

open Classical Function

variable {M : Finset (Masks α)} {q : Masks α → ℝ}

/-- Unnormalised probability of an event under the given law on masks. -/
def mass (M : Finset (Masks α)) (q : Masks α → ℝ) (P : Masks α → Prop) : ℝ :=
  ∑ m ∈ M with P m, q m

omit [Fintype α] [DecidableEq α] in
private theorem joint (hpos : ∀ m ∈ M, 0 ≤ q m) (P Q : Masks α → Prop)
    (hP : 19 * (∑ m ∈ M, q m) ≤ 20 * mass M q P)
    (hQ : 19 * (∑ m ∈ M, q m) ≤ 20 * mass M q Q) :
    9 * (∑ m ∈ M, q m) ≤ 10 * mass M q (fun m => P m ∧ Q m) := by
  have bound : mass M q P + mass M q Q ≤
      (∑ m ∈ M, q m) + mass M q (fun m => P m ∧ Q m) := by
    simp only [mass,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    by_cases hp : P m <;> by_cases hq : Q m <;> simp [hp,hq,hpos m hm]
  linarith only [bound,hP,hQ]

omit [DecidableEq α] in
private theorem mean_letters (hpos : ∀ m ∈ M, 0 ≤ q m)
    {G : Finset α} (hg : 9 * Fintype.card α ≤ 10 * G.card)
    {first : Perm α → Perm α → α → α → Prop}
    {second : Perm α → α → α → Prop} {t : Triple α}
    (h : ∀ x ∈ G, 9 * (∑ m ∈ M, q m) ≤
      10 * mass M q (fun m => reads first second m t x)) :
    4 * (Fintype.card α : ℝ) * (∑ m ∈ M, q m) ≤
      5 * ∑ m ∈ M, q m * (letters first second m t).card := by
  have hsum : (G.card : ℝ) * (9 * ∑ m ∈ M, q m) ≤
      10 * ∑ m ∈ M, q m * (letters first second m t).card := by
    calc
      _ = ∑ _x ∈ G, 9 * ∑ m ∈ M, q m := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ G, 10 * mass M q (fun m => reads first second m t x) := sum_le_sum h
      _ ≤ ∑ x : α, 10 * mass M q (fun m => reads first second m t x) := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ G) fun x _ _ => ?_
        exact mul_nonneg (by norm_num) (sum_nonneg fun m hm => hpos m (mem_filter.mp hm).1)
      _ = _ := by
        simp only [mass,sum_filter,← mul_sum]
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun m _ => by
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
          rfl
  have hg' : 9 * (Fintype.card α : ℝ) ≤ 10 * G.card := by exact_mod_cast hg
  have hp : 0 ≤ ∑ m ∈ M, q m := sum_nonneg hpos
  have hn : 0 ≤ (Fintype.card α : ℝ) * ∑ m ∈ M, q m := mul_nonneg (Nat.cast_nonneg _) hp
  linarith only [hsum, mul_le_mul_of_nonneg_right hg' hp, hn]

/-- A finite form of the last paragraph of the reading argument. If nine
tenths of letters are eligible, it suffices for *each* of the two specified
tests to identify the correct image with error at most 1/20 at each eligible
letter. The second test always uses the true c, including when the first fails. -/
theorem read_card_of_tests [Nonempty α] {C U D : Finset (Perm α)}
    (sep : Separated C) (hpos : ∀ m ∈ M, 0 ≤ q m) (hmass : 0 < ∑ m ∈ M, q m)
    (w : Perm α) (N T h b : ℕ)
    (hg : 9 * Fintype.card α ≤
      10 * (univ.filter fun x => T < minimalPeriod w x ∧ minimalPeriod w x ≤ N).card)
    (maps : ∀ m ∈ M, ∀ a ∈ C, ∀ c ∈ C, ∀ v ∈ U, word m (a,c,v) ∈ D)
    (h₁ : ∀ a ∈ C, ∀ c ∈ C, ∀ v ∈ U, ∀ x, T < minimalPeriod w x → minimalPeriod w x ≤ N →
      19 * (∑ m ∈ M, q m) ≤ 20 * mass M q (fun m =>
        ∀ y, firstTest C w N T h b m.2 (word m (a,c,v)) x y ↔ y = c x))
    (h₂ : ∀ a ∈ C, ∀ c ∈ C, ∀ v ∈ U, ∀ x, T < minimalPeriod w x → minimalPeriod w x ≤ N →
      19 * (∑ m ∈ M, q m) ≤ 20 * mass M q (fun m =>
        ∀ y, secondTest C w T (word m (a,c,v) * (m.2 * c)⁻¹) x y ↔ y = a x)) :
    C.card ^ 2 * U.card ≤ 2 * D.card := by
  apply read_card sep hpos hmass (firstTest C w N T h b) (secondTest C w T) maps
  intro a ha c hc v hv
  apply mean_letters hpos hg
  intro x hx
  obtain ⟨hl,hu⟩ := (mem_filter.mp hx).2
  exact joint hpos _ _ (h₁ a ha c hc v hv x hl hu) (h₂ a ha c hc v hv x hl hu)

end Probability

end Six.CycleRead
end
end

section
/- Six/CycleList.lean -/
/-!
# The two finite list estimates for a bounded interval of powers

Paper, lines 177–197. We use the word balls, action on tuples, colours, lists
and centralisers from Reduction.Laws. Only the first n powers must fit in the
initial ball. The two applications share the same count of conjugate roots.
-/

noncomputable section
open Vtlean.NonVN Babai Babai.Alt Equiv Finset
namespace Six.CycleList

variable {n d b j M D : ℕ} {S : Finset (A n)} {u : A n} {r s t R : ℝ}

def view (Y : Finset (A n)) : Finset (Perm (Fin n)) := Y.image Subtype.val

@[simp] lemma card_view (Y : Finset (A n)) : (view Y).card = Y.card :=
  card_image_of_injective _ Subtype.val_injective

def conjugates (Y : Finset (A n)) (v : A n) : Finset (A n) :=
  Y.image fun g => g * v * g⁻¹

lemma view_conj (Y : Finset (A n)) (v : A n) :
    CycleLift.orbit (view Y) v.val = view (conjugates Y v) := by
  unfold CycleLift.orbit view conjugates
  rw [image_image, image_image]
  rfl

lemma view_commuters (S : Finset (A n)) (s : ℝ) (v : A n) :
    ((view (ball S s)).filter fun z => z * v.val = v.val * z) =
      view (commuters S s v) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨w, mem_commuters.mpr ⟨hw, Subtype.ext he⟩, rfl⟩
  intro hz
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  obtain ⟨hw, he⟩ := mem_commuters.mp hw
  exact mem_filter.mpr ⟨mem_image_of_mem _ hw, congrArg Subtype.val he⟩

def TightAt (S : Finset (A n)) (s : ℝ) (D : ℕ) : Prop :=
  ∀ g ∈ ball S s, g ≠ 1 → (fixed g).card ≤ D

/-- Data at radius r for the original power u and the filtered power u^b. -/
structure Setup (S : Finset (A n)) (u : A n) (r : ℝ) (b j M D : ℕ) : Prop where
  size : 0 < n
  rad : 0 ≤ r
  cap : n ≤ 2 ^ j
  gap : n * D < M ^ 2
  power : ∀ i : ℕ, 0 < i → i ≤ n → u ^ i ∈ ball S r
  marks : ∀ p : ℕ, p.Prime → M ≤ (CycleRoots.mark ((u ^ b).val) p).card

lemma conj_mem {v g : A n} (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : v ∈ ball S r)
    (hg : g ∈ ball S s) : g * v * g⁻¹ ∈ ball S (s + r + s) :=
  mem_ball_mul (add_nonneg hs hr) hs (mem_ball_mul hs hr hg hv) (mem_ball_inv hg)

theorem Setup.separated (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) {Y : Finset (A n)} (hY : Y ⊆ ball S (3 * s)) (hd : d ≤ n) :
    CycleLift.ConjSeparated (view Y) u.val d D := by
  have hr := pr.rad
  have hs := hr.trans hrs
  intro i hi hid v hv w hw hne
  rw [← Subgroup.coe_pow, view_conj] at hv hw
  have sub : conjugates Y (u ^ i) ⊆ ball S (7 * s) := by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
    apply ball_mono (by linarith : 3*s + r + 3*s ≤ 7*s)
    exact conj_mem hr (by positivity) (pr.power i hi (hid.trans hd)) (hY hg)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
  have hball : c⁻¹ * a ∈ ball S (14 * s) := by
    rw [show 14 * s = 7 * s + 7 * s by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (sub hc)) (sub ha)
  refine (card_le_card ?_).trans (sep _ hball fun h => hne
    (congrArg Subtype.val (inv_mul_eq_one.mp h).symm))
  intro x hx
  exact mem_fixed.mpr (c.val.symm_apply_eq.mpr (mem_filter.mp hx).2)

/-- Number of conjugating words, for arbitrary subsets of the 3s-ball. -/
theorem Setup.conjugators (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) {Y : Finset (A n)} (hY : Y ⊆ ball S (3 * s))
    (hd : 0 < d) (hdn : d ≤ n) :
    Y.card ≤ (commuters S (6 * s) (u ^ b)).card *
      ((n ^ 2) ^ j * (conjugates Y (u ^ d)).card) := by
  have hs := pr.rad.trans hrs
  have diff : ∀ g ∈ view Y, ∀ h ∈ view Y, g⁻¹ * h ∈ view (ball S (6 * s)) := by
    intro g hg h hh
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hg
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hh
    refine mem_image.mpr ⟨a⁻¹ * c, ?_, rfl⟩
    rw [show 6 * s = 3 * s + 3 * s by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (hY ha)) (hY hc)
  have h := CycleLift.conjugators_le (b := b) (u := u.val)
    (by simpa using pr.size) (by simpa using pr.gap) hd (hdn.trans pr.cap)
    (by simpa only [Subgroup.coe_pow] using pr.marks) (pr.separated hrs sep hY hdn) diff
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, view_conj, view_commuters, card_view,
    card_view, card_view, Fintype.card_fin] at h
  exact h

open Classical in
def stabilizers {X : Type*} [MulAction (A n) X] (S : Finset (A n)) (s : ℝ) (x : X) :=
  (ball S s).filter fun g => g • x = x

/-- Use u^d to constrain the images and u^b for the commuting words.
This is the point where d can exceed ⌊n/b⌋. -/
theorem Setup.stab_step (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) (hd : 0 < d) (hdn : d ≤ n)
    {X : Type*} [MulAction (A n) X] (x : X) {L : Finset X}
    (hL : L ⊆ reachable S x r) (hfix : ∀ y ∈ L, (u ^ d) • y = y) :
    (stabilizers S s x).card * L.card ≤
      (stabilizers S (2 * s + 3 * r) x).card * (commuters S (6 * s) (u ^ b)).card *
        (n ^ 2) ^ j := by
  classical
  have hr := pr.rad
  have hs := hr.trans hrs
  let Y := (ball S (s + r)).filter fun g => g⁻¹ • x ∈ L
  have hY : Y ⊆ ball S (3 * s) :=
    (filter_subset _ _).trans (ball_mono (by linarith : s + r ≤ 3 * s))
  have lo : (stabilizers S s x).card * L.card ≤ Y.card := by
    refine mul_card_image_le_card_of_maps_to (s := Y) (f := fun g => g⁻¹ • x)
      (fun _ hy => (mem_filter.mp hy).2) _ ?_
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_reachable.mp (hL hy)
    apply card_le_card_of_injOn (fun h => h⁻¹ * g⁻¹) _ ?_
    · intro h hh
      obtain ⟨hb, hx⟩ := mem_filter.mp hh
      have he : (h⁻¹ * g⁻¹)⁻¹ • x = g • x := by rw [mul_inv_rev, inv_inv, inv_inv, mul_smul, hx]
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_ball_mul hs hr (mem_ball_inv hb) (mem_ball_inv hg), he.symm ▸ hy⟩, he⟩
    intro a _ c _ e
    exact inv_injective (mul_right_cancel e)
  have sub : conjugates Y (u ^ d) ⊆ stabilizers S (2 * s + 3 * r) x := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hv
    obtain ⟨hb, hx⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [show 2 * s + 3 * r = (s + r) + r + (s + r) by ring]
      exact conj_mem hr (add_nonneg hs hr) (pr.power _ hd hdn) hb
    rw [mul_smul, mul_smul, hfix _ hx, smul_inv_smul]
  refine (lo.trans (pr.conjugators hrs sep hY hd hdn)).trans ?_
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card sub))).trans_eq (by ac_rfl)

/-- Specialization to the list of tuple images in the original period class. -/
theorem Setup.list_step (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) (hd : 0 < d) (hdn : d ≤ n) {l : ℕ} (T : Fin l → Fin n) :
    (stabilizers S s T).card * (listImages S r T (colour u d)).card ≤
      (stabilizers S (2 * s + 3 * r) T).card * (commuters S (6 * s) (u ^ b)).card *
        (n ^ 2) ^ j := by
  refine pr.stab_step hrs sep hd hdn T (filter_subset _ _) ?_
  intro y hy
  exact funext fun i => mem_fixed.mp (colour_fixed (dvd_refl d) ((mem_filter.mp hy).2 i))

open CycleRead

/-- Remaining probability estimates in the reading argument, with the tests
themselves specified and the masks supported on the initial ball. -/
structure Reading (S : Finset (A n)) (w v : A n) (r s t : ℝ) (N T h score : ℕ)
    (P : Finset (Masks (Fin n))) (q : Masks (Fin n) → ℝ) : Prop where
  supported : ∀ m ∈ P, m.1 ∈ view (ball S r) ∧ m.2 ∈ view (ball S r)
  nonneg : ∀ m ∈ P, 0 ≤ q m
  pos : 0 < ∑ m ∈ P, q m
  first : ∀ a ∈ view (commuters S (6*s) w), ∀ c ∈ view (commuters S (6*s) w),
    ∀ z ∈ view (conjugates (ball S t) v), ∀ x, T < period w x → period w x ≤ N →
      19 * (∑ m ∈ P, q m) ≤ 20 * mass P q (fun m =>
        ∀ y, firstTest (view (commuters S (6*s) w)) w.val N T h score m.2
          (word m (a,c,z)) x y ↔ y = c x)
  second : ∀ a ∈ view (commuters S (6*s) w), ∀ c ∈ view (commuters S (6*s) w),
    ∀ z ∈ view (conjugates (ball S t) v), ∀ x, T < period w x → period w x ≤ N →
      19 * (∑ m ∈ P, q m) ≤ 20 * mass P q (fun m =>
        ∀ y, secondTest (view (commuters S (6*s) w)) w.val T
          (word m (a,c,z) * (m.2 * c)⁻¹) x y ↔ y = a x)

variable {N T h score : ℕ} {P : Finset (Masks (Fin n))} {q : Masks (Fin n) → ℝ}

theorem Setup.read (pr : Setup S u r b j M D)
    (hrs : r ≤ s) (hst : s ≤ t) (sep : TightAt S (14 * t) D) (hsmall : 5 * D ≤ n)
    (hd : 0 < d) (hdn : d ≤ n)
    (hg : 9 * n ≤ 10 * (univ.filter fun x => T < period (u^b) x ∧ period (u^b) x ≤ N).card)
    (tests : Reading S (u^b) (u^d) r s t N T h score P q) :
    (commuters S (6*s) (u^b)).card ^ 2 * (conjugates (ball S t) (u^d)).card ≤
      2 * (ball S (12*s + 2*t + 4*r)).card := by
  have : Nonempty (Fin n) := ⟨⟨0, pr.size⟩⟩
  have hr := pr.rad
  have hs := hr.trans hrs
  have ht := hs.trans hst
  have hs' : CycleRead.Separated (view (commuters S (6*s) (u^b))) := by
    intro a ha c hc hne
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    have hball : a'⁻¹ * c' ∈ ball S (14*t) :=
      ball_mono (by linarith : 6*s + 6*s ≤ 14*t)
        (mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (mem_commuters.mp ha').1)
          (mem_commuters.mp hc').1)
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left 5 ((card_le_card ?_).trans (sep _ hball ?_))).trans hsmall
    · exact fun _ hx => mem_fixed.mpr (mem_filter.mp hx).2
    exact fun e => hne (congrArg Subtype.val (inv_mul_eq_one.mp e))
  rw [← card_view (commuters _ _ _), ← card_view (conjugates _ _), ← card_view (ball _ _)]
  refine read_card_of_tests hs' tests.nonneg tests.pos (u^b).val N T h score
    (by rw [Fintype.card_fin]; exact hg) ?_ tests.first tests.second
  intro m hm a ha c hc z hz
  obtain ⟨W, hW, eW⟩ := mem_image.mp (tests.supported m hm).1
  obtain ⟨V, hV, eV⟩ := mem_image.mp (tests.supported m hm).2
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
  obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
  obtain ⟨g, hg', rfl⟩ := mem_image.mp hz'
  have hz := conj_mem hr ht (pr.power _ hd hdn) hg'
  refine mem_image.mpr ⟨a' * V * c' * (W * (g * u ^ d * g⁻¹) * W⁻¹), ?_, ?_⟩
  · rw [show 12*s + 2*t + 4*r = 6*s + r + 6*s + (r + (t+r+t) + r) by ring]
    exact mem_ball_mul (by positivity) (by positivity)
      (mem_ball_mul (by positivity) (by positivity)
        (mem_ball_mul (by positivity) hr (mem_commuters.mp ha').1 hV) (mem_commuters.mp hc').1)
      (conj_mem (by positivity) hr hz hW)
  unfold Six.CycleRead.word
  rw [← eW, ← eV]
  rfl

/-- The edge estimate before taking logarithms. The factor 2 here suffices
in place of the paper's looser factor n². -/
theorem Setup.commuter_step (pr : Setup S u r b j M D)
    (hrs : r ≤ s) (hst : s ≤ t) (sep : TightAt S (14 * t) D) (hsmall : 5 * D ≤ n)
    (hd : 0 < d) (hdn : d ≤ n)
    (hg : 9 * n ≤ 10 * (univ.filter fun x => T < period (u^b) x ∧ period (u^b) x ≤ N).card)
    (tests : Reading S (u^b) (u^d) r s t N T h score P q) :
    (commuters S (6*s) (u^b)).card ^ 2 * (ball S t).card ≤
      2 * (n ^ 2) ^ j * (commuters S (6*t) (u^b)).card *
        (ball S (12*s + 2*t + 4*r)).card := by
  have ht := (pr.rad.trans hrs).trans hst
  have count := pr.conjugators (hrs.trans hst) sep
    (ball_mono (S := S) (by linarith : t ≤ 3*t)) hd hdn
  have read := pr.read hrs hst sep hsmall hd hdn hg tests
  refine (Nat.mul_le_mul_left _ count).trans ?_
  exact le_trans (le_of_eq (by ac_rfl))
    ((Nat.mul_le_mul_left ((commuters S (6*t) (u^b)).card * (n ^ 2) ^ j) read).trans_eq
      (by ac_rfl))

end Six.CycleList
end
end

section
/- Six/CycleStart.lean -/
/-!
# Preparing the original and filtered powers

Paper, lines 54–76 and 3244. Separation with exponent .804 is used only
on the original powers. On differences the admissible exponent is .808.
-/

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Finset Equiv Diameter250
open Six.CycleList Six.CycleInterval
namespace Six.CycleStart

variable {n b a m : ℕ} {S : Finset (A n)} {u : A n} {r R ρ : ℝ}

def cutoff (n : ℕ) (ρ : ℝ) := ⌊(n : ℝ) ^ ρ⌋₊

theorem small (hn : Room n) (hρ : ρ ≤ 808 / 1000) :
    5 * cutoff n ρ ≤ n := by
  have p : 5 ≤ log (n : ℝ) ^ 10 :=
    (by linarith only [hn.long] : 5 ≤ log (n : ℝ)).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10 : ℕ) ≠ 0))
  have h := hn.power (x := ρ) (y := 1) (by linarith only [hρ])
  rw [Real.rpow_one] at h
  have hc : (cutoff n ρ : ℝ) ≤ (n : ℝ) ^ ρ :=
    Nat.floor_le (Real.rpow_pos_of_pos hn.pos ρ).le
  exact_mod_cast (mul_le_mul p hc (Nat.cast_nonneg _) (by positivity)).trans h

theorem tight_at (sep : ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card : ℝ) < (n:ℝ)^ρ) :
    TightAt S r (cutoff n ρ) :=
  fun g hg hne => Nat.le_floor (sep g hg hne).le

structure Prepared (S : Finset (A n)) (u : A n) (r ρ : ℝ) (a b m : ℕ) : Prop where
  setup : Setup S u r b (steps n) (threshold n) (cutoff n ρ)
  index_pos : 0 < a
  index_le : a ≤ n
  witness : (fixed (u ^ a)).card = m
  fixed_le : ∀ i : ℕ, 0 < i → i ≤ n → (fixed (u ^ i)).card ≤ m
  lower : n ≤ m ^ 2
  limit : (m : ℝ) ≤ (n : ℝ) ^ (804 / 1000 : ℝ)
  pos : 0 < b
  top : b ≤ n
  cost : b * n ≤ 2 * m ^ 2
  length : (b : ℝ) * window n m ≤ (n : ℝ) ^ (805 / 1000 : ℝ)
  classes : ∀ d : ℕ, 0 < d → d ≤ n / b → (colour (u ^ b) d).card ≤ m
  good : 9 * n ≤ 10 * (univ.filter fun x => window n m < period (u ^ b) x ∧
    period (u ^ b) x ≤ n / b).card

lemma fixedLetters_eq (u : A n) (i : ℕ) :
    CycleFilter.fixedLetters (u.val ^ i) = fixed (u ^ i) := by
  ext x
  simp only [CycleFilter.fixedLetters, mem_filter, mem_univ, true_and, mem_fixed, Subgroup.coe_pow]

/-- The short powers, the maximizing index and the filtered permutation are
constructed together. No bound on fixed points of powers above n occurs. -/
theorem prepare (hn : Room n) (hρ : ρ ≤ 808 / 1000)
    (hr : 0 ≤ r) (pw : ∀ i : ℕ, 0 < i → i ≤ n → u ^ i ∈ ball S r)
    (hfix : ∀ i : ℕ, 0 < i → i ≤ n → ((fixed (u ^ i)).card : ℝ) ≤
      (n : ℝ) ^ (804 / 1000 : ℝ)) :
    ∃ a b m : ℕ, Prepared S u r ρ a b m := by
  have no : 1 ≤ n := by have := hn.size; omega
  obtain ⟨a,m,b,hap,han,hmax,hf,hl,hu,hb,ht,hcost,hwin,hmark,hcl,hgood⟩ :=
    interval90 u.val (Fintype.card_fin n) no hn.long
      (by simpa only [fixedLetters_eq] using hfix)
  rw [fixedLetters_eq] at hmax
  refine ⟨a,b,m,⟨no,hr,(step_cap (Nat.one_le_cast.mpr no) (by linarith only [hn.long])).le,
    CycleRootThreshold.gap no hρ,pw,?_⟩,hap,han,hmax,?_,hl,hu,hb,ht,hcost,hwin,hcl,hgood⟩
  · simpa only [Subgroup.coe_pow] using hmark
  intro i hip hin
  rw [← fixedLetters_eq]
  exact hf _ hip (by simpa using hin)

theorem prepare_of_order (hn : Room n) (hρ : ρ ≤ 808 / 1000)
    (hR : 0 ≤ R) (hr : (n:ℝ) * R ≤ r) (hu : u ∈ ball S R)
    (ho : n ^ 3 < orderOf u)
    (sep : ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card:ℝ) < (n:ℝ)^(804/1000:ℝ)) :
    ∃ a b m : ℕ, Prepared S u r ρ a b m := by
  have pw (i : ℕ) (_ : 0 < i) (hin : i ≤ n) : u ^ i ∈ ball S r :=
    ball_mono ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin) hR).trans hr)
      (mem_ball_pow hR hu)
  refine prepare hn hρ ((by positivity : 0 ≤ (n:ℝ) * R).trans hr) pw ?_
  intro i hip hin
  refine (sep _ (pw _ hip hin) ?_).le
  intro he
  exact ho.not_ge ((Nat.le_of_dvd hip (orderOf_dvd_of_pow_eq_one he)).trans
    (hin.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)))

end Six.CycleStart
end
end

section
/- Improved/Chance.lean -/
/-!
# False positives in a segment

For the sparse graph use four disjoint pairs. For the period relation use
the full threshold after bounding the overlapping pairs separately.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
  {ε a : ℝ} {T : Finset (Fin n)}

lemma falling (h : 200*q ≤ n) :
    ((99/100*(n:ℝ))^2)^q ≤ (n.descFactorial (2*q):ℝ) := by
  rw [← pow_mul]
  have ht : 99*(n:ℝ) ≤ 100*((n+1-2*q:ℕ):ℝ) := by
    exact_mod_cast (by omega : 99*n ≤ 100*(n+1-2*q))
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (by linarith : 99/100*(n:ℝ) ≤ ((n+1-2*q:ℕ):ℝ)) _)
  exact_mod_cast Nat.pow_sub_le_descFactorial n (2*q)

lemma short_choose (q t : ℕ) : (q:ℝ)^q * t.choose q ≤ (11/4*(t:ℝ))^q := by
  have hq := Real.pow_div_factorial_le_exp q (by positivity) q
  have h3 : exp (q:ℝ) ≤ (11/4)^q := by
    rw [←mul_one (q:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.exp_one_lt_d9]) _
  apply (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div q t)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) q) q)).trans
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (hq.trans h3) (pow_nonneg (Nat.cast_nonneg t) q))

lemma chance (hn : Room n) (he : ε ≤ 1) (hq : 0 < q) (hg : 200*q ≤ n)
    (ha : 0 < a) (hb : a*(11/4*(t:ℝ)*j) ≤ (q:ℝ)*(99/100*(n:ℝ))^2)
    (hl : 105/100*log (n:ℝ) ≤ q*log a) :
    (t.choose q:ℝ) * ((j:ℝ)^q*((1+ε)*(n.descFactorial (2*q):ℝ)⁻¹)) ≤
      1/(10000*(n:ℝ)) := by
  have np := hn.pos
  have hd : 0 < (n.descFactorial (2*q):ℝ) :=
    lt_of_lt_of_le (by positivity) (falling hg)
  have hp : (1+ε)*(10000*(n:ℝ)) ≤ a^q := by
    apply le_trans (b := 20000*(n:ℝ))
    · linarith only [mul_le_mul_of_nonneg_right he np.le]
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) np.ne',log_pow]
    linarith only [hl,hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20000)]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 10000*(n:ℝ)),
    ← mul_assoc _ (1+ε) ((n.descFactorial (2*q):ℝ)⁻¹),
    ← mul_assoc _ _ ((n.descFactorial (2*q):ℝ)⁻¹),
    mul_right_comm _ ((n.descFactorial (2*q):ℝ)⁻¹),← div_eq_mul_inv,div_le_iff₀ hd,one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^q by positivity)
  calc
    _ = ((1+ε)*(10000*(n:ℝ)))*(((q:ℝ)^q * t.choose q) * (j:ℝ)^q) := by ring
    _ ≤ a^q*((11/4*(t:ℝ))^q * (j:ℝ)^q) :=
      mul_le_mul hp (mul_le_mul_of_nonneg_right (short_choose q t) (by positivity))
        (by positivity) (by positivity)
    _ = (a*(11/4*(t:ℝ)*j))^q := by simp only [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb q
    _ ≤ (q:ℝ)^q * (n.descFactorial (2*q):ℝ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (falling hg) (by positivity)

lemma rare_match (h : Spread μ σ k ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hk : 2*q ≤ k) (hn : Room n) (ht : T.card = t)
    (f g : Perm (Fin n)) {R : Finset (Fin n × Fin n)}
    (hq : 0 < q) (hgap : 200*q ≤ n) (ha : 0 < a)
    (hcst : a*(11/4*(t:ℝ)*R.card) ≤ (q:ℝ)*(99/100*(n:ℝ))^2)
    (hlo : 105/100*log (n:ℝ) ≤ q*log a) :
    μ.prob (fun b => 3*q ≤ (matchesOn T R f g (σ b)).card) ≤ 1/(10000*(n:ℝ)) := by
  classical
  let D := (T.powersetCard q).filter (Uncrossed f g)
  have hc : (D.card:ℝ) ≤ (t.choose q:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard,ht])
  apply le_trans _ (chance hn he' hq hgap ha hcst hlo)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine μ.union_bound D (matched σ f g R) ?_ ?_
  · intro a _ ha
    obtain ⟨U,hU,hg,hm⟩ := matches_subset ha
    exact ⟨U,mem_filter.mpr ⟨hU,hg⟩,hm⟩
  intro U hU
  obtain ⟨hu,hg⟩ := mem_filter.mp hU
  exact h.matches he hk (mem_powersetCard.mp hu).2 hg R

structure Draw {B : Finset (A n)} (μ : Babai.Law B) (m t q : ℕ) : Prop where
  trial : Trial n m t q
  spread : Spread μ (fun g => g) (12*q) (n:ℝ)⁻¹

theorem draw {S : Finset (A n)} {r : ℝ} (h : Level S r (start n)) (sc : Trial n m t q) :
    ∃ μ : Babai.Law (ball S r), Draw μ m t q := by
  obtain ⟨hkn,μ,hμ⟩ := h
  have hn := sc.room.pos
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by positivity)
      (le_self_pow₀ sc.room.one.le (by have := sc.depth;have := sc.repeats;omega : 10*start n ≠ 0))
  exact ⟨μ,sc,(spread_of_mix (hμ.weaken he) hkn).mono sc.depth⟩

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q)
include h

lemma error_le : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.trial.room.one.le

lemma graph_bound (ht : T.card = t) (u : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => 3*4 ≤ (matchesOn T (graph u) f g W⁻¹).card) ≤ 1/(10000*(n:ℝ)) := by
  have ql := h.trial.repeats
  have np := h.trial.room.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr h.trial.range.pos
  refine rare_match h.spread.inverse (by positivity) h.error_le (by omega) h.trial.room ht f g
    (by decide) (by have := h.trial.gap;omega) (by positivity : 0 < (n:ℝ)/t) ?_ ?_
  · rw [show (n:ℝ)/t*(11/4*t*(graph u).card) = 11/4*n*(graph u).card by field_simp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (graph_le u)) np.le,
      sq_nonneg (n:ℝ)]
  · rw [log_div np.ne' tp.ne']
    push_cast
    linarith only [h.trial.range.small,h.trial.room.plus]

end Draw
end Diameter250.Code
end
end

section
/- Six/CycleSecond.lean -/
/-!
# Reading the other image

Paper.tex, lines 141–146 and 170. Condition on the second mask V and use
the opening law for W in both estimates. The 12 agreements reduce to
four disjoint arrows by the existing rare_match bound. For the right image
we use the two-point lower tail on the original fixed letters.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250 Diameter250.Code
open Six.CycleInterval Six.CycleList
namespace Six.CycleSecond

variable {n m : ℕ} {B C : Finset (A n)} {μ : Babai.Law B} {u w a c : A n} {x : Fin n}

def Opening (μ : Babai.Law B) : Prop := Spread μ (fun g => g) (start n) (n:ℝ)⁻¹

theorem opening {S : Finset (A n)} {r : ℝ} (hn : Room n) (base : Level S r (start n)) :
    ∃ μ : Babai.Law (ball S r), Opening μ := by
  obtain ⟨hkn,μ,hμ⟩ := base
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by have := hn.pos; positivity)
      (le_self_pow₀ hn.one.le (by have := hn.start_low; omega : 10*start n ≠ 0))
  exact ⟨μ, spread_of_mix (hμ.weaken he) hkn⟩

structure Scale (n m : ℕ) : Prop where
  room : Room n
  lower : n ≤ m^2
  high : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)

namespace Scale
variable (sc : Scale n m)
include sc

lemma root : √(n:ℝ) ≤ (m:ℝ) :=
  Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast sc.lower⟩

lemma mp : 0 < (m:ℝ) := (Real.sqrt_pos_of_pos sc.room.pos).trans_le sc.root

lemma span_bound : window n m ≤ span n m true := by
  have lm := log_le_log (Real.sqrt_pos_of_pos sc.room.pos) sc.root
  rw [log_sqrt sc.room.pos.le] at lm
  have lp : 1 ≤ log (n:ℝ) := by linarith only [sc.room.long]
  have a := Real.rpow_le_self_of_one_le lp (by norm_num : (2:ℝ)/3 ≤ 1)
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num [signalSize]; linarith only [lp,a,lm] :
      log (n:ℝ) ^ (2/3:ℝ) ≤ signalSize true * log (m:ℝ))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

lemma expectation : 10000 ≤ (window n m:ℝ) * m / n := by
  have hl : 10000 ≤ log (n:ℝ) ^ (2/3:ℝ) := by
    have a := rpow_le_rpow (by norm_num : 0 ≤ (10:ℝ)^60) sc.room.long
      (by norm_num : 0 ≤ (2:ℝ)/3)
    rw [← rpow_natCast_mul (by norm_num)] at a
    norm_num at a
    linarith only [a]
  refine hl.trans ((le_div_iff₀ sc.room.pos).mpr ?_)
  exact (div_le_iff₀ sc.mp).mp (Nat.le_ceil _)

lemma graph_chance
    (v : A n) :
    (↑((window n m).choose 4):ℝ) * ((↑(graph v).card:ℝ)^4 *
      ((1+(n:ℝ)⁻¹)*(n.descFactorial (2*4):ℝ)⁻¹)) ≤ 1/(10000*(n:ℝ)) := by
  have hn := sc.room
  have np := hn.pos
  have lp := hn.plus
  have mp := sc.mp
  have tp : 0 < (window n m:ℝ) :=
    (by positivity : 0 < (log (n:ℝ))^(2/3:ℝ) * n / m).trans_le (Nat.le_ceil _)
  have high := sc.high.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (804:ℝ)/1000 ≤ 895/1000))
  have logt := (log_le_log tp (Nat.cast_le.mpr sc.span_bound)).trans
    (time hn sc.root high true).1.small
  refine chance (q := 4) hn (inv_le_one_of_one_le₀ hn.one.le)
    (by decide) (by have := hn.size; omega) (by positivity : 0 < (n:ℝ)/window n m) ?_ ?_
  · rw [show (n:ℝ)/window n m*(11/4*window n m*(graph v).card) =
        11/4*n*(graph v).card by field_simp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (graph_le v)) np.le,
      sq_nonneg (n:ℝ)]
  rw [log_div np.ne' tp.ne']
  push_cast
  linarith only [logt,lp]


lemma four (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (v : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => ∃ U ⊆ T, U.card = 4 ∧ Uncrossed f g U ∧
      Babai.Alt.matched (fun W : A n => W⁻¹) f g (graph v) U W) ≤ 1/(10000*(n:ℝ)) := by
  classical
  let D := (T.powersetCard 4).filter (Uncrossed f g)
  have hc : (D.card:ℝ) ≤ ((window n m).choose 4:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard, ht])
  refine le_trans ?_ (sc.graph_chance v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine μ.union_bound D (Babai.Alt.matched (fun W : A n => W⁻¹) f g (graph v)) ?_ ?_
  · rintro W _ ⟨U,hU,hc,hu,hm⟩
    exact ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hU,hc⟩,hu⟩,hm⟩
  intro U hU
  obtain ⟨hu,hg⟩ := mem_filter.mp hU
  exact (Spread.inverse law).matches (by positivity) (by have := sc.room.start_low; omega)
    (mem_powersetCard.mp hu).2 hg (graph v)

lemma graph_bound (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (v : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => 12 ≤ (matchesOn T (graph v) f g W⁻¹).card) ≤ 1/(10000*(n:ℝ)) := by
  refine le_trans (μ.prob_mono ?_) (sc.four law ht v f g)
  intro W _ h
  obtain ⟨U,hU,hg,hm⟩ := matches_subset (q := 4) h
  exact ⟨U,(mem_powersetCard.mp hU).1,(mem_powersetCard.mp hU).2,hg,hm⟩

lemma true_bound (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (hu : (fixed u).card = m) (f : Perm (Fin n)) :
    μ.prob (fun W => (hits T (fixed u) f W⁻¹).card < 12) ≤ 1/100 := by
  have hn := sc.room
  have size : 1000000 ≤ n := by
    exact_mod_cast (show (1000000:ℝ) ≤ n by linarith only [hn.huge])
  have e : 10000 ≤ (T.card:ℝ) * (fixed u).card / n := by
    rw [ht,hu]
    exact sc.expectation
  refine le_trans (μ.prob_mono ?_) ((Spread.inverse law).few_hits
    (by have := hn.start_low; omega) (by positivity) le_rfl size f e)
  intro W _ hw
  have h : ((hits T (fixed u) f W⁻¹).card : ℝ) < 12 := by exact_mod_cast hw
  linarith only [h,e]

end Scale

/-- Exactly one representative is required for each of at most n candidate images. -/
lemma union_images (hn : Room n) (P : Fin n → A n → Prop)
    (per : ∀ y, μ.prob (P y) ≤ 1/(10000*(n:ℝ))) :
    μ.prob (fun W => ∃ y, P y W) ≤ 1/10000 := by
  refine (μ.union_bound univ P (fun _ _ ⟨y,hy⟩ => ⟨y,mem_univ _,hy⟩)
    (fun y _ => per y)).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := hn.pos
  exact le_of_eq (by field_simp)

def accept (C : Finset (A n)) (w a c u : A n) (m : ℕ) (x y : Fin n) (V W : A n) : Prop :=
  CycleRead.secondTest (view C) w.val (window n m)
    (readLeft (word a c u W V) (V*c)).val x y

lemma false_second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c u V : A n) :
    μ.prob (fun W => ∃ y, a.val x ≠ y ∧ accept C w a c u m x y V W) ≤ 1/10000 := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  refine union_images sc.room (fun y W => a.val x ≠ y ∧ accept C w a c u m x y V W) ?_
  intro y
  by_cases hy : ∃ d ∈ C, d.val x = y ∧ a.val x ≠ y
  · obtain ⟨d,hd,rfl,hne⟩ := hy
    have wrong : ∀ z ∈ T, a.val z ≠ d.val z := by
      intro z hz he
      exact hne ((CycleRead.segment_agree_iff
        (congrArg Subtype.val (comm a ha)) (congrArg Subtype.val (comm d hd))
        (w := w.val) (x := x) (z := z) (T := window n m) hz).mp he)
    refine le_trans (μ.prob_mono ?_) (sc.graph_bound law hT u ((V*c)⁻¹).val
      ((V*c)⁻¹*(a⁻¹*d)).val)
    intro W _ h
    obtain ⟨_,d',hd',he,hs⟩ := h
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd'
    refine hs.trans ((card_le_card ?_).trans (card_le_card
      (left_false (b := c) (u := u) (W := W) (V := V) wrong)))
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans ((CycleRead.segment_agree_iff
      (congrArg Subtype.val (comm e he')) (congrArg Subtype.val (comm d hd))
      (w := w.val) (x := x) (z := z) (T := window n m) hz).mpr he)⟩
  apply μ.cap
  intro W _
  rw [bit_no (by
    rintro ⟨hne,d,hd,he,_⟩
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd
    exact hy ⟨e,he',he,hne⟩)]
  positivity

theorem second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c : A n) (hu : (fixed u).card = m) (V : A n) :
    19/20 ≤ μ.prob (fun W => ∀ y, accept C w a c u m x y V W ↔ y = a.val x) := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  let P (W : A n) := ∀ y, accept C w a c u m x y V W ↔ y = a.val x
  have h : μ.prob (fun W => ¬ P W) ≤ 1/100 + 1/10000 := by
    refine (μ.split_le ?_).trans (add_le_add (sc.true_bound law hT hu ((V*c)⁻¹).val)
      (false_second sc law comm ha hx c u V))
    intro W _ fail
    by_contra! hf
    apply fail
    intro y
    constructor
    · exact fun h => by_contra fun he => hf.2 y (Ne.symm he) h
    rintro rfl
    refine ⟨a.val, mem_image_of_mem _ ha, rfl, ?_⟩
    have hit := hf.1
    rw [← left_true T a c u W V] at hit
    exact hit
  rw [μ.complement] at h
  change 19/20 ≤ μ.prob P
  linarith only [h]

theorem second_pair (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c : A n) (hu : (fixed u).card = m) :
    19/20 ≤ (μ.independent μ).prob
      (fun p => ∀ y, accept C w a c u m x y p.2 p.1 ↔ y = a.val x) := by
  rw [Law.independent_swap, Law.independent_prob]
  exact μ.lower _ _ fun V _ => second sc law comm ha hx c hu V

end Six.CycleSecond
end
end

section
/- Improved/FilterPeriods.lean -/
/-!
# Removing common divisors of the periods

When fewer than 2 n^0.95 letters have period prime to p, raise the
permutation to the pth power. The product b of the primes removed
divides every original period except on a negligible set of letters.
On this set's complement the new periods are exactly b times shorter.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n a b p : ℕ} {w u v : A n} {x : Fin n}

def marks (w : A n) (p : ℕ) := univ.filter fun x => ¬ p ∣ period w x

def Balanced (w : A n) : Prop :=
  ∀ p : ℕ, p.Prime → 2*(n:ℝ)^(95/100:ℝ) ≤ (marks w p).card

lemma Balanced.power (hw : Balanced w) {a : ℕ} (ha : 0 < a) : Balanced (w^a) := by
  intro p hp
  refine (hw p hp).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun h =>
    (mem_filter.mp hx).2 (h.trans (period_pow_dvd w x ha))⟩

lemma period_signal (v w : A n) (x : Fin n) : period (signal w v) (v.val x) = period w x := by
  have e (j : ℕ) : period (signal w v) (v.val x) ∣ j ↔ period w x ∣ j := by
    rw [←period_dvd,←period_dvd,signal,conj_pow]
    simp [Perm.mul_apply]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

lemma Balanced.signal (hw : Balanced w) (v : A n) : Balanced (Babai.Alt.signal w v) := by
  intro p hp
  refine (hw p hp).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun x => v.val x) _ v.val.injective.injOn
  intro z hz
  simp only [Finset.mem_coe,marks,mem_filter,mem_univ,true_and] at hz ⊢
  simpa only [period_signal,Equiv.symm_apply_apply] using hz

lemma common_root (hp : p.Prime) (e : u^p = v^p)
    (hu : ¬ p ∣ period u x) (hv : ¬ p ∣ period v x) : u.val x = v.val x := by
  have hc := (hp.coprime_iff_not_dvd.mpr hu).mul_right (hp.coprime_iff_not_dvd.mpr hv)
  obtain ⟨b,hb,he⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨a,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hb
  have h := congrArg (fun z : A n => (z^a).val x) e
  change ((u^p)^a).val x = ((v^p)^a).val x at h
  rwa [←pow_mul,←pow_mul,period_congr (w:=u) (he.of_dvd (dvd_mul_right _ _)),
    period_congr (w:=v) (he.of_dvd (dvd_mul_left _ _)),pow_one,pow_one] at h


structure Reduced (u : A n) (b : ℕ) : Prop where
  pos : 0 < b
  top : b ≤ n
  balance : Balanced (u^b)
  common : ∃ E : Finset (Fin n), 10^8*E.card ≤ n ∧
    ∀ x ∉ E, b * period (u^b) x = period u x

lemma marks_budget (hn : Room n) :
    10^8 * (⌈6*log (n:ℝ)⌉₊ * (2*(n:ℝ)^(95/100:ℝ))) ≤ n := by
  have p := hn.plus
  have h : (⌈6*log (n:ℝ)⌉₊:ℝ) ≤ 7*log (n:ℝ) := by
    linarith only [hn.long,Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ))]
  have q : 14*10^8*log (n:ℝ) ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 9+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (9:ℕ) ≠ 0))) p.le
  have np := hn.pos
  have z := hn.power (x:=95/100) (y:=1) (by norm_num)
  rw [rpow_one] at z
  linarith only [z,mul_le_mul_of_nonneg_right h (rpow_pos_of_pos np (95/100)).le,
    mul_le_mul_of_nonneg_right q (rpow_pos_of_pos np (95/100)).le]

theorem balance (hn : Room n) (u : A n) : ∃ b, Reduced u b := by
  let k := ⌈6*log (n:ℝ)⌉₊
  let P := 2*(n:ℝ)^(95/100:ℝ)
  have np := hn.pos
  have pp : 0 < P := by unfold P;positivity
  have cap : n < 2^k := by
    suffices (n:ℝ) < 2^k by exact_mod_cast this
    rw [← log_lt_log_iff np (by positivity),log_pow]
    have c : 6*log (n:ℝ) ≤ (k:ℝ) := Nat.le_ceil _
    linarith only [c,hn.plus,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) k)]
  have bound (i : ℕ) (hi : i ≤ k) {E : Finset (Fin n)} (he : (E.card:ℝ) ≤ i*P) :
      10^8*E.card ≤ n := by
    exact_mod_cast ((mul_le_mul_of_nonneg_left (he.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) pp.le))
      (by positivity : (0:ℝ) ≤ 10^8)).trans (marks_budget hn))
  let rec stop {i b : ℕ} (hi : i ≤ k) (hb : 2^i ≤ b) (E : Finset (Fin n))
      (he : (E.card:ℝ) ≤ i*P) (good : ∀ x ∉ E, b * period (u^b) x = period u x) :
      ∃ d, Reduced u d := by
    have few := bound i hi he
    have small : E.card < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      have := hn.size;omega
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! h
      exact small.not_ge (by rw [← Finset.card_univ]; exact card_le_card (fun x _ => h x))
    have top : b ≤ n := (Nat.le_mul_of_pos_right _ (period_pos _ _)).trans
      ((good x hx).le.trans (period_le _ _))
    have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
    by_cases h : Balanced (u^b)
    · exact ⟨b,bp,top,h,E,few,good⟩
    unfold Balanced at h
    push Not at h
    obtain ⟨p,hp,hm⟩ := h
    have more : i < k := lt_of_not_ge (fun h => cap.not_ge
      ((Nat.pow_le_pow_right (by decide) h).trans (hb.trans top)))
    let Y := marks (u^b) p
    refine stop more (b:=b*p) (by rw [pow_succ]; exact Nat.mul_le_mul hb hp.two_le)
      (E ∪ Y) ?_ ?_
    · have s : ((E ∪ Y).card:ℝ) ≤ E.card + (Y.card:ℝ) := by exact_mod_cast card_union_le E Y
      rw [Nat.cast_succ]
      change (Y.card:ℝ) < P at hm
      linarith only [s,he,hm]
    intro y hy
    have hy' := not_or.mp (mt mem_union.mpr hy)
    have f : p ∣ period (u^b) y := by
      by_contra c
      exact hy'.2 (mem_filter.mpr ⟨mem_univ _,c⟩)
    rw [pow_mul,period_pow _ _ hp.pos,Nat.gcd_eq_right f,mul_assoc,
      Nat.mul_div_cancel' f,good y hy'.1]
  termination_by k-i
  decreasing_by omega
  exact stop (i:=0) (b:=1) (by omega) (by simp) ∅ (by simp) (by simp)

end Diameter250.Code
end
end

section
/- Improved/RootCount.lean -/
/-!
# Counting the short roots of one permutation

For a prime p, mark the points of period prime to p under each
root. Two distinct roots with the same pth power agree on the
overlap of their marks. Separation gives a packing bound. Apply this
successively along a factorisation to count arbitrary roots.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n a p j : ℕ} {w u v : A n} {Y : Finset (A n)}
    {S : Finset (A n)} {r s : ℝ}
open Classical

lemma few_roots (hn : Room n) (hr : 0 ≤ r) (sep : Tight S (2*r))
    (hp : p.Prime) (sub : Y ⊆ ball S r)
    (mark : ∀ v ∈ Y, Balanced v) (power : ∀ v ∈ Y, v^p = w) :
    Y.card ≤ n^2 := by
  let P (v : A n) (x : Fin n) := ¬ p ∣ period v x
  have np := hn.pos
  let c := (n:ℝ)^(95/100:ℝ)
  have hi : 1 ≤ c := one_le_rpow hn.one.le (by norm_num)
  have dense (v) (hv : v ∈ Y) : 2*c ≤ ∑ x, bit (P v x) := by
    rw [bit_sum]
    exact mark v hv p hp
  have pay : (n:ℝ)*(n:ℝ)^(804/1000:ℝ) ≤ c^2 := by
    unfold c
    rw [← rpow_mul_natCast np.le,mul_comm,←rpow_add_one np.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have h := pack (P:=P) (T:=Y) (a:=(n:ℝ)^(804/1000:ℝ)) (c:=c)
    (by positivity) hi pay (by
      intro a ha b hb ne
      rw [bit_sum]
      have sh : b⁻¹*a ∈ ball S (2*r) := by
        rw [two_mul]
        exact mem_ball_mul hr hr (mem_ball_inv (sub hb)) (sub ha)
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
        (sep _ sh (fun e => ne (inv_mul_eq_one.mp e).symm)).le
      intro x hx
      obtain ⟨hx,hy⟩ := (mem_filter.mp hx).2
      rw [mem_fixed]
      exact b.val.symm_apply_eq.mpr (common_root hp ((power _ ha).trans (power _ hb).symm) hx hy))
  have b := (sum_le_sum dense).trans h
  rw [sum_const,nsmul_eq_mul] at b
  exact_mod_cast (show (Y.card:ℝ) ≤ (n:ℝ)^2 by
    linarith only [b,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) Y.card)])

lemma lift_roots (hn : Room n) (hr : 0 ≤ r) (sep : Tight S (2*r))
    (j : ℕ) (ha : 0 < a) (ha' : a ≤ 2^j)
    (mark : ∀ v ∈ Y, Balanced v)
    (paid : ∀ v ∈ Y, ∀ d : ℕ, 0 < d → d ≤ a → v^d ∈ ball S r) :
    Y.card ≤ (n^2)^j * (Y.image fun v => v^a).card := by
  induction j generalizing Y a with
  | zero =>
    have : a = 1 := by norm_num at ha';omega
    simp [this]
  | succ j ih =>
    by_cases one : a = 1
    · simp only [one,pow_one,image_id']
      exact Nat.le_mul_of_pos_left _ (pow_pos (pow_pos (by have := hn.size;omega) _) _)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd one
    have e := Nat.mul_div_cancel' hd
    have v : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
    have u : a/p ≤ 2^j := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      exact (Nat.mul_le_mul_right _ hp.two_le).trans ((le_of_eq e).trans
        (ha'.trans_eq (pow_succ' _ _)))
    let Z := Y.image fun y => y^p
    have c : Y.card ≤ n^2*Z.card := by
      refine card_le_mul_card_image (f:=fun y => y^p) Y (n^2) ?_
      intro w _
      refine few_roots hn hr sep hp ?_ (fun y hy => mark y (mem_filter.mp hy).1)
        (fun y hy => (mem_filter.mp hy).2)
      intro y hy
      simpa using paid y (mem_filter.mp hy).1 1 one_pos ha
    have d := ih (Y:=Z) v u (by
      intro w hw
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
      exact (mark _ hb).power hp.pos) (by
        intro w hw d dp dd
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
        rw [← pow_mul]
        exact paid b hb _ (Nat.mul_pos hp.pos dp) ((Nat.mul_le_mul_left _ dd).trans_eq e))
    unfold Z at d
    rw [image_image,show ((fun v : A n => v^(a/p)) ∘ (fun y => y^p)) = (fun v => v^a) by
      ext1 v
      simp only [Function.comp_apply,←pow_mul,e]] at d
    rw [pow_succ',mul_assoc]
    exact c.trans (Nat.mul_le_mul_left _ d)

def rootFactor (n : ℕ) := (n^2)^⌈6*log (n:ℝ)⌉₊

lemma root_count (hn : Room n) (hr : 0 ≤ r) (sep : Tight S (2*r))
    (ha : 0 < a) (ha' : a ≤ n^3)
    (mark : ∀ v ∈ Y, Balanced v)
    (paid : ∀ v ∈ Y, ∀ d : ℕ, 0 < d → d ≤ a → v^d ∈ ball S r) :
    Y.card ≤ rootFactor n * (Y.image fun v => v^a).card := by
  apply lift_roots hn hr sep _ ha _ mark paid
  apply ha'.trans
  suffices (n:ℝ)^3 ≤ 2^⌈6*log (n:ℝ)⌉₊ by exact_mod_cast this
  have np := hn.pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [Nat.le_ceil (6*log (n:ℝ)),mul_le_mul_of_nonneg_left
    Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) ⌈6*log (n:ℝ)⌉₊),hn.plus]

end Diameter250.Code
end
end

section
/- Improved/ShortOrbits.lean -/
/-!
# Paying for the ambiguity of the root

On a set of conjugators of length at most 3r we can pass from
conjugating a power to conjugating the original element. In an
individual fibre of the power map, only the short centraliser of
the original element and the root count are needed.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n N a : ℕ} {w : A n} {S U : Finset (A n)} {r : ℝ}
open Classical

structure Prepared (S : Finset (A n)) (r : ℝ) (w : A n) (N : ℕ) : Prop where
  room : Room n
  pos : 0 ≤ r
  sep : Tight S (14*r)
  balance : Balanced w
  upper : N ≤ n^3
  powers : ShortPowers S r w N

namespace Prepared
variable (pr : Prepared S r w N)
include pr

lemma compare (sub : U ⊆ ball S (3*r)) (ha : 0 < a) (ha' : a ≤ N) :
    (U.image (signal w)).card ≤ rootFactor n * (U.image (signal (w^a))).card := by
  have r0 := pr.pos
  have u := root_count (Y:=U.image (signal w)) pr.room (by positivity : 0 ≤ 7*r)
    (pr.sep.mono (by linarith)) ha (ha'.trans pr.upper) (by
      intro v hv
      obtain ⟨z,_,rfl⟩ := mem_image.mp hv
      exact pr.balance.signal z) (by
        intro v hv d hd e
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
        rw [signal,conj_pow,show 7*r = r+2*(3*r) by ring]
        exact conjugate_length r0 (by positivity) (pr.powers _ hd (e.trans ha')) (sub hz))
  rw [image_image,show ((fun v : A n => v^a) ∘ signal w) = signal (w^a) by
    ext1 v
    rw [Function.comp_apply,signal,signal,conj_pow]] at u
  exact u

lemma conjugates_bound (ha : 0 < a) (ha' : a ≤ N) :
    (ball S r).card ≤ (commuters S (6*r) w).card *
      (rootFactor n * (conjugates S r (w^a)).card) := by
  have r0 := pr.pos
  exact (conjugates_card _ r0 w).trans (Nat.mul_le_mul_left _
    (pr.compare (ball_mono (by linarith : r ≤ 3*r)) ha ha'))

lemma fibre {I : Type*} {T : Finset I} (f : I → A n)
    (ha : 0 < a) (ha' : a ≤ N) (short : ∀ i ∈ T, f i ∈ ball S (3*r))
    (inj : Set.InjOn f ↑T)
    (same : ∀ i ∈ T, ∀ j ∈ T, (f i)⁻¹*w^a*f i = (f j)⁻¹*w^a*f j) :
    T.card ≤ (commuters S (6*r) w).card * rootFactor n := by
  let U := T.image fun i => (f i)⁻¹
  have small : U ⊆ ball S (3*r) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_ball_inv (short i hi)
  have one : (U.image (signal (w^a))).card ≤ 1 := by
    rw [card_le_one]
    intro y hy z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
    simpa only [signal,inv_inv] using same i hi j hj
  have cost := (pr.compare small ha ha').trans (Nat.mul_le_mul_left _ one)
  rw [mul_one] at cost
  have r0 := pr.pos
  refine le_trans (card_le_mul_card_image_of_maps_to
    (f:=fun i => signal w (f i)⁻¹) (s:=T) (t:=U.image (signal w))
    (fun i hi => mem_image.mpr ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩) _ ?_) (Nat.mul_le_mul_left _ cost)
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  refine card_le_card_of_injOn (fun j => f j * (f i)⁻¹) ?_ ?_
  · intro j hj
    obtain ⟨hT,eq⟩ := mem_filter.mp hj
    refine mem_commuters.mpr ⟨?_,commute_of_same_conjugate ?_⟩
    · rw [show 6*r=3*r+3*r by ring]
      exact mem_ball_mul (by positivity) (by positivity) (short _ hT) (mem_ball_inv (short _ hi))
    simpa only [signal,inv_inv] using eq
  intro x hx y hy e
  exact inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mul_right_cancel e)

end Prepared
end Diameter250.Code
end
end
