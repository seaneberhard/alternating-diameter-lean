import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith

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
