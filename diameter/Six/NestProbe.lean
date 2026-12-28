import Six.OrbitExposeTail
import Six.OrbitSwap

/-! Uniform conditional estimate for fresh links (paper.tex lines 968–975).
A probe fixes an edge with at least one endpoint not assigned in the
corresponding colour. Conditioning events may have zero probability. -/

noncomputable section
open Classical Equiv Finset
namespace Six.NestProbe
open OrbitExpose OrbitTail OrbitCount NestChain

variable {n : ℕ}

abbrev Link (n : ℕ) := Bool × Bool × Fin n × Fin n

def ok (h : Perm (Fin n)) (g : Pair n) (l : Link n) :=
  act (first h g) (second h g) (l.1,l.2.1) l.2.2.1 = l.2.2.2

def touched (l : Link n) (c : Bool) (x : Fin n) :=
  l.1 = c ∧ (l.2.2.1 = x ∨ l.2.2.2 = x)

inductive Fresh (S : Bool → Finset (Fin n)) : List (Link n) → Prop where
  | nil : Fresh S []
  | snoc {L : List (Link n)} {l : Link n} (hl : Fresh S L) (hne : l.2.2.1 ≠ l.2.2.2)
      (hf : ∃ x, touched l l.1 x ∧ x ∉ S l.1 ∧ ∀ a ∈ L, ¬ touched a l.1 x) :
      Fresh S (L ++ [l])

def Depends (S : Bool → Finset (Fin n)) (C : Pair n → Prop) : Prop :=
  ∀ g g' : Pair n, (∀ x ∈ S false, g.1 x = g'.1 x) →
    (∀ x ∈ S true, g.2 x = g'.2 x) → C g → C g'



open OrbitSwap

variable {K : ℕ} {C : Pair n → Prop} {S : Bool → Finset (Fin n)}
    {L : List (Link n)} {l : Link n} {x : Fin n}

private def seen (L : List (Link n)) (c : Bool) : Finset (Fin n) :=
  univ.filter fun x => ∃ a ∈ L, touched a c x

private lemma seen_card (L : List (Link n)) (c : Bool) : (seen L c).card ≤ 2*L.length := by
  induction L with
  | nil => simp [seen]
  | cons a L ih =>
    have sub : seen (a::L) c ⊆ insert a.2.2.1 (insert a.2.2.2 (seen L c)) := by
      intro x hx
      obtain ⟨b,hb,ht⟩ := (mem_filter.mp hx).2
      rcases List.mem_cons.mp hb with rfl | hm
      · rcases ht.2 with rfl | rfl <;> simp
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,b,hm,ht⟩))
    have h0 := card_le_card sub
    have h1 := card_insert_le a.2.2.1 (insert a.2.2.2 (seen L c))
    have h2 := card_insert_le a.2.2.2 (seen L c)
    rw [List.length_cons]
    omega

private lemma ok_iff (h : Perm (Fin n)) (g : Pair n) (l : Link n) :
    ok h g l ↔ signed h l.2.1 (proj g l.1 l.2.2.1) = proj g l.1 l.2.2.2 := by
  rw [← show proj g l.1 (step h g (l.1,l.2.1) l.2.2.1) =
    signed h l.2.1 (proj g l.1 l.2.2.1) from transport _ _ (l.1,l.2.1) _,
    (proj g l.1).injective.eq_iff]
  rfl

private lemma Depends.proj_eq (h : Perm (Fin n)) (hc : Depends S C) (L : List (Link n)) :
    Depends (fun c => S c ∪ seen L c) (fun g => C g ∧ ∀ a ∈ L, ok h g a) := by
  rintro g g' p q ⟨hC, hall⟩
  have he (c : Bool) (y : Fin n) (hy : y ∈ seen L c) : proj g c y = proj g' c y := by
    cases c
    · exact p y (mem_union_right _ hy)
    · exact q y (mem_union_right _ hy)
  refine ⟨hc g g' (fun x hx => p x (mem_union_left _ hx))
    (fun x hx => q x (mem_union_left _ hx)) hC, ?_⟩
  intro a ha
  have h₁ : a.2.2.1 ∈ seen L a.1 := mem_filter.mpr
    ⟨mem_univ _,a,ha,rfl,Or.inl rfl⟩
  have h₂ : a.2.2.2 ∈ seen L a.1 := mem_filter.mpr
    ⟨mem_univ _,a,ha,rfl,Or.inr rfl⟩
  rw [ok_iff, ← he _ _ h₁, ← he _ _ h₂, ← ok_iff]
  exact hall a ha

/-- Orient the constraint so x is the coordinate whose image is prescribed. -/
private lemma orient (h : Perm (Fin n)) (hne : l.2.2.1 ≠ l.2.2.2) (hx : touched l l.1 x) :
    ∃ (y : Fin n) (t : Perm (Fin n)), y ≠ x ∧
      ∀ g : Pair n, ok h g l → t (proj g l.1 y) = proj g l.1 x := by
  rcases hx.2 with rfl | rfl
  · refine ⟨l.2.2.2, (signed h l.2.1)⁻¹, hne.symm, fun g e => ?_⟩
    exact (signed h l.2.1).symm_apply_eq.mpr ((ok_iff h g l).mp e).symm
  · exact ⟨l.2.2.1, signed h l.2.1, hne, fun g => (ok_iff h g l).mp⟩

private lemma stable (hc : Depends S C) (c : Bool) (x z : Fin n)
    (hx : x ∉ S c) (hz : z ∉ S c) (g : Pair n) (he : C (twist c x z g)) : C g := by
  have eq (b : Bool) (y : Fin n) (hy : y ∈ S b) :
      proj (twist c x z g) b y = proj g b y := by
    rw [twist_proj]
    by_cases e : b = c
    · subst b
      rw [ite_eq_left rfl, Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hy hx)
        (ne_of_mem_of_not_mem hy hz)]
    · rw [ite_eq_right e]
  exact hc _ _ (eq false) (eq true) he

/-- Keeping only the coordinates exposed in the relevant colour is important
when the other colour has already been queried at x. Swapping x with each
available z produces at most one successful z for each permutation pair. -/
theorem one_link (h : Perm (Fin n)) (hc : Depends S C)
    (hne : l.2.2.1 ≠ l.2.2.2) (hx : touched l l.1 x) (hf : x ∉ S l.1) :
    ((n:ℝ) - (S l.1).card - 1) * uniform (fun g => C g ∧ ok h g l) ≤ uniform C := by
  obtain ⟨y,t,hy,ho⟩ := orient h hne hx
  let U := univ \ insert y (S l.1)
  let m := (Fintype.card (Pair n):ℝ)⁻¹
  let target (g : Pair n) := (proj g l.1).symm (t (proj g l.1 y))
  have per (z : Fin n) (hz : z ∈ U) :
      uniform (fun g => C g ∧ ok h g l) ≤
      ∑ g : Pair n, if target g = z then (if C g then m else 0) else 0 := by
    have hz' : z ∉ S l.1 := fun hz' => (mem_sdiff.mp hz).2 (mem_insert_of_mem hz')
    have hyz : y ≠ z := fun e => (mem_sdiff.mp hz).2 (mem_insert.mpr (Or.inl e.symm))
    unfold uniform event
    rw [← Equiv.sum_comp (shift l.1 x z)]
    refine sum_le_sum fun g _ => ?_
    rw [show shift l.1 x z g = twist l.1 x z g from rfl]
    split
    · rename_i hg
      have he := ho _ hg.2
      rw [twist_proj, ite_eq_left rfl, Perm.mul_apply, Perm.mul_apply,
        swap_apply_left, swap_apply_of_ne_of_ne hy hyz] at he
      have ht : target g = z := (proj g l.1).symm_apply_eq.mpr he
      rw [ite_eq_left ht, ite_eq_left (stable hc _ x z hf hz' g hg.1)]
    · unfold m
      split_ifs <;> positivity
  have hcard : (n:ℝ) - (S l.1).card - 1 ≤ (U.card:ℝ) := by
    have hs := Nat.cast_le (α:=ℝ) |>.mpr (card_insert_le y (S l.1))
    have hu : U.card + (insert y (S l.1)).card = n := by
      simpa only [card_univ, Fintype.card_fin] using
        card_sdiff_add_card_eq_card (subset_univ (insert y (S l.1)))
    have hu' : (U.card:ℝ) + (insert y (S l.1)).card = n := by exact_mod_cast hu
    push_cast at hs
    linarith only [hs, hu']
  have sum := sum_le_sum per
  rw [sum_const, nsmul_eq_mul, sum_comm] at sum
  refine (mul_le_mul_of_nonneg_right hcard (nn _)).trans (sum.trans ?_)
  unfold uniform event
  refine sum_le_sum fun g _ => ?_
  rw [sum_ite_eq]
  unfold m
  split
  · exact le_rfl
  · split <;> positivity

private lemma fixed_price (h : Perm (Fin n)) (hc : Depends S C)
    (hs : ∀ c, (S c).card ≤ K) (hl : Fresh S L) {d : ℝ} (hd : 0 < d)
    (hn : d + K + 2*L.length + 2 ≤ (n:ℝ)) :
    uniform (fun g => C g ∧ ∀ l ∈ L, ok h g l) ≤ (1/d)^L.length * uniform C := by
  induction hl with
  | nil => simp
  | @snoc L l hl hne hf ih =>
    obtain ⟨x, hx, hsx, hfree⟩ := hf
    let P := fun g => C g ∧ ∀ a ∈ L, ok h g a
    have hnot : x ∉ S l.1 ∪ seen L l.1 := by
      intro hm
      rcases mem_union.mp hm with h1|h2
      · exact hsx h1
      · obtain ⟨a,ha,ht⟩ := (mem_filter.mp h2).2
        exact hfree a ha ht
    have bound := one_link h (hc.proj_eq h L) hne hx hnot
    have hu : (S l.1 ∪ seen L l.1).card ≤ K + 2*L.length :=
      (card_union_le _ _).trans (Nat.add_le_add (hs _) (seen_card _ _))
    have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hn ⊢
    push_cast at hu'
    have price : d ≤ (n:ℝ) - (S l.1 ∪ seen L l.1).card - 1 := by linarith only [hn, hu']
    have event_eq : (fun g => C g ∧ ∀ a ∈ L ++ [l], ok h g a) =
        (fun g => P g ∧ ok h g l) := by
      funext g
      apply propext
      constructor
      · rintro ⟨hc',ha⟩
        exact ⟨⟨hc',fun a e => ha a (List.mem_append_left _ e)⟩,
          ha l (List.mem_append_right _ (List.mem_singleton_self l))⟩
      · rintro ⟨⟨hc',ha⟩,hb⟩
        refine ⟨hc',fun a' hmem => ?_⟩
        rcases List.mem_append.mp hmem with h' | h'
        · exact ha a' h'
        rw [List.mem_singleton.mp h']
        exact hb
    rw [one_div] at ih
    rw [event_eq, pow_succ', mul_assoc, one_div d, inv_mul_eq_div, le_div_iff₀ hd, mul_comm]
    exact (mul_le_mul_of_nonneg_right price (nn _)).trans
      (bound.trans (ih (by linarith only [hn])))

/-- The joint price of all probes, including conditioning by the old cells.
The bound is valid whether or not the conditioning event has positive mass. -/
theorem fresh_uniform (h : Perm (Fin n)) (hc : Depends S C)
    (hs : ∀ c, (S c).card ≤ K) (hl : Fresh S L) (hn : K + 2*L.length + 10 ≤ n) :
    uniform (fun g => C g ∧ ∀ l ∈ L, ok h g l) ≤
      (1 / ((n:ℝ) - K - 2*L.length - 2))^L.length * uniform C := by
  have e := Nat.cast_le (α:=ℝ) |>.mpr hn
  push_cast at e
  exact fixed_price h hc hs hl (by linarith only [e]) (by linarith)

end Six.NestProbe


namespace Six.NestProbe
open OrbitExpose OrbitTail OrbitExposeTail OrbitFreshPath NestChain

variable {n j : ℕ} {h : Perm (Fin n)} {g : Pair n}
    {P : Prior n j} {U : Prior n j × Prior n j}

/-- The departure point is exposed only in the central colour. -/
def assigned (P : Prior n j) (z : Fin n) (b : Bool) :=
  if b = axis j true then insert z (univ.image P) else univ.image P

theorem mem_assigned (P : Prior n j) (z : Fin n) (b : Bool) (x : Fin n)
    (h : x ∈ assigned P z b) : x ∈ univ.image P ∨ (b = axis j true ∧ x = z) := by
  unfold assigned at h
  split at h
  · rename_i he
    rcases mem_insert.mp h with rfl | hp
    · exact Or.inr ⟨he,rfl⟩
    · exact Or.inl hp
  · exact Or.inl h

theorem assigned_card (P : Prior n j) (z : Fin n) (b : Bool) :
    (assigned P z b).card ≤ size j + 1 := by
  have him : (univ.image P).card ≤ size j := card_image_le.trans (by simp)
  unfold assigned
  split
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right him _)
  · exact him.trans (Nat.le_succ _)

theorem fork_depends (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : cell P P U g) (z : Fin n) : Depends (assigned P z) (forkCell h P U z) := by
  intro g₁ g₂ e₁ e₂ h₁
  rw [fork_cell_iff hp hc] at h₁ ⊢
  have known (i : Fin (size j)) (b : Bool) : P i ∈ assigned P z b := by
    unfold assigned
    split
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    · exact mem_image_of_mem _ (mem_univ _)
  have equal : centre j g₁ z = centre j g₂ z := by
    unfold centre
    cases ha : axis j true with
    | false => exact e₁ z (by simp [assigned, ha])
    | true => exact e₂ z (by simp [assigned, ha])
  exact ⟨⟨fun i => (e₁ _ (known i _)).symm.trans (h₁.1.1 i),
    fun i => (e₂ _ (known i _)).symm.trans (h₁.1.2 i)⟩, equal.symm.trans h₁.2⟩

end Six.NestProbe
