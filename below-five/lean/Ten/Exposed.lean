import Ten.SignStates
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rare continuation through a fixed exposed graph

Vertices are the two-colour classes of template preimages. Edges are labels.
The graph is encoded by the labels at each vertex. The estimate only needs the
total degree bound, at most J marked vertices, and the minimum degree at
unmarked vertices after trimming. Edge labels may lie outside the orbit of the
letters at the beginning of a block.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Escape

variable {V E X : Type*} {J : ℕ}

/-- Every accepted sign has its incoming label and its outgoing label on the
same list. At an unmarked vertex the three labels of a two-choice state are
distinct, so a list of length two admits at most one continuation. -/
structure Core (V E X : Type*) (ok : X × Bool → Bool → Prop) (J : ℕ) where
  vertices : Finset V
  marked : Finset V
  few : marked.card ≤ J
  ends : V → Finset E
  deg : ∀ v ∈ vertices, v ∉ marked → 2 ≤ (ends v).card
  rank : (∑ v ∈ vertices, (ends v).card) ≤ 2 * vertices.card + 4 * J
  loc : X × Bool → V
  enter : Bool → X → E
  inj : ∀ b, Function.Injective (enter b)
  leave : X × Bool → Bool → E
  stay : ∀ s b, ok s b → loc s ∈ vertices ∧ enter s.2 s.1 ∈ ends (loc s) ∧
    leave s b ∈ ends (loc s)
  turn : ∀ s, loc s ∉ marked → enter s.2 s.1 ≠ leave s false ∧
    enter s.2 s.1 ≠ leave s true ∧ leave s false ≠ leave s true

variable {ok : X × Bool → Bool → Prop} (G : Core V E X ok J)

theorem three (s : X × Bool) (a : ok s false) (b : ok s true)
    (c : G.loc s ∉ G.marked) : 3 ≤ (G.ends (G.loc s)).card := by
  obtain ⟨_,h₁,h₂⟩ := G.stay s false a
  have h₃ := (G.stay s true b).2.2
  obtain ⟨d,e,f⟩ := G.turn s c
  have sub : ({G.enter s.2 s.1,G.leave s false,G.leave s true} : Finset E) ⊆
      G.ends (G.loc s) := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
  have high := card_le_card sub
  simpa [d,e,f] using high

/-- An incidence determines the input uniquely once the phase is given. -/
theorem incidence (B : Finset (X × Bool)) (all : ∀ s ∈ B, ok s false)
    (v : V) :
    (B.filter (fun s => G.loc s = v)).card ≤ 2 * (G.ends v).card := by
  let f (s : X × Bool) := (s.2,G.enter s.2 s.1)
  have injf : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ e
    have h : b = c := congrArg Prod.fst e
    subst c
    have e' := G.inj b (show G.enter b x = G.enter b y from congrArg Prod.snd e)
    rw [e']
  rw [← card_image_of_injective _ injf]
  have sub : (B.filter (fun s => G.loc s = v)).image f ⊆
      (univ : Finset Bool) ×ˢ G.ends v := by
    intro z hz
    obtain ⟨s,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,e⟩ := mem_filter.mp h
    subst v
    exact mem_product.mpr ⟨mem_univ _,(G.stay s false (all s hs)).2.1⟩
  simpa using card_le_card sub

include G in
theorem two_choices (B : Finset (X × Bool)) (all : ∀ s ∈ B, ok s false ∧ ok s true) :
    B.card ≤ 40 * J := by
  let d (v : V) := (G.ends v).card
  let m (v : V) : ℕ := if v ∈ G.marked then 1 else 0
  let b (v : V) := (B.filter fun s => G.loc s = v).card
  have bound (v : V) (hv : v ∈ G.vertices) : b v + 12 ≤ 6 * d v + 12 * m v := by
    have e : b v ≤ 2 * d v := incidence G B (fun s h => (all s h).1) v
    by_cases mark : v ∈ G.marked
    · rw [show m v = 1 from ite_eq_left mark]
      omega
    rw [show m v = 0 from ite_eq_right mark]
    have h : 2 ≤ d v := G.deg v hv mark
    by_cases pos : 0 < b v
    · obtain ⟨s,hs⟩ := card_pos.mp pos
      obtain ⟨hs',e'⟩ := mem_filter.mp hs
      subst v
      have a : 3 ≤ d (G.loc s) := three G s (all s hs').1 (all s hs').2 mark
      omega
    · omega
  have cover : B.card = ∑ v ∈ G.vertices, b v :=
    card_eq_sum_card_fiberwise (f:=G.loc) (fun s h => (G.stay s false (all s h).1).1)
  have mark : (∑ v ∈ G.vertices, m v) ≤ J := by
    unfold m
    rw [← sum_filter, sum_const_nat (fun _ _ => rfl), mul_one]
    exact (card_le_card (show G.vertices.filter (· ∈ G.marked) ⊆ G.marked from
      fun _ h => (mem_filter.mp h).2)).trans G.few
  have budget : (∑ v ∈ G.vertices, d v) ≤ 2 * G.vertices.card + 4 * J := G.rank
  have sum := sum_le_sum bound
  rw [sum_add_distrib, ← cover, sum_const_nat (f:=fun _ => 12) (fun _ _ => rfl),
    sum_add_distrib, ← mul_sum, ← mul_sum] at sum
  omega

include G in
theorem exposed [Fintype X] (A : Bool → Equiv.Perm X)
    (large : ∀ U : Finset X, (∀ x ∈ U, ∀ c, A c x ∈ U) → U.Nonempty → 40 * J < U.card)
    (r : ℕ) (s : X × Bool) :
    count (alternating A ok) (fun _ => 1) ((40*J+1)*r) s ≤ (2^(40*J+1)-1)^r := by
  let B := univ.filter (fun s => ok s false ∧ ok s true)
  exact signs A ok B (fun s a b => mem_filter.mpr ⟨mem_univ s,a,b⟩)
    (two_choices G B (fun s h => (mem_filter.mp h).2)) large r s

end Ten.Escape
end
#print axioms Ten.Escape.two_choices
#print axioms Ten.Escape.exposed
