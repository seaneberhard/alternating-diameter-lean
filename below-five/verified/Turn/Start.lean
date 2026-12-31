import Turn.Descend

/-!
# Starting the descent with the whole image group
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}
variable {B : Type*} [CommGroup B] {f : G →* MulAut B} {W T L : Subgroup B}
    {obs : Ω → Subgroup B}

variable {m : ℕ} {A : Fin n → Subgroup B}

theorem room (s : Profile f A m) (low : m < n) (ne : W ≠ ⊥) :
    ∃ i, ¬ W ≤ A i := by
  by_contra! no
  apply ne
  apply (eq_bot_iff_forall _).mpr
  intro v hv
  by_contra nv
  have cover : univ ⊆ marks A v := fun i _ => mem_filter.mpr ⟨mem_univ _,no i hv⟩
  have b := (card_le_card cover).trans (s.few _ nv)
  rw [card_univ,Fintype.card_fin] at b
  exact low.not_ge b

theorem start [Finite G] [Finite B] [Nontrivial B]
    (s : Profile f A m) (low : m < n) (q23 : q = 2 ∨ q = 3)
    (sec : Sections G q b) (limit : b*n^4 < 2^d) :
    Small f n (n^(3*d)) := by
  let _ := onSubgroups f
  have obs : Obeys f (id : Subgroup B → Subgroup B) := by
    intro g L v m
    exact ⟨v,m,rfl⟩
  obtain ⟨T,_,w⟩ := atom f (⊤:Subgroup G) (W:=⊤) top_ne_bot
    (fun _ _ _ _ => mem_top _)
  obtain ⟨i,miss⟩ := room s low w.ne
  have seen := w.view (x:=A i) obs miss
  have hit (L : Subgroup B) (h : L ∈ orbit (⊤:Subgroup G) (A i)) :
      ∃ j, A j = L := by
    obtain ⟨g,rfl⟩ := h
    obtain ⟨j,e⟩ := s.moves g.val i
    exact ⟨j,e.symm⟩
  apply finish q23 sec obs limit seen
  · choose code hcode using hit
    let idc := fun L : orbit (⊤:Subgroup G) (A i) => code _ L.property
    have inj : Function.Injective idc := by
      intro a b e
      exact Subtype.ext ((hcode _ a.property).symm.trans
        ((congrArg A e).trans (hcode _ b.property)))
    exact (Nat.card_le_card_of_injective idc inj).trans_eq (Nat.card_fin n)
  intro L h
  obtain ⟨j,rfl⟩ := hit L h
  exact s.small j

theorem result [Finite G] [Finite B] [Nontrivial B]
    (s : Profile f A m) (low : m < n) (hit : FaithfulOn f ⊤)
    (avoid : Avoid n k m) (hk : 0 < k) (small : Nat.card B ≤ 2^(n^2))
    (q23 : q = 2 ∨ q = 3) (cp : Nat.Coprime q (Nat.card B))
    (limit : n^(6*k+4) < 2^d) : Small f n (n^(3*d)) := by
  have prime : q.Prime := by rcases q23 with rfl|rfl <;> decide
  rw [pow_add] at limit
  exact start s low q23 (s.sections hit avoid hk small prime cp) limit

#print axioms start
#print axioms result
end Turn
end
