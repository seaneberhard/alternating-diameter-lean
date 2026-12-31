import Vacancy.Sparse

/-!
# A double count for choosing more pins

Start with a fixed pin set P, a set Y outside it, and an integer M.
Index one family by M-sets T and the other by (M+2)-sets A in Y.
A move from x to y fixing T supplies a vacancy edge on A = T ∪ {x,y}.
The map also remembers the ordered pair, so T is recoverable.
-/
open Finset Equiv Real JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P A Y T : Finset Ω} {R : ℝ} {x y : Ω} {M : ℕ}

def move (f : G →* Perm Ω) (d : Gauge G) (P T : Finset Ω) (R : ℝ) (x y : Ω) :=
  x ≠ y ∧ ∃ g, d.dist g ≤ R ∧ Fixes f g P ∧ Fixes f g T ∧ f g x=y

def arrows (E : Ω → Ω → Prop) (Y : Finset Ω) := (Y ×ˢ Y).filter fun v => E v.1 v.2

theorem arrow_iff {E : Ω → Ω → Prop} :
    (x,y) ∈ arrows E A ↔ (x ∈ A ∧ y ∈ A) ∧ E x y := by
  rw [arrows,mem_filter,mem_product]

theorem filter_sum {β : Type*} (D : Finset β) (p : β → Prop) :
    (D.filter p).card = ∑ z ∈ D, if p z then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem arrow_count (E : Ω → Ω → Prop) (Y : Finset Ω) :
    (arrows E Y).card = pairs E Y := by
  unfold pairs nbr arrows
  rw [filter_sum,sum_product]
  exact sum_congr rfl (fun x _ => (filter_sum _ _).symm)

def marked (D : Finset (Finset Ω)) (F : Finset Ω → Finset (Ω × Ω)) :=
  D.sigma F

theorem marked_count (D : Finset (Finset Ω)) (F : Finset Ω → Finset (Ω × Ω)) :
    (marked D F).card = ∑ T ∈ D, (F T).card := card_sigma _ _

def add_pair (z : Σ _ : Finset Ω, Ω × Ω) : Σ _ : Finset Ω, Ω × Ω :=
  ⟨insert z.2.1 (insert z.2.2 z.1),z.2⟩

def drop_pair (z : Σ _ : Finset Ω, Ω × Ω) : Σ _ : Finset Ω, Ω × Ω :=
  ⟨(z.1.erase z.2.1).erase z.2.2,z.2⟩

theorem transfer (f : G →* Perm Ω) (d : Gauge G) (P Y : Finset Ω) (M : ℕ) (R : ℝ) :
    (∑ T ∈ Y.powersetCard M, pairs (move f d P T R) (Y \ T)) ≤
       ∑ A ∈ Y.powersetCard (M+2), pairs (edge f d P A R) A := by
  let D := Y.powersetCard M
  let D' := Y.powersetCard (M+2)
  let F (T) := arrows (move f d P T R) (Y \ T)
  let F' (A) := arrows (edge f d P A R) A
  suffices h : (marked D F).card ≤ (marked D' F').card by
    simpa only [marked_count,F,F',D,D',arrow_count] using h
  have carryPair (z) (hz : z ∈ marked D F) : add_pair z ∈ marked D' F' ∧ drop_pair (add_pair z) = z := by
    obtain ⟨T,x,y⟩ := z
    obtain ⟨m,t⟩ := mem_sigma.mp hz
    obtain ⟨sub,size⟩ := mem_powersetCard.mp m
    obtain ⟨⟨hx,hy⟩,ne,g,c,p,fix,e⟩ := arrow_iff.mp t
    obtain ⟨ax,ox⟩ := mem_sdiff.mp hx
    obtain ⟨ay,oy⟩ := mem_sdiff.mp hy
    have xx : x ∉ insert y T := by simp [ne,ox]
    constructor
    · apply mem_sigma.mpr
      refine ⟨mem_powersetCard.mpr ⟨insert_subset ax (insert_subset ay sub),?_⟩,?_⟩
      · change (insert x (insert y T)).card=M+2
        rw [card_insert_of_notMem xx,card_insert_of_notMem oy,size]
      · change (x,y) ∈ arrows _ (insert x (insert y T))
        refine arrow_iff.mpr ⟨by simp,ne,g,c,p,e,?_⟩
        intro v hv vx vy
        exact fix v (by simpa [add_pair,vx,vy] using hv)
    · simp only [drop_pair,add_pair,erase_insert xx,erase_insert oy]
  apply card_le_card_of_injOn add_pair (fun z hz => (carryPair z hz).1)
  exact fun z hz w hw e => (carryPair z hz).2.symm.trans ((congrArg drop_pair e).trans (carryPair w hw).2)

#print axioms transfer
end Vacancy
end
