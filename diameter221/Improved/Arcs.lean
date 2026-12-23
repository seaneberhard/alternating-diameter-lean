import Improved.Fibres

/-!
# Two nearly regular directed graphs on the original letters

Choose a prefix just by averaging. We only need the total number of
edges of the smaller graph and upper bounds on the row and column sizes
of the larger graph. There is no lower bound on individual degrees.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

abbrev Arcs (n : ℕ) := Finset (Fin n × Fin n)

def row (G : Arcs n) (x : Fin n) := univ.filter (fun y => (x,y) ∈ G)
def col (G : Arcs n) (x : Fin n) := univ.filter (fun y => (y,x) ∈ G)

variable {G H : Arcs n} {x y : Fin n} {P : Finset (Fin n)}

@[simp] lemma row_iff : y ∈ row G x ↔ (x,y) ∈ G := by simp [row]
@[simp] lemma col_iff : y ∈ col G x ↔ (y,x) ∈ G := by simp [col]

structure Bounded (G : Arcs n) (d : ℕ) : Prop where
  out : ∀ x, #(row G x) ≤ d
  into : ∀ x, #(col G x) ≤ d
  simple : ∀ x, (x,x) ∉ G

def Action (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) (G H : Arcs n) :=
  ∀ g ∈ ball S (3*r), Pins g P → ∀ {x y}, (x,y) ∈ G → (g.val x,g.val y) ∈ H

structure Diagram (P : Finset (Fin n)) (G H : Arcs n) (d : ℕ) :
    Prop where
  tall : Tall n
  pos : 0 < d
  half : 2*d ≤ n
  pins : P.card ≤ root n
  sub : G ⊆ H
  bounded : Bounded H d
  edges : (1-2*δ n)*n*d ≤ (G.card:ℝ)

variable {X Y Z : Finset (Tuples n (k+2))} {p : Tuples n k}

def atPrefix (Y : Finset (Tuples n (k+2))) (p : Tuples n k) :=
  Y.filter (fun u => dropTwo u = p)

def letters (u : Tuples n (k+2)) := (u 0,u 1)

def slice (Y : Finset (Tuples n (k+2))) (p : Tuples n k) : Arcs n :=
  (atPrefix Y p).image letters

lemma slice_iff : (x,y) ∈ slice Y p ↔
    ∃ u ∈ Y, dropTwo u = p ∧ u 0 = x ∧ u 1 = y := by
  simp only [slice,atPrefix,letters,mem_image,mem_filter,Prod.mk.injEq,and_assoc]

lemma slice_card (Y : Finset (Tuples n (k+2))) (p : Tuples n k) :
    #(slice Y p) = #(atPrefix Y p) := by
  refine card_image_of_injOn ?_
  intro x hx y hy e
  have b : dropTwo x = dropTwo y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  obtain ⟨e₀,e₁⟩ := Prod.mk.inj e
  apply Function.Embedding.ext
  intro i
  cases i using Fin.cases with
  | zero => exact e₀
  | succ j =>
    cases j using Fin.cases with
    | zero => exact e₁
    | succ z => exact DFunLike.congr_fun b z

lemma project_le (room : k+1+2 ≤ n) (reach : Reaches (ball S r) (Tuples n (k+1)))
    (push : Push S r Y Z) (p : Tuples n k)
    (i : Fin (k+2)) (lo : i.val < 2) (x : Fin n) :
    #((atPrefix Y p).filter (fun u => u i = x)) ≤ degree Z := by
  rcases ((atPrefix Y p).filter (fun u => u i = x)).eq_empty_or_nonempty with empty|⟨u,hu⟩
  · simp [empty]
  obtain ⟨hp,hx⟩ := mem_filter.mp hu
  have a := (mem_filter.mp hp).2
  let e := pick i lo
  apply le_trans _ (fibre_le room reach push e (e.trans u))
  apply card_le_card
  intro v hv
  obtain ⟨hm,hy⟩ := mem_filter.mp hv
  obtain ⟨m,hv⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨m,same_pick i lo (hy.trans hx.symm) (hv.trans a.symm)⟩

lemma slice_bound (room : k+1+2 ≤ n) (reach : Reaches (ball S r) (Tuples n (k+1)))
    (push : Push S r Y Z) (p : Tuples n k) : Bounded (slice Y p) (degree Z) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    apply le_trans _ (project_le room reach push p 0 (by simp) x)
    apply le_trans _ (card_image_le (f:=fun u : Tuples n (k+2) => u 1))
    apply card_le_card
    intro y hy
    obtain ⟨u,m,e,a,b⟩ := slice_iff.mp (row_iff.mp hy)
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨m,e⟩,a⟩,b⟩
  · intro x
    apply le_trans _ (project_le room reach push p 1 (by simp) x)
    apply le_trans _ (card_image_le (f:=fun u : Tuples n (k+2) => u 0))
    apply card_le_card
    intro y hy
    obtain ⟨u,m,e,a,b⟩ := slice_iff.mp (col_iff.mp hy)
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨m,e⟩,b⟩,a⟩
  · intro x hx
    obtain ⟨u,_,_,a,b⟩ := slice_iff.mp hx
    exact Fin.zero_ne_one (u.injective (a.trans b.symm))

lemma slice_action (push : Push S (3*r) X Y) (p : Tuples n k) :
    Action S r (univ.image p) (slice X p) (slice Y p) := by
  intro g hg pin x y e
  obtain ⟨u,hu,hp,hx,hy⟩ := slice_iff.mp e
  apply slice_iff.mpr
  refine ⟨g • u,push _ hg _ hu,?_,congrArg g.val hx,congrArg g.val hy⟩
  change g • dropTwo u = p
  rw [hp]
  apply Function.Embedding.ext
  exact fun i => pin _ (mem_image_of_mem _ (mem_univ i))

end Diameter250.Initial
