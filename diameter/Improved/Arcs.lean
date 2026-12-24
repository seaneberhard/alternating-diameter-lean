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
  half : 100*d ≤ 51*n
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
