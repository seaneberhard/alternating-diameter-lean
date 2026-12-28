import Six.OrbitTailSplit
import Six.OrbitSlice

/-! Sum the uniform bounds for individual assignments at the central
departure over all candidate paths, paper.tex lines 968–977. -/

noncomputable section
open Equiv Finset Classical
namespace Six.OrbitTailSum

open NestChain NestKernel OrbitFreshPath OrbitTail OrbitExpose OrbitExposeTail OrbitTailSplit
open NestSigned (steps)

variable {n j : ℕ} {h : Perm (Fin n)} {x : Fin n} {g : Pair n}

/-- Record the labelled candidate, the two assignments there, and the
first new letter. The existence clause removes unrealizable records. -/
abbrev Labels (h : Perm (Fin n)) (j : ℕ) (x : Fin n) :=
  {r : Prior n j × (Prior n j × Prior n j) × Fin n //
    r.1 0 = x ∧ ∃ g : Pair n, Path (first h g) (second h g) (expand j false) r.1 ∧
      forkCell h r.1 r.2.1 r.2.2 g}

def branch (r : Labels h j x) := forkCell h r.val.1 r.val.2.1 r.val.2.2

theorem branch_path (r : Labels h j x) (hg : branch r g) :
    Path (first h g) (second h g) (expand j false) r.val.1 := by
  obtain ⟨q,hp,hc⟩ := r.property.2
  exact cell_path hp hc.1 hg.1

theorem branch_good (r : Labels h j x) (hg : branch r g) : goodRaw h g j x :=
  ⟨r.val.1, r.property.1, branch_path r hg⟩

theorem cover (hg : goodRaw h g j x) : ∃ r : Labels h j x, branch r g := by
  obtain ⟨P,h0,hp⟩ := hg
  let U := (P.trans g.1.toEmbedding, P.trans g.2.toEmbedding)
  let z := fork h g j (P 0)
  have hc : forkCell h P U z g := ⟨⟨fun _ => rfl,fun _ => rfl⟩,rfl⟩
  exact ⟨⟨(P,U,z), h0, g, hp, hc⟩,hc⟩

theorem unique (r s : Labels h j x) (hr : branch r g) (hs : branch s g) : r = s := by
  have hp := (branch_path r hr).unique (branch_path s hs) (r.property.1.trans s.property.1.symm)
  apply Subtype.ext
  refine Prod.ext hp (Prod.ext (Prod.ext ?_ ?_) ?_)
  · apply Function.Embedding.ext
    intro i
    rw [← hr.1.1 i, ← hs.1.1 i, hp]
  · apply Function.Embedding.ext
    intro i
    rw [← hr.1.2 i, ← hs.1.2 i, hp]
  · rw [← hr.2, ← hs.2, hp]

theorem sum_event (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (E : Pair n → Prop)
    (incl : ∀ g, E g → goodRaw h g j x) :
    uniform E = ∑ r : Labels h j x, uniform (fun g => branch r g ∧ E g) := by
  unfold uniform OrbitCount.event
  rw [sum_comm (s := (univ : Finset (Labels h j x)))]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : E g
  · obtain ⟨r,hr⟩ := cover (incl g hg)
    rw [sum_eq_single_of_mem r (mem_univ _), ite_eq_left hg, ite_eq_left (And.intro hr hg)]
    intro s _ he
    exact ite_eq_right fun hs => he (unique s r hs.1 hr)
  · rw [ite_eq_right hg]
    exact (sum_eq_zero fun _ _ => ite_eq_right fun he => hg he.2).symm

theorem sum_good (h : Perm (Fin n)) (j : ℕ) (x : Fin n) :
    uniform (fun g => goodRaw h g j x) = ∑ r : Labels h j x, uniform (branch r) := by
  rw [sum_event h j x _ (fun _ hg => hg)]
  apply sum_congr rfl
  intro r _
  apply congrArg uniform
  funext g
  exact propext ⟨And.left, fun hg => ⟨hg,branch_good r hg⟩⟩

/-- The joint test in a single departure cell only involves the two
continuations outside the occupied letters. -/
def meet (h : Perm (Fin n)) (P : Prior n j) (z : Fin n) (a b : Signs (steps n))
    (g : Pair n) : Prop :=
  TailOK h P z a g ∧ TailOK h P z b g ∧
  eval (first h g) (second h g) (tail j a) z = eval (first h g) (second h g) (tail j b) z

theorem pair_iff (r : Labels h j x) (hg : branch r g) (a b : Signs (steps n)) :
    pairEvent h j x a b g ↔ meet h r.val.1 r.val.2.2 a b g := by
  have hp := branch_path r hg
  have hq : goodRaw h g j (r.val.1 0) := ⟨r.val.1,rfl,hp⟩
  have he : pairEvent h j x a b g = pairEvent h j (r.val.1 0) a b g :=
    congrArg (fun y => pairEvent h j y a b g) r.property.1.symm
  rw [he, pairEvent, and_iff_right hq, keep_iff hp hg, keep_iff hp hg, end_eq hg, end_eq hg]
  rfl

theorem single (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (a : Signs (steps n)) {C : ℝ}
    (est : ∀ (P : Prior n j) (U : Prior n j × Prior n j) (z : Fin n) (g : Pair n),
      Path (first h g) (second h g) (expand j false) P → forkCell h P U z g →
      C * uniform (forkCell h P U z) ≤ uniform (fun g' => forkCell h P U z g' ∧
        TailOK h P z a g')) :
    C * uniform (fun g => goodRaw h g j x) ≤ uniform (pairEvent h j x a a) := by
  rw [sum_event h j x (pairEvent h j x a a) (fun _ he => he.1), sum_good, mul_sum]
  refine sum_le_sum fun r _ => ?_
  obtain ⟨q,hp,hc⟩ := r.property.2
  apply le_trans (est _ _ _ q hp hc)
  apply OrbitSlice.uniform_mono
  intro g hg
  exact ⟨hg.1, (pair_iff r hg.1 a a).mpr ⟨hg.2,hg.2,rfl⟩⟩

theorem double (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (a b : Signs (steps n)) {C : ℝ}
    (est : ∀ (P : Prior n j) (U : Prior n j × Prior n j) (z : Fin n) (g : Pair n),
      Path (first h g) (second h g) (expand j false) P → forkCell h P U z g →
      uniform (fun g' => forkCell h P U z g' ∧ TailOK h P z a g' ∧ TailOK h P z b g' ∧
        eval (first h g') (second h g') (tail j a) z =
          eval (first h g') (second h g') (tail j b) z) ≤ C * uniform (forkCell h P U z)) :
    uniform (pairEvent h j x a b) ≤ C * uniform (fun g => goodRaw h g j x) := by
  rw [sum_event h j x (pairEvent h j x a b) (fun _ he => he.1), sum_good, mul_sum]
  refine sum_le_sum fun r _ => ?_
  obtain ⟨q,hp,hc⟩ := r.property.2
  apply le_trans _ (est _ _ _ q hp hc)
  apply OrbitSlice.uniform_mono
  intro g hg
  exact ⟨hg.1, (pair_iff r hg.1 a b).mp hg.2⟩

end Six.OrbitTailSum
