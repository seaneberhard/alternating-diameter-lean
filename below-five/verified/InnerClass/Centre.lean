import InnerClass.Detect

/-!
# A collision in the conjugation records yields a central difference
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical commutatorElement
noncomputable section
namespace InnerClass
open NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


open Subgroup
variable {D : Gauge (A n)} {R r : ℝ}

theorem eliminate (out : Restrictions D X U a b) (v : J ≤ span U a)
    (norm : Intersections.Normal (Subgroup.closure U) J)
    (mem : g ∈ J) (cent : g ∈ centralizer (J:Set (A n)))
    (price : D.dist g ≤ (n:ℝ)^(0.520:ℝ) ∨ Cheap D (span U a)) : g = 1 := by
  let Z := J ⊓ centralizer (J:Set (A n))
  have nrm : Subgroup.closure U ≤ normalizer (Z:Set (A n)) := by
    refine le_normalizer_iff.mpr ?_
    intro x hx y hy
    exact ⟨norm _ hx _ hy.1,
      (normal_subgroupOf_iff (centralizer_le_normalizer (J:Set (A n)))).mp
      (normal_subgroupOf_centralizer_normalizer _) y x hy.2 (le_normalizer_iff.mpr norm hx)⟩
  have ab : IsMulCommutative Z := le_centralizer_iff_isMulCommutative.mp
    ((show Z ≤ centralizer (J:Set (A n)) from inf_le_right).trans
      (centralizer_le (show (Z:Set (A n)) ⊆ J from inf_le_left)))
  have z : Z ≤ span U a := inf_le_left.trans v
  have low := z.trans (RegularCells.span_sub out.fail.memA)
  have m : g ∈ Z := ⟨mem,cent⟩
  rcases price with h|h
  · exact out.single.abelian low (le_normalizer_iff.mp nrm) m h
  have e := out.cheap _ ab low nrm (fun _ t => h _ (z t))
  rwa [e,Subgroup.mem_bot] at m

theorem moves (d : Gauge (A n)) (x y : A n) :
    d.dist (x*y*x⁻¹) ≤ d.dist y + 2*d.dist x := by
  linarith only [d.triangle x y,d.triangle (x*y) x⁻¹,d.rev x]

def Full (d : Gauge (A n)) (H : Subgroup (A n)) :=
  ∀ g ∈ H, d.dist g ≤ (n:ℝ)^(0.85:ℝ)

def Rich (d : Gauge (A n)) (H : Subgroup (A n)) :=
  ∀ g ∈ H, g ≠ 1 → (d.dist g ≤ (n:ℝ)^(0.51:ℝ) ∨ Full d H) → n < (cl H g).card

theorem rule (out : Restrictions D X U a b) (g : A n) (m : g ∈ span U a)
    (safe : Safe D R) (v : Finset (A n))
    (gen : span U g = Subgroup.closure (v:Set (A n)))
    (ne : v.Nonempty) (cost : ∀ z ∈ v, D.dist z ≤ R)
    (lift : ∀ z ∈ v, ∃ w ∈ Subgroup.closure U, Ten.LocalBreak.signal g w = z)
    (short : ∀ u ∈ values U (Ten.LocalBreak.signal g), D.dist u ≤ R/2)
    (high : n^reach n < (values U (Ten.LocalBreak.signal g)).card)
    (lim : R ≤ (n:ℝ)^(0.520:ℝ) ∨ Cheap D (span U a)) :
    n < (cl (span U a) g).card := by
  by_contra! small
  have sub := NoAbelian.sub (Intersections.normal U a) m
  obtain ⟨u,hu,w,hw,diff,cent⟩ := detect (Intersections.normal U a) safe ne cost lift
    (fun _ t => sub (contained U g _ t)) short ((Nat.pow_le_pow_left small _).trans_lt high)
  have mem := (span U g).mul_mem (contained U g _ hu) ((span U g).inv_mem (contained U g _ hw))
  rw [←gen] at cent
  apply diff
  apply mul_inv_eq_one.mp
  apply eliminate out sub (Intersections.normal _ _) mem cent
  exact lim.imp_left (fun p => by
    linarith only [p,short _ hu,short _ hw,D.rev w,D.triangle u w⁻¹])

#print axioms rule
end InnerClass
end
