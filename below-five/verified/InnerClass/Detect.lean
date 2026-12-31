import NoAbelian.Result

/-!
# Conjugacy within a normal subgroup

Recording conjugates of a small number of generators of the
normal closure detects every short element modulo the centralizer.
Use the same H-class as the range of every record, by conjugating
back inside H.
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


open Ten.LocalBreak (equivComm)
variable {D : Gauge (A n)} {R : ℝ} {S T' : Finset (A n)}

def cl (H : Subgroup (A n)) (g : A n) := values (H:Set (A n)) (Ten.LocalBreak.signal g)

theorem inside (norm : Normal J H) (z : A n) (hz : z ∈ J)
    (h : g ∈ H) : Ten.LocalBreak.signal a (z⁻¹*g⁻¹*z) ∈ cl H a := by
  have t := norm _ (J.inv_mem hz) _ (H.inv_mem h)
  rw [inv_inv] at t
  exact mem_filter.mpr ⟨mem_univ _,_,t,rfl⟩

theorem read (a z u v : A n)
    (eq : Ten.LocalBreak.signal a (z⁻¹*u⁻¹*z) = Ten.LocalBreak.signal a (z⁻¹*v⁻¹*z)) :
    Ten.LocalBreak.signal a z * (u*v⁻¹) = u*v⁻¹ * Ten.LocalBreak.signal a z := by
  apply (equivComm (Ten.LocalBreak.signal a z) u v).mp
  simpa [Ten.LocalBreak.signal,mul_assoc] using congrArg (fun y => z*y*z⁻¹) eq

theorem detect (norm : Normal J H) (safe : Safe D R)
    (base : S.Nonempty) (cheap : ∀ x ∈ S, D.dist x ≤ R)
    (orbit : ∀ x ∈ S, ∃ z ∈ J, Ten.LocalBreak.signal a z = x)
    (sub : ∀ x ∈ T', x ∈ H) (low : ∀ x ∈ T', D.dist x ≤ R/2)
    (many : (cl H a).card ^ reach n < T'.card) :
    ∃ u ∈ T', ∃ v ∈ T', u ≠ v ∧
      u*v⁻¹ ∈ Subgroup.centralizer (Subgroup.closure (S:Set (A n)) : Set (A n)) := by
  obtain ⟨f,hf,test⟩ := Families.probes safe base cheap
  choose z hz eq using fun i => orbit (f i) (hf i)
  let code (v : A n) (i : Fin (reach n)) := Ten.LocalBreak.signal a ((z i.val)⁻¹*v⁻¹*z i.val)
  let Z := Fintype.piFinset (fun _ : Fin (reach n) => cl H a)
  have mem : ∀ u ∈ T', code u ∈ Z := fun _ m =>
    Fintype.mem_piFinset.mpr (fun i => inside norm _ (hz _) (sub _ m))
  have count : Z.card < T'.card := by simpa only [Z,Fintype.card_piFinset_const] using many
  obtain ⟨u,hu,v,hv,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to count mem
  have c : D.dist (u*v⁻¹) ≤ R := (D.triangle _ _).trans
    (by rw [D.rev];linarith only [low _ hu,low _ hv])
  refine ⟨u,hu,v,hv,ne,Subgroup.mem_centralizer_iff.mpr ?_⟩
  apply Ten.LocalBreak.extend
  exact test _ c (fun i h => (eq i) ▸ read a (z i) u v (congrFun e ⟨i,h⟩))

#print axioms detect
end InnerClass
end
