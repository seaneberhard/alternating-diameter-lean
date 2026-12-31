import Batch.Realise

/-!
# A first failure of commutation, with the pin sets tracked

The output pins need not contain the initial ones. They are precisely
those used at the first failing batch. The inner and outer radii still
hold at that batch.
-/
open Real Finset Equiv Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree
open scoped Classical
noncomputable section
namespace Pinned
variable {n k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k} (p : Plan n)
  {α : Type} [Fintype α] {B : α → Set (Fin n)} {K : Subgroup (A n)}
  {f : K →* Perm α} {X : Finset (Fin n)} {P : Finset α}

def Outcome (d : Gauge (A n)) (bound v t small middle large : ℝ) :=
  ∃ (Y : Finset (Fin n)) (U : Set (A n)) (x y : A n),
    (Y.card:ℝ) ≤ bound ∧ moves d v Y ⊆ U ∧ U ⊆ moves d t Y ∧
    (∀ g ∈ U, g⁻¹ ∈ U) ∧ num n 3.998 ≤ (Fintype.card U:ℝ) ∧
    Failure U d small middle large x y

theorem Plan.find (gen : Subgroup.closure S = ⊤) (bad : ShortCycles.Remaining S ξ)
    (C : Chart B K f p.e) (inside : moves (motion ξ) p.t X ⊆ K)
    (keys : P.image C.key ⊆ X) (split : Vacancy.Split f (Vacancy.limit (motion ξ) K) n p.r P)
    (room : X.card ≤ p.a*p.q) (many : p.b ≤ Fintype.card α)
    (degree : Fintype.card α ≤ n) (size : weight B p.b) :
    Outcome (motion ξ) (X.card+2*(p.D:ℝ)*Vacancy.width n) p.v p.t p.small p.middle p.large := by
  let L := p.ledger gen bad
  let E := p.realise gen bad C inside keys split
  let chain := trimmed L (X.card+2*p.D*Vacancy.width n)
  obtain ⟨z,initial⟩ := beginKeyed (M:=Vacancy.width n) (D:=p.D) X room
  obtain ⟨i,x,y,stop⟩ := E.find chain p.hn z initial many (degree.trans_lt p.deep) size
    (fun z => p.entry z) (fun _ => rfl) p.t_nonneg p.reach_cost
    (fun z => L.short (p.entry z).val) p.low p.hi p.paid p.limit bad.tests.close
    bad.short bad.atFailure bad.many
  have a := L.sandwich i.val
  exact ⟨allPins i.val.val,chain.alphabet i,x,y,by exact_mod_cast i.property,
    a.1,a.2,chain.symmetric i,L.enough i.val,stop⟩

theorem Plan.produce (gen : Subgroup.closure S = ⊤) (bad : ShortCycles.Remaining S ξ)
    (all : Vacancy.Uniform (motion ξ) p.r) (C : Chart B K f p.e)
    (inside : moves (motion ξ) p.t X ⊆ K)
    (room : (X.card:ℝ)+10008*(log (n:ℝ))^2 ≤ (p.a:ℝ)*p.q)
    (many : p.b ≤ Fintype.card α) (degree : Fintype.card α ≤ n) (size : weight B p.b) :
    Outcome (motion ξ) ((X.card:ℝ)+10008*(log (n:ℝ))^2+2*p.D*Vacancy.width n)
      p.v p.t p.small p.middle p.large := by
  obtain ⟨P,bound,split⟩ := all K f degree
  let Z := X ∪ P.image C.key
  have b : (Z.card:ℝ) ≤ (X.card:ℝ)+10008*(log (n:ℝ))^2 := by
    have h : Z.card ≤ X.card+P.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    exact le_trans (by exact_mod_cast h : (Z.card:ℝ) ≤ (X.card:ℝ)+P.card) (add_le_add le_rfl bound)
  have ok : Z.card ≤ p.a*p.q := by exact_mod_cast b.trans room
  obtain ⟨Y,U,x,y,c,rest⟩ := p.find gen bad C ((moves_sub subset_union_left).trans inside)
    subset_union_right split ok many degree size
  exact ⟨Y,U,x,y,c.trans (add_le_add b le_rfl),rest⟩

#print axioms Plan.find
#print axioms Plan.produce
end Pinned
end
