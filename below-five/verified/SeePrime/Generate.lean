import SeePrime.Reach

/-!
# A displacement version of Schreier generation
-/
open Finset Ten.Law
open scoped Classical
noncomputable section
namespace SeePrime
variable {G T : Type*} [Group G] {U : Set G} {D : Gauge G} {R : ℝ}
    {C J : Subgroup G} {f : G → T} {B : Finset T} {g : G}


variable {r : ℝ} {L : Subgroup G}

theorem Representatives.generate (s : Representatives (Subgroup.closure U) C D r)
    (sub : C ≤ Subgroup.closure U) (pr : 0 ≤ r) (pR : 0 ≤ R)
    (cost : ∀ u ∈ U, D.dist u ≤ R)
    (short : ∀ g ∈ C, D.dist g ≤ 2*r+R → g ∈ L) :
    C ≤ L := by
  let J := Subgroup.closure U
  let ok (x : G) := ∀ w ∈ J, D.dist w ≤ r → w⁻¹*x ∈ C → w⁻¹*x ∈ L
  have step (u : G) (low : D.dist u ≤ R) (x : G) (mem : x ∈ J)
      (ih : ok x) : ok (u*x) := by
    intro w _ bound h
    obtain ⟨v,hv,c,m⟩ := s x mem
    have a : w⁻¹*u*v ∈ C := by
      simpa [mul_assoc] using C.mul_mem h (C.inv_mem m)
    have b : D.dist (w⁻¹*u*v) ≤ 2*r+R := by
      linarith only [D.triangle (w⁻¹*u) v,D.triangle w⁻¹ u,D.rev w,bound,low,c]
    simpa [mul_assoc] using L.mul_mem (short _ a b) (ih v hv c m)
  have all (x : G) (hx : x ∈ J) : ok x := by
    induction hx using Subgroup.closure_induction_left with
    | one =>
      intro w _ b h
      exact short _ h (by rw [mul_one,D.rev]; linarith only [b,pr,pR])
    | mul_left u hu x hx ih => exact step _ (cost u hu) _ hx ih
    | inv_mul_cancel u hu x hx ih =>
      exact step u⁻¹ (by rw [D.rev]; exact cost u hu) _ hx ih
  intro x hx
  simpa only [inv_one,one_mul] using all x (sub hx) 1 J.one_mem
    (by rw [D.unit]; exact pr) (by simpa only [inv_one,one_mul] using hx)

variable {F : Type*} [Group F] [Fintype F]

def marking (f : C →* F) (D : Gauge G) (r : ℝ) :=
  univ.filter (fun y => ∃ g : C, D.dist g.val ≤ r ∧ f g = y)

theorem mem_mark {f : C →* F} {y : F} :
    y ∈ marking f D r ↔ ∃ g : C, D.dist g.val ≤ r ∧ f g = y := by
  simp only [marking,mem_filter,mem_univ,true_and]

theorem mark_top {f : C →* F} (onto : Function.Surjective f)
    (gen : ∀ L : Subgroup G, (∀ g ∈ C, D.dist g ≤ r → g ∈ L) → C ≤ L) :
    Subgroup.closure (marking f D r : Set F) = ⊤ := by
  let N := Subgroup.closure (marking f D r : Set F)
  have sub : C ≤ (N.comap f).map C.subtype := by
    apply gen
    intro g hg cost
    let w : C := ⟨g,hg⟩
    exact ⟨w,Subgroup.subset_closure (show f w ∈ (marking f D r:Set F) from
      mem_mark.mpr ⟨w,cost,rfl⟩),rfl⟩
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨w,m,e⟩ := sub x.property
  have a : w=x := Subtype.ext e
  subst w
  exact m

#print axioms Representatives.generate
#print axioms mark_top
end SeePrime
end
