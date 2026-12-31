import Ten.OrbitThreshold

/-!
# A common set with two tilings by squares

Saturate all exceptional points by sets of size at most 32.
A point outside the saturation gives a nonempty stable set avoiding
every exception. Both groups tile the same set by four-point squares.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] [MulAction G X] {a b c e : G} {P R : Subgroup G}

theorem commuteProduct (ha : a⁻¹ = a) (hb : b⁻¹ = b) (h : (a*b)^2=1) :
    Commute a b := by
  rw [pow_two] at h
  have t := inv_eq_of_mul_eq_one_right h
  rw [mul_inv_rev,hb,ha] at t
  exact t.symm

theorem sweepStable {A : Finset X} {f : X → Finset X}
    (h : ∀ x, Stable a (f x)) : Stable a (A.biUnion f) := by
  intro y hy
  obtain ⟨x,hx,m⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨x,hx,h x _ m⟩

variable [Fintype X]

theorem avoidSmall (ha : a*a=1) (hb : b*b=1) (hc : c*c=1) (he : e*e=1)
    (hab : Commute a b) (hac : Commute a c) (heb : Commute e b) (hec : Commute e c)
    (rel : (a*c*(b*e))^2=1)
    {B : Finset X} (fail : 32*B.card < Fintype.card X) :
    ∃ S : Finset X, S.Nonempty ∧ S.card ≤ 32 ∧ (∀ x ∈ S, x ∉ B) ∧
    Stable a S ∧ Stable b S ∧ Stable c S ∧ Stable e S := by
  rw [pow_two] at rel
  choose f pt sz sa sb sc se using
    (fun x : X => thirty_two ha hb hc he hab hac heb hec rel x)
  let U := B.biUnion f
  have size : U.card < (univ : Finset X).card := by
    rw [card_univ]
    exact (card_biUnion_le_card_mul _ _ 32 (fun x _ => sz x)).trans_lt
      ((Nat.mul_comm _ _).trans_lt fail)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨f x \ U,⟨x,mem_sdiff.mpr ⟨pt x,hx⟩⟩,(card_le_card sdiff_subset).trans (sz x),
    ?_,(sa x).removeTile (sweepStable sa) ha,(sb x).removeTile (sweepStable sb) hb,
    (sc x).removeTile (sweepStable sc) hc,(se x).removeTile (sweepStable se) he⟩
  intro y hy by'
  exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨_,by',pt y⟩)

variable [Fintype G] {D : G → Prop} {K : ℝ}

def SameSquares (P R : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) :=
  ∃ k ∈ Icc 1 8, ∃ S ∈ covers P X K 2 k, S ∈ covers R X K 2 k ∧ S.card = 4*k

theorem squareTest (hn : 0 < Fintype.card X) (p : Ab2 P) (r : Ab2 R)
    (cp : Cut P X K) (cr : Cut R X K) (low : Low D X)
    (test : ¬SameSquares P R X K) : SquareFree D P R := by
  intro a ha b hb c hc e he da db dab dc de dce ac be rel
  have ab := p.cm _ ha _ hb
  have ac' := commuteProduct (p.inv ha) (r.inv hc) ac
  have eb := (commuteProduct (p.inv hb) (r.inv he) be).symm
  have ec := r.cm _ he _ hc
  let A := squareBad P X K a b
  let B := squareBad R X K c e
  have small : (32:ℝ)*((A ∪ B).card:ℝ) < Fintype.card X := by
    linarith only [cardU A B,squareBadSmall cp low da db dab,squareBadSmall cr low dc de dce,
      (Nat.cast_pos (α:=ℝ)).mpr hn]
  obtain ⟨S,ne,size,off,sa,sb,sc,se⟩ := avoidSmall (B:=A ∪ B) (p.mul ha) (p.mul hb)
    (r.mul hc) (r.mul he) ab ac' eb ec rel (by exact_mod_cast small)
  obtain ⟨k,t,hk⟩ := squareCover (K:=K) p ha hb sa sb
    (fun x hx => missingBad (fun h => off x hx (mem_union.mpr (.inl h))))
  obtain ⟨l,u,hl⟩ := squareCover (K:=K) r hc he sc se
    (fun x hx => missingBad (fun h => off x hx (mem_union.mpr (.inr h))))
  have eq : l = k := by omega
  subst l
  have pos := card_pos.mpr ne
  exact test ⟨k,mem_Icc.mpr (by omega),_,t,u,hk⟩

end Ten.Three
end

#print axioms Ten.Three.avoidSmall
#print axioms Ten.Three.squareTest
