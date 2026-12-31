import Ten.LineProbability

/-!
# Choosing the random end of a line

If both factors are active, the last one can be exposed last.
If only the fixed middle group contributes, use the coordinates of
the distinguished group. The middle group is then the random one.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G : Type*} [Group G] {P Q R J : Subgroup G} {D : G → Prop}
    {a b c : G}

theorem Active.relabel (h : Active D P Q R) (d : StableD D) (g : G) :
    Active D (colour P g) (colour Q g) (colour R g) := by
  obtain ⟨T,size,sub,apart,b,hb,c,hc,dc,cm⟩ := h
  let f := MulAut.conj g
  refine ⟨T.image f,?_,?_,?_,f b,⟨b,hb,rfl⟩,f c,⟨c,hc,rfl⟩,d _ _ dc,?_⟩
  · rwa [card_image_of_injective _ f.injective]
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨_,sub x hx,rfl⟩
  · intro u hu v hv e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    rw [← map_inv,← map_mul]
    exact d _ _ (apart _ hx _ hy (fun t => e (congrArg f t)))
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [← map_mul]
    exact (cm x hx).map f.toMonoidHom

theorem Active.recenter (h : Active D (colour J a) (colour J a) (colour J b))
    (d : StableD D) :
    Active D J J (colour J (a⁻¹*b)) := by
  have t := h.relabel d a⁻¹
  rwa [undoColour,composeColour] at t

theorem noLine (both : ¬ Active D P Q R) (single : ¬ Active D P P Q) :
    LongFree D P Q R := by
  intro T many sub sep b hb c hc db dc cm
  rcases dc with rfl|dc
  · rcases db with rfl|db
    · exact ⟨rfl,rfl⟩
    exact (single ⟨T,many,sub,sep,1,P.one_mem,b,hb,db,
      by simpa only [mul_one,one_mul] using cm⟩).elim
  exact (both ⟨T,many,sub,sep,b,hb,c,hc,dc,cm⟩).elim

theorem reverseLine (p : Ab2 P) (q : Ab2 Q) (h : LongFree D R Q P) :
    LongFree D R P Q := by
  intro T many sub sep b hb c hc db dc cm
  have rev (x : G) (hx : x ∈ T) : Commute x (c*b) := by
    have m := (cm x hx).inv_right
    rwa [mul_inv_rev,p.inv hb,q.inv hc] at m
  exact (h T many sub sep c hc b hb dc db rev).symm

theorem clearFrame (j : Ab2 J) (d : StableD D) (a q b : G)
    (sq : SquareFree D (colour J a) (colour J b))
    (l : ¬ Active D (colour J a) (colour J q) (colour J b))
    (r : ¬ Active D (colour J b) (colour J q) (colour J a))
    (u : ¬ Active D J J (colour J (a⁻¹*q)))
    (v : ¬ Active D J J (colour J (b⁻¹*q))) :
    Clear D (colour J a) (colour J q) (colour J b) :=
  ⟨sq,noLine l (fun t => u (t.recenter d)),
    reverseLine (j.turn _) (j.turn _) (noLine r fun t => v (t.recenter d))⟩

end Ten.Three
end

/-!
## Bounds for the two independent outside masks

Each bad configuration can be estimated by conditioning on one of
the masks. Adding the five estimates is enough for the application.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {I J : Type*} [Fintype I] [Fintype J]

theorem conditionFirst (p : Law I) (q : Law J) {A : I × J → Prop} {c : ℝ}
    (h : ∀ i, prob q (fun j => A (i,j)) ≤ c) : prob (pair p q) A ≤ c := by
  unfold prob
  rw [meanPair]
  exact meanUpper p h

theorem conditionLast (p : Law I) (q : Law J) {A : I × J → Prop} {c : ℝ}
    (h : ∀ j, prob p (fun i => A (i,j)) ≤ c) : prob (pair p q) A ≤ c := by
  unfold prob
  rw [meanPair,meanSwap p q (fun i j => chance (A (i,j)))]
  exact meanUpper q h

theorem fiveEvents (p : Law I) {A B C D E F : I → Prop} {s t : ℝ}
    (no : ∀ i, ¬B i → ¬C i → ¬D i → ¬E i → ¬F i → A i)
    (hb : prob p B ≤ s) (hc : prob p C ≤ t) (hd : prob p D ≤ t)
    (he : prob p E ≤ t) (hf : prob p F ≤ t) :
    1-(s+4*t) ≤ prob p A := by
  have w (i : I) (h : ¬ A i) : B i ∨ C i ∨ D i ∨ E i ∨ F i := by
    by_contra! e
    exact h (no i e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)
  have f := probUnion p (A:=fun i => ¬A i) (B:=B)
    (C:=fun i => C i ∨ D i ∨ E i ∨ F i) w
  have g := probUnion p (A:=fun i => C i ∨ D i ∨ E i ∨ F i) (B:=C)
    (C:=fun i => D i ∨ E i ∨ F i) (fun _ t => t)
  have k := probUnion p (A:=fun i => D i ∨ E i ∨ F i) (B:=D)
    (C:=fun i => E i ∨ F i) (fun _ t => t)
  have l := probUnion p (A:=fun i => E i ∨ F i) (B:=E) (C:=F) (fun _ t => t)
  rw [probComplement]
  linarith only [f,g,k,l,hb,hc,hd,he,hf]

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {P : Subgroup G} {D : G → Prop} {p : Law I} {q : Law J}
    {u : I → G} {v : J → G} {C : ℝ}

def bothCosts (C n : ℝ) := 8*(C*n^(-0.028:ℝ))+4*(longCost C*n^(-4:ℝ))

attribute [local irreducible] SameSquares Active

theorem testProbability (hu : Spread p u X C) (hv : Spread q v X C)
    (c : 0 ≤ C) (hn : 1 ≤ (Fintype.card X:ℝ)) (low : Low D X)
    (d : StableD D) (a : Ab2 P) (cut : Cut P X (orbitLimit X)) (b : G) :
    1-bothCosts C (Fintype.card X) ≤ prob (pair p q) (fun z =>
      Clear D (colour P (u z.1)) (colour P b) (colour P (v z.2))) := by
  unfold bothCosts
  refine fiveEvents (pair p q)
    (B:=fun z => SameSquares (colour P (u z.1)) (colour P (v z.2)) X (orbitLimit X))
    (C:=fun z => Active D (colour P (u z.1)) (colour P b) (colour P (v z.2)))
    (D:=fun z => Active D (colour P (v z.2)) (colour P b) (colour P (u z.1)))
    (E:=fun z => Active D P P (colour P ((u z.1)⁻¹*b)))
    (F:=fun z => Active D P P (colour P ((v z.2)⁻¹*b)))
    (s:=8*(C*(Fintype.card X:ℝ)^(-0.028:ℝ)))
    (t:=longCost C*(Fintype.card X:ℝ)^(-4:ℝ)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ sq r s t w
    have pos : 0 < Fintype.card X := Nat.cast_pos.mp (zero_lt_one.trans_le hn)
    exact clearFrame a d (u i) b (v j)
      (squareTest pos (a.turn (u i)) (a.turn (v j)) (cut.turn (u i)) (cut.turn (v j)) low sq) r s t w
  · apply conditionFirst
    intro i
    have use := hv.squares c hn (a.turn (u i)) a
    exact use
  · apply conditionFirst
    intro i
    have use := hv.lines c hn low (a.turn (u i)) a (cut.turn b) cut
    exact use
  · apply conditionLast
    intro j
    have use := hu.lines c hn low (a.turn (v j)) a (cut.turn b) cut
    exact use
  · apply conditionLast
    intro _
    have use := (hu.back.right b).lines c hn low a a cut cut
    exact use
  · apply conditionFirst
    intro _
    have use := (hv.back.right b).lines c hn low a a cut cut
    exact use

theorem clearOfSpread {σ : Law G} (mix : Spread σ id X C) (c : 0 ≤ C)
    (hn : 1 ≤ (Fintype.card X:ℝ)) (low : Low D X)
    (d : StableD D) (a : Ab2 P) (cut : Cut P X (orbitLimit X))
    (price : bothCosts C (Fintype.card X) ≤ 0.0001) : ClearChance σ D P := by
  intro l b x r
  refine le_trans (by linarith only [price] : (0.9999:ℝ) ≤ 1-bothCosts C (Fintype.card X)) ?_
  have h := testProbability (mix.back.right l) (mix.shift x r) c hn low d a cut b
  unfold prob at h
  rw [meanPair] at h
  exact h

end Ten.Three
end

#print axioms Ten.Three.Active.relabel
#print axioms Ten.Three.clearFrame
#print axioms Ten.Three.fiveEvents
#print axioms Ten.Three.testProbability
#print axioms Ten.Three.clearOfSpread
