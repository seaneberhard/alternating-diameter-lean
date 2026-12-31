import Ten.TypicalMoment
import Ten.RetainedCollisions

section
/-!
# Each question in a complete exposure belongs to the path of one starting letter
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
theorem oneArrive : y ∈ arrive F w z l ↔ ∃ x ∈ z, y ∈ arrive F w {x} l := by
  simp [arrive,eq_comm]

theorem oneFootprint :
    y ∈ footprint F w z l i ↔ ∃ x ∈ z, y ∈ footprint F w {x} l i := by
  induction l generalizing z with
  | nil => simp [footprint,blank]
  | cons a l ih =>
    obtain ⟨j,g⟩ := a
    simp only [footprint,bothMasks,mem_union,image_singleton]
    rw [ih]
    by_cases e : i = j
    · subst i
      simp only [atOwn,mem_union,mem_singleton,mem_image]
      constructor
      · rintro ((a | ⟨x,hx,eq⟩) | ⟨v,⟨x,hx,rfl⟩,h⟩)
        · exact ⟨y,a,.inl (.inl rfl)⟩
        · exact ⟨x,hx,.inl (.inr eq.symm)⟩
        exact ⟨x,hx,.inr h⟩
      rintro ⟨x,hx,(e|e)|e⟩
      · exact .inl (.inl (e.symm ▸ hx))
      · exact .inl (.inr ⟨x,hx,e.symm⟩)
      exact .inr ⟨_,⟨x,hx,rfl⟩,e⟩
    simp only [onlyAt,ite_eq_right e,notMem_empty,false_or,mem_image]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,hx,hy⟩
    rintro ⟨x,hx,hy⟩
    exact ⟨_,⟨x,hx,rfl⟩,hy⟩

theorem inLarger {Z : Finset X} (hz : z ⊆ Z) :
    footprint F w z l i ⊆ footprint F w Z l i := by
  intro y h
  obtain ⟨x,hx,hy⟩ := oneFootprint.mp h
  exact oneFootprint.mpr ⟨x,hz hx,hy⟩

end Ten.Inspection
end

/-!
## It suffices to test each ordered pair of starts, allowing repeated indices
-/

open Equiv Finset Ten.Three
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X : Type*} {F : Ω → Bool → Perm X} {m m' : Mask X} {w v : Ω} {i : Bool}
    {z : Finset X} {l u b : Script X} {g h : Perm X} {x y : X}
theorem inPair {z : Finset X} (a : x ∈ z) :
    arrive F w {x} l ⊆ arrive F w z l :=
  image_mono _ (singleton_subset_iff.mpr a)

theorem oneQuestion :
    y ∈ footprint F w z l i ∪ arrive F w z l ↔
      ∃ x ∈ z, y ∈ footprint F w {x} l i ∪ arrive F w {x} l := by
  rw [mem_union,oneFootprint,oneArrive]
  constructor
  · rintro (⟨x,hx,e⟩|⟨x,hx,e⟩)
    · exact ⟨x,hx,mem_union_left _ e⟩
    exact ⟨x,hx,mem_union_right _ e⟩
  rintro ⟨x,hx,e⟩
  exact (mem_union.mp e).elim (fun a => .inl ⟨x,hx,a⟩) (fun a => .inr ⟨x,hx,a⟩)

theorem Spaced.ofPairs (check : ∀ x ∈ z, ∀ y ∈ z, Spaced F h {x,y} l w) :
    Spaced F h z l w := by
  intro u b i g eq
  constructor
  · intro x hx hit
    obtain ⟨a,ha,ax⟩ := oneArrive.mp hx
    obtain ⟨d,hd,dx⟩ := oneFootprint.mp hit
    apply (check a ha d hd u b i g eq).1 x (inPair (mem_insert_self _ _) ax)
    exact inLarger (singleton_subset_iff.mpr (by simp)) dx
  intro f hf x hx y hy
  obtain ⟨a,ha,ax⟩ := oneArrive.mp hx
  obtain ⟨d,hd,dy⟩ := oneQuestion.mp hy
  apply (check a ha d hd u b i g eq).2 f hf x (inPair (mem_insert_self _ _) ax) y
  exact oneQuestion.mpr ⟨d,by simp,dy⟩

end Ten.Inspection
end

/-!
## Applying the pair test after an arbitrary preparatory permutation
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {Ω X I : Type*} [Fintype I] {t k : ℕ} {p : Law I} {c : ℝ} {F : Ω → Bool → Perm X}
    {h : Perm X} {w : Ω} {d : ℕ → Bool} {r : ℕ} {s : Code k}
def fails (F : Ω → Bool → Perm X) (w : Ω) (h : Perm X)
    (d : ℕ → Bool) (r : ℕ) (s : Code k) (z : Finset X) :=
  prob (uniform (Code k)) fun u => ¬Spaced F h z (script h d r s u) w

theorem failsPairs (x : Fin t ↪ X) :
    fails F w h d r s (labels x) ≤
      ∑ j : Fin t × Fin t, fails F w h d r s {x j.1,x j.2} := by
  unfold fails
  apply probBound
  intro u bad
  by_contra! no
  apply bad
  apply Spaced.ofPairs
  intro y hy z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact no (i,j) (mem_univ _)

theorem prepByPairs (x : Fin t ↪ X) (P : I → Perm X)
    (each : ∀ i j, mean p (fun a => fails F w h d r s {P a (x i),P a (x j)}) ≤ c) :
    mean p (fun a => fails F w h d r s (labels (x.trans (P a).toEmbedding))) ≤
      (t:ℝ)^2 * c := by
  refine (meanLe p (fun a => failsPairs (F:=F) (w:=w) (h:=h) (d:=d) (r:=r)
    (s:=s) (x.trans (P a).toEmbedding))).trans ?_
  change mean p (fun a => ∑ j : Fin t × Fin t, fails F w h d r s {P a (x j.1),P a (x j.2)}) ≤ _
  rw [Markers.meanSum p univ (fun (j : Fin t × Fin t) a => fails F w h d r s {P a (x j.1),P a (x j.2)})]
  refine (sum_le_sum fun j _ => each j.1 j.2).trans_eq ?_
  simp [Fintype.card_prod,sq]

end Ten.Inspection
end

#print axioms Ten.Inspection.oneArrive
#print axioms Ten.Inspection.oneFootprint
#print axioms Ten.Inspection.inLarger
#print axioms Ten.Inspection.inPair
#print axioms Ten.Inspection.oneQuestion
#print axioms Ten.Inspection.Spaced.ofPairs
#print axioms Ten.Inspection.failsPairs
#print axioms Ten.Inspection.prepByPairs
end

section
/-!
# Transferring a column through a law on the original group
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X Y I G : Type*} [Fintype I] [Group G] [Fintype G]
    {t k m n : ℕ} {L : Subgroup (Perm (Fin m))} {H : Subgroup (Perm (Fin n))}
    {φ : G →* L} {P : Law G} {e : Fin m ↪ Fin n}
def embedTuple (e : X ↪ Y) (t : ℕ) : (Fin t ↪ X) ↪ (Fin t ↪ Y) where
  toFun x := x.trans e
  inj' := by
    intro x y h
    exact Function.Embedding.ext fun j => e.injective (congrArg (fun z : Fin t ↪ Y => z j) h)

def acted (u : G →* L) (g : G) (x : Fin t ↪ Fin m) :=
  x.trans (u g).val.toEmbedding

theorem opChance (P : Law G) (φ : G →* L) (x y : Fin t ↪ Fin m) :
    (P.map φ).op t y x = prob P (fun g => acted φ g x = y) := by
  rw [Law.op,Law.mapMatrix,Twist.matrix,Matrix.of_apply,prob,mean]
  apply sum_congr rfl
  intro g _
  have e : (∀ i, y i = (φ g).val (x i)) ↔ acted φ g x = y :=
    ⟨fun h => Function.Embedding.ext (fun i => (h i).symm),
     fun h i => (congrArg (fun z : Fin t ↪ Fin m => z i) h).symm⟩
  simp [e,chance]

theorem averageColumn (P : Law G) (φ : G →* L) (x : Fin t ↪ Fin m) (f : (Fin t ↪ Fin m) → ℝ) :
    ∑ y, (P.map φ).op t y x * f y = mean P (fun g => f (acted φ g x)) := by
  simp only [opChance,prob,mean,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp [chance]

end Ten.Inspection
end

/-!
## The restricted retained matrix has its full mass on the invariant set
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {X Y I G : Type*} [Fintype I] [Group G] [Fintype G]
    {t k m n : ℕ} {L : Subgroup (Perm (Fin m))} {H : Subgroup (Perm (Fin n))}
    {φ : G →* L} {P : Law G} {e : Fin m ↪ Fin n}
variable [Nonempty I] {u : I → G} {B : I → (Fin t ↪ Fin n) → (Fin t ↪ Fin n)}
    (keep : I → (Fin t ↪ Fin n) → Prop)

def respects (e : Fin m ↪ Fin n) (φ : G →* L) (u : I → G)
    (B : I → (Fin t ↪ Fin n) → (Fin t ↪ Fin n)) : Prop :=
  ∀ j x, B j (embedTuple e t x) = embedTuple e t (acted φ (u j) x)

omit [Fintype G] in
theorem respects.entry (a : respects e φ u B) (x y : Fin t ↪ Fin m) :
    keptKernel (uniform I) B keep (embedTuple e t y) (embedTuple e t x) =
      keptKernel (uniform I) (fun j => acted φ (u j))
        (fun j z => keep j (embedTuple e t z)) y x := by
  simp only [keptKernel,Matrix.of_apply,a _,Function.Embedding.apply_eq_iff_eq]

theorem respects.sub (a : respects e φ u B) (x y : Fin t ↪ Fin m) :
    keptKernel (uniform I) B keep (embedTuple e t y) (embedTuple e t x) ≤
      ((sample u).map φ).op t y x := by
  rw [a.entry keep,opChance,keptKernel,Matrix.of_apply,prob,prob,mean,mean]
  rw [sampled,←uniformMean]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chanceMono And.right) ((uniform I).nn _)

omit [Fintype G] in
theorem respects.drop (a : respects e φ u B) (x : Fin t ↪ Fin m) :
    1 - ∑ y, keptKernel (uniform I) B keep (embedTuple e t y) (embedTuple e t x) =
      prob (uniform I) (fun j => ¬keep j (embedTuple e t x)) := by
  simp_rw [a.entry keep]
  rw [keptSum,probComplement (uniform I) (fun j => keep j (embedTuple e t x))]
  ring

end Ten.Inspection
end

/-!
## A uniform upper bound on the cost of a signed word for the first trace
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {G I : Type*} [Fintype G] [Group G] [Fintype I] [Nonempty I]
    {D : Law.Gauge G} {R : ℝ} {a b : G} {k : ℕ}

omit [Fintype G] in
theorem choiceCost (pos : 0 ≤ R) (ha : D.dist a ≤ R) (s z : Bool) :
    D.dist (choice a s z) ≤ 2*R := by
  have e : D.dist (choose a z) ≤ 2*R := by
    cases z
    · exact ha.trans (by linarith)
    rw [two_mul]
    exact (D.triangle a a).trans (add_le_add ha ha)
  cases s
  · exact e
  exact (D.rev _).trans_le e

omit [Fintype G] in
theorem runCost (pos : 0 ≤ R) (ha : D.dist a ≤ R) (hb : D.dist b ≤ R)
    (s u : Code k) : D.dist (run a b s u) ≤ 4*k*R := by
  induction k with
  | zero => simp [run,D.unit]
  | succ k ih =>
    rw [run,move]
    refine (D.triangle _ _).trans ((add_le_add (ih _ _)
      ((D.triangle _ _).trans (add_le_add (choiceCost pos ha _ _) (choiceCost pos hb _ _)))).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

theorem insideSample (u : I → G) (a : ∀ i, D.dist (u i) ≤ R) :
    (sample u).inside D R := by
  intro g hg
  by_contra b
  apply hg
  apply sum_eq_zero
  intro i _
  by_cases e : u i = g
  · exact (b (e ▸ a i)).elim
  simp [e]

end Ten.Inspection
end

/-!
## Evaluating the unexpanded word on the invariant set
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t : ℕ} {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : H →* L} {e : Fin m ↪ Fin n}
    {Ω : Type*} {w : Ω} {F : Ω → Bool → Perm (Fin n)} {h : Perm (Fin n)}
    {d : ℕ → Bool} {r : ℕ} {s : Code k} {a b : H} {P : Law H} {δ c : ℝ}
theorem runRespects (res : Restricts φ e) (av : a.val = jump F true h w)
    (bv : b.val = nested F h d w r) (s : Code k) (t : ℕ) :
    respects e φ (run a b s) (sampledPath (t:=t) F h d r s w) := by
  intro u x
  apply Function.Embedding.ext
  intro j
  change travel F w (script h d r s u) (e (x j)) = e ((φ (run a b s u)).val (x j))
  rw [← res,allTravel,←av,←bv]
  exact (congrArg (fun g : Perm (Fin n) => g (e (x j))) (mapRun H.subtype a b s u)).symm

def prep (F : Ω → Bool → Perm (Fin n)) (h : Perm (Fin n)) (d : ℕ → Bool) (r : ℕ)
    (s : Code k) (w : Ω) (e : Fin m ↪ Fin n) (P : Law H) (c : ℝ) :=
  ∀ x y, mean P (fun g => fails F w h d r s {g.val (e x),g.val (e y)}) ≤ c

theorem shiftedLabels (res : Restricts φ e) (x : Fin t ↪ Fin m) (g : H) :
    embedTuple e t (acted φ g x) = (embedTuple e t x).trans g.val.toEmbedding := by
  apply Function.Embedding.ext
  intro j
  exact (res g (x j)).symm

end Ten.Inspection
end

#print axioms Ten.Inspection.opChance
#print axioms Ten.Inspection.averageColumn
#print axioms Ten.Inspection.respects.entry
#print axioms Ten.Inspection.respects.sub
#print axioms Ten.Inspection.respects.drop
#print axioms Ten.Inspection.choiceCost
#print axioms Ten.Inspection.runCost
#print axioms Ten.Inspection.insideSample
#print axioms Ten.Inspection.runRespects
#print axioms Ten.Inspection.shiftedLabels
end

section
/-!
# Pair control is enough for every starting tuple in the invariant set
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t : ℕ} {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : H →* L} {e : Fin m ↪ Fin n}
    {Ω : Type*} {w : Ω} {F : Ω → Bool → Perm (Fin n)} {h : Perm (Fin n)}
    {d : ℕ → Bool} {r : ℕ} {s : Code k} {a b : H} {P : Law H} {δ c : ℝ}
theorem prep.avg (good : prep F h d r s w e P c)
    (res : Restricts φ e) (av : a.val = jump F true h w)
    (bv : b.val = nested F h d w r) (x : Fin t ↪ Fin m) :
    ∑ y, (P.map φ).op t y x *
      (1 - ∑ j, retainedMatrix F h d r s t w (embedTuple e t j) (embedTuple e t y)) ≤
      (t:ℝ)^2*c := by
  have runOK := runRespects res av bv s t
  let G (y : Fin t ↪ Fin m) := 1 -
    ∑ j, retainedMatrix F h d r s t w (embedTuple e t j) (embedTuple e t y)
  have hdrop (y : Fin t ↪ Fin m) : G y = fails F w h d r s (labels (embedTuple e t y)) :=
    runOK.drop (passes F h d r s w) y
  refine (averageColumn P φ x G).trans_le ?_
  have avg := prepByPairs (p:=P) (embedTuple e t x) (fun g : H => g.val)
    (F:=F) (w:=w) (h:=h) (d:=d) (r:=r) (s:=s) (c:=c) (fun i j => by
      apply le_trans _ (good (x i) (x j))
      apply meanLe
      intro g
      apply le_of_eq
      apply congrArg (fails F w h d r s)
      ext v
      simp only [mem_insert,mem_singleton]
      rfl)
  apply le_trans _ avg
  apply meanLe
  intro g
  rw [hdrop,shiftedLabels res]

end Ten.Inspection
end

/-!
## Combining the retained moment and the uniform pair tests into a trace at level t
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t : ℕ} {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : H →* L} {e : Fin m ↪ Fin n}
    {Ω : Type*} {w : Ω} {F : Ω → Bool → Perm (Fin n)} {h : Perm (Fin n)}
    {d : ℕ → Bool} {r : ℕ} {s : Code k} {a b : H} {P : Law H} {δ c : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {R U Z : ℝ}
theorem prep.starts (good : prep F h d r s w e P c)
    (res : Restricts φ e) (av : a.val = jump F true h w) (bv : b.val = nested F h d w r)
    (cap : hs (retainedMatrix F h d r s t w) ≤ 1+δ)
    (fit : (t:ℝ)^2*c ≤ δ) (small : δ ≤ 1/16) (tm : t ≤ m)
    (pos : 0 ≤ R) (ha : (ρ.gauge ξ).dist a ≤ R) (hb : (ρ.gauge ξ).dist b ≤ R)
    (short : P.inside (ρ.gauge ξ) U) :
    Holds φ ρ ξ t (4*((digits m*t:ℕ)*(4*k*R+U))^2) := by
  have runOK := runRespects res av bv s t
  have walk : (sample (run a b s)).inside (ρ.gauge ξ) (4*k*R) :=
    insideSample _ (fun u => runCost pos ha hb s u)
  have up := smoothSub (embedTuple e t) (retainedMatrix F h d r s t w)
    (lawFull (P.map φ) t) (fun _ _ => keptPos _ _ _ _ _)
    (fun x y => runOK.sub (passes F h d r s w) y x) cap
    (fun x => (good.avg res av bv x).trans fit)
  rw [← Law.op_prod,← Law.mapProd] at up
  exact up.holds small tm (Law.inside_prod _ _ _ walk short)

end Ten.Inspection
end

/-!
## Two tests on the same conjugates, at short and long word lengths
-/

open Real Filter Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t : ℕ} {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : H →* L} {e : Fin m ↪ Fin n}
    {Ω : Type*} {w : Ω} {F : Ω → Bool → Perm (Fin n)} {h : Perm (Fin n)}
    {d : ℕ → Bool} {r : ℕ} {s : Code k} {a b : H} {P : Law H} {δ c : ℝ}
structure Local (F : Ω → Bool → Perm (Fin n)) (h : Perm (Fin n)) (d : ℕ → Bool) (r : ℕ)
    (s : Code k) (t D : ℕ) (w : Ω) : Prop where
  cap : hs (retainedMatrix F h d r s t w) ≤ 1+1/16
  free : distinct (jump F true h w) (nested F h d w r) (depth n D)

def expanded (r k : ℕ) := k*(2*2^r)

def twoCosts (n t J T k r D : ℕ) :=
  (excess n t T + 2*lost n t J T k r)/(1/16) +
  (64*risk n J T (expanded r (depth n D)))^(depth n D)

theorem localLoss {p q : Law H} {A J T D : ℕ}
    (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (ne : h ≠ 1) (h2 : Single J (h*h))
    (d : ℕ → Bool) (r : ℕ) (s : Code k)
    (space : 4*(expanded r k)*t ≤ T)
    (room : 4*(expanded r (depth n D))*(depth n D) ≤ T)
    (cap : 2*t*(T+1) ≤ n) (pos : 1 ≤ t) (len : t*digits n ≤ k) :
    prob (pair p q) (fun w => ¬ Local colours h d r s t D w) ≤ twoCosts n t J T k r D := by
  have small := typical a b ht hA ne h2 d r s space cap pos len (by norm_num : (0:ℝ)<1/16)
  have long := girth a b ht hA h h2 ne d r (le_refl _) room
  refine (probUnion _ ?_).trans (add_le_add small long)
  intro w bad
  by_cases k : hs (retainedMatrix colours h d r s t w) ≤ 1+1/16
  · exact .inr (fun e => bad ⟨k,e⟩)
  exact .inl (lt_of_not_ge k)

end Ten.Inspection
end

/-!
## A pair-avoidance estimate now suffices to increase the tuple length
-/

open Real Filter Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

universe u

def allowance (n m k t : ℕ) (R U : ℝ) :=
  480*digits n*R^2 + 4*((digits m*t:ℕ)*(4*k*R+U))^2

theorem Local.law (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {n k t D B : ℕ} {H : Subgroup (Perm (Fin n))}
      {L : Subgroup (Perm (Fin m))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : H →* L) (ρ : Acting H E) (ξ : E) {R U : ℝ}
      {e : Fin m ↪ Fin n} {Ω : Type*} {w : Ω}
      {F : Ω → Bool → Perm (Fin n)} {h : Perm (Fin n)}
      {d : ℕ → Bool} {r : ℕ} {s : Code k} {a b : H} {P : Law H} {c : ℝ},
      Local F h d r s t D w → Restricts φ e → 99*n ≤ 100*m →
      (1000*log m)^2 ≤ t → 1 ≤ t → t ≤ D → 1000*D ≤ m → 2*D^2 ≤ m →
      a.val = jump F true h w → b.val = nested F h d w r →
      0 ≤ R → (ρ.gauge ξ).dist a ≤ R → (ρ.gauge ξ).dist b ≤ R →
      P.inside (ρ.gauge ξ) U → prep F h d r s w e P c → (t:ℝ)^2*c ≤ 1/16 →
      100*B ≤ D →
      ShortWide (ρ.gauge ξ) (2*√(D*allowance n m k t R U)) ∨
        ∃ p : Law H, p.rev = p ∧ Precise (p.map φ) A B ∧
          ρ.rmsSq ξ p ≤ D*allowance n m k t R U*(n:ℝ)^ε := by
  filter_upwards [amplify.{u} A he] with m go
  intro n k t D B H L E _ _ φ ρ ξ R U e Ω w F h d r s a b P c
    ok res many base ht td small few av bv pos ha hb short good fit levels
  have start := good.starts res av bv ok.cap fit le_rfl (by omega) pos ha hb short
  have inj : distinct a b (depth n D) :=
    liftDistinct H.subtype a b (by change distinct a.val b.val _;rw [av,bv];exact ok.free)
  refine go φ ρ ξ res many base ht td small few (start.increase ?_) inj ha hb ?_ levels
  · apply le_trans _ (le_mul_of_one_le_left (by unfold allowance;positivity) (Nat.one_le_cast.mpr ht))
    exact le_add_of_nonneg_left (by positivity)
  exact le_add_of_nonneg_right (by positivity)

end Ten.Inspection
end

#print axioms Ten.Inspection.prep.avg
#print axioms Ten.Inspection.prep.starts
#print axioms Ten.Inspection.localLoss
#print axioms Ten.Inspection.Local.law
end

section
/-!
# Redrawing one coordinate that has not been used so far
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {I X Y G : Type*} {N k : ℕ}
def exchange [DecidableEq I] (j : I) (X : Type*) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun p := (Function.update p.1 j p.2,p.1 j)
  invFun p := (Function.update p.1 j p.2,p.1 j)
  left_inv := by rintro ⟨f,x⟩; simp
  right_inv := by rintro ⟨f,x⟩; simp

theorem refresh [DecidableEq I] [Fintype I] [Fintype X] [Nonempty X] (j : I)
    (f : (I → X) → X → ℝ)
    (past : ∀ v u, f (Function.update v j u) = f v) :
    U (fun v => U (f v)) = U (fun v => f v (v j)) := by
  let a (p : (I → X) × X) := f p.1 p.2
  let b (p : (I → X) × X) := f p.1 (p.1 j)
  have r := U_equiv (exchange j X) a b (by
    intro p
    change f p.1 p.2 = f (Function.update p.1 j p.2) (Function.update p.1 j p.2 j)
    rw [past,Function.update_self])
  rw [U_prod a,U_prod b] at r
  simp only [a,b,U_const] at r
  exact r

theorem sampleAverage [Fintype I] [Nonempty I] [Fintype X] (u : I → X) (f : X → ℝ) :
    mean (sample u) f = U (fun i => f (u i)) := sampled u f

end Ten.Inspection
end

/-!
## The product of all complete groups preceding a specified group
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {I X Y G : Type*} {N k : ℕ}
variable [Group G]

abbrev Book (N k : ℕ) := Fin N → Code k

def before (a b : G) (s : Code k) (v : Book N k) : ℕ → G
  | 0 => 1
  | n+1 => if h : n < N then run a b s (v ⟨n,h⟩) * before a b s v n else before a b s v n

theorem beforeSame (a b : G) (s : Code k) (v : Book N k) (j : Fin N) (u : Code k)
    {n : ℕ} (le : n ≤ j.val) :
    before a b s (Function.update v j u) n = before a b s v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < N := by omega
    have ne : (⟨n,hn⟩ : Fin N) ≠ j := by intro e; have := congrArg Fin.val e; simp at this; omega
    rw [before,before,dite_eq_left hn,dite_eq_left hn,Function.update_of_ne ne,ih (by omega)]

theorem beforeCost {D : Law.Gauge G} {R : ℝ} {a b : G}
    (pos : 0 ≤ R) (ha : D.dist a ≤ R) (hb : D.dist b ≤ R)
    (s : Code k) (v : Book N k) (n : ℕ) :
    D.dist (before a b s v n) ≤ n*(4*k*R) := by
  induction n with
  | zero => simp [before,D.unit]
  | succ n ih =>
    rw [before,Nat.cast_succ,add_mul,one_mul,add_comm]
    split
    · exact (D.triangle _ _).trans (add_le_add (runCost pos ha hb _ _) ih)
    exact ih.trans (le_add_of_nonneg_left (by positivity))

end Ten.Inspection
end

/-!
## A uniformly chosen point between consecutive groups
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {I X Y G : Type*} {N k : ℕ}
variable [Group G] [Fintype G] [NeZero N]
def stopped (N : ℕ) [NeZero N] (a b : G) (s : Code k) : Law G :=
  sample fun p : Fin N × Book N k => before a b s p.2 p.1.val

theorem stoppedCost {D : Law.Gauge G} {R : ℝ} {a b : G}
    (pos : 0 ≤ R) (ha : D.dist a ≤ R) (hb : D.dist b ≤ R) (s : Code k) :
    (stopped N a b s).inside D (N*(4*k*R)) := by
  apply insideSample
  intro p
  exact (beforeCost pos ha hb s p.2 p.1.val).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.1.isLt.le) (by positivity))

theorem groupMean (a b : G) (s : Code k) (f : G → Code k → ℝ) :
    mean (stopped N a b s) (fun g => U (f g)) =
      U (fun v : Book N k => U fun j : Fin N => f (before a b s v j.val) (v j)) := by
  rw [stopped,sampleAverage,U_prod]
  have e (j : Fin N) : (U fun v : Book N k => U (f (before a b s v j.val))) =
      U (fun v => f (before a b s v j.val) (v j)) :=
    refresh (X:=Code k) j (fun v => f (before a b s v j.val))
      (fun v u => congrArg f (beforeSame a b s v j u le_rfl))
  exact (congrArg U (funext e)).trans
    (U_comm (fun j : Fin N => fun v => f (before a b s v j.val) (v j)))

end Ten.Inspection
end

/-!
## A small fraction of bad groups suffices, with an explicit allowance for the exceptional event
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {I X Y G : Type*} {N k : ℕ}
variable [Group G] [Fintype G] [NeZero N]
def badTimes (a b : G) (s : Code k) (bad : G → Code k → Prop) (v : Book N k) :=
  univ.filter fun j : Fin N => bad (before a b s v j.val) (v j)

theorem fractionBound [Fintype I] [Nonempty I] (B : ℕ) (f : I → Prop) :
    U (fun i => chance (f i)) ≤ (B:ℝ)/Fintype.card I + chance (B < (univ.filter f).card) := by
  by_cases le : B < (univ.filter f).card
  · rw [chance,ite_eq_left le]
    refine (U_le (a:=1) ?_).trans (le_add_of_nonneg_left (by positivity))
    intro i
    unfold chance
    split <;> norm_num
  rw [chance,ite_eq_right le,add_zero]
  simp only [U,chance,sum_boole]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt le)) (Nat.cast_nonneg _)

theorem groupTail (a b : G) (s : Code k) (bad : G → Code k → Prop) (B : ℕ) :
    mean (stopped N a b s) (fun g => prob (uniform (Code k)) (bad g)) ≤
      (B:ℝ)/N + prob (uniform (Book N k)) (fun v => B < (badTimes a b s bad v).card) := by
  have h {X : Type} [Fintype X] [Nonempty X] (P : X → Prop) :
      prob (uniform X) P = U (fun x => chance (P x)) := uniformMean _
  simp only [h]
  rw [groupMean a b s (fun g u => chance (bad g u))]
  refine (U_mono (fun v : Book N k =>
    fractionBound B (fun j : Fin N => bad (before a b s v j.val) (v j)))).trans_eq ?_
  rw [U_add,U_const,Fintype.card_fin]
  rfl

end Ten.Inspection
end

#print axioms Ten.Inspection.refresh
#print axioms Ten.Inspection.sampleAverage
#print axioms Ten.Inspection.beforeSame
#print axioms Ten.Inspection.beforeCost
#print axioms Ten.Inspection.stoppedCost
#print axioms Ten.Inspection.groupMean
#print axioms Ten.Inspection.fractionBound
#print axioms Ten.Inspection.groupTail
end

section
/-!
# A preliminary law from a bound on the number of failed groups on each pair
-/

open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

variable {n m k t : ℕ} {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : H →* L} {e : Fin m ↪ Fin n}
    {Ω : Type*} {w : Ω} {F : Ω → Bool → Perm (Fin n)} {h : Perm (Fin n)}
    {d : ℕ → Bool} {r : ℕ} {s : Code k} {a b : H} {P : Law H} {δ c : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {R U Z : ℝ}
variable {N B : ℕ} [NeZero N]
def twoFailures (F : Ω → Bool → Perm (Fin n)) (w : Ω) (h : Perm (Fin n))
    (d : ℕ → Bool) (r : ℕ) (s : Code k) (x y : Fin n) (g : H) (u : Code k) :=
  ¬Spaced F h {g.val x,g.val y} (script h d r s u) w

def FewGroups (N B : ℕ) (F : Ω → Bool → Perm (Fin n)) (w : Ω) (h : Perm (Fin n))
    (d : ℕ → Bool) (r : ℕ) (s : Code k) (e : Fin m ↪ Fin n) (a b : H) (c : ℝ) :=
  ∀ x y, prob (uniform (Book N k)) (fun v =>
    B < (badTimes a b s (twoFailures F w h d r s (e x) (e y)) v).card) ≤ c

theorem FewGroups.prepare (fg : FewGroups N B F w h d r s e a b c) :
    prep F h d r s w e (stopped N a b s) ((B:ℝ)/N+c) := by
  intro x y
  exact (groupTail a b s (twoFailures F w h d r s (e x) (e y)) B).trans
    (add_le_add le_rfl (fg x y))

end Ten.Inspection
end

/-!
## A law at the new height using a single long trajectory to handle all starting pairs
-/

open Real Filter Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Inspection

universe u

theorem Local.byWindows (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {n k t D B : ℕ} {H : Subgroup (Perm (Fin n))}
      {L : Subgroup (Perm (Fin m))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : H →* L) (ρ : Acting H E) (ξ : E) {R : ℝ} {N W : ℕ} [NeZero N]
      {e : Fin m ↪ Fin n} {Ω : Type*} {w : Ω}
      {F : Ω → Bool → Perm (Fin n)} {h : Perm (Fin n)}
      {d : ℕ → Bool} {r : ℕ} {s : Code k} {a b : H} {c : ℝ},
      Local F h d r s t D w → Restricts φ e → 99*n ≤ 100*m →
      (1000*log m)^2 ≤ t → 1 ≤ t → t ≤ D → 1000*D ≤ m → 2*D^2 ≤ m →
      a.val = jump F true h w → b.val = nested F h d w r →
      0 ≤ R → (ρ.gauge ξ).dist a ≤ R → (ρ.gauge ξ).dist b ≤ R →
      FewGroups N W F w h d r s e a b c → (t:ℝ)^2*((W:ℝ)/N+c) ≤ 1/16 →
      100*B ≤ D →
      ShortWide (ρ.gauge ξ) (2*√(D*allowance n m k t R (N*(4*k*R)))) ∨
        ∃ p : Law H, p.rev = p ∧ Precise (p.map φ) A B ∧
          ρ.rmsSq ξ p ≤ D*allowance n m k t R (N*(4*k*R))*(n:ℝ)^ε := by
  filter_upwards [Local.law.{u} A he] with m go
  intro n k t D B H L E _ _ φ ρ ξ R N W _ e Ω w F h d r s a b c
    ok res many base ht td small few av bv pos ha hb good fit levels
  exact go φ ρ ξ ok res many base ht td small few av bv pos ha hb
    (stoppedCost pos ha hb s) good.prepare fit levels

end Ten.Inspection
end

#print axioms Ten.Inspection.FewGroups.prepare
#print axioms Ten.Inspection.Local.byWindows
end
