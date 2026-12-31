import Formation.Step09

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/PromoRecovery.lean -/
/-! Recovering the auxiliary draw, paper.tex 1312–1316, 1950–1954 and 3076.
The two narrow lists use ranks in a selected set of fixed size. Ranks stand
for shifted-back letters, which are again uniform on this set. The wide
tests must be recovered before the ranks can be interpreted. -/

namespace Six.PromoRecovery
open PromoDecoder PromoFibre

variable {α β θ X ι : Type*} {t m w : ℕ}

/-- Shift, word, and input list of a test. -/
abbrev Test (X β θ : Type*) (m : ℕ) := θ × Equiv.Perm β × (Fin m → X)
abbrev Data (α β θ : Type*) (m : ℕ) := Test (Letter α β) β θ m

/-- A recorded word acts on a masked output by undoing the mask, shifting,
and applying the original test word. -/
def outputMap (M σ g : Equiv.Perm β) : Equiv.Perm β := M.symm.trans (σ.trans g)

theorem outputMap_apply (M σ g : Equiv.Perm β) (y : β) :
    outputMap M σ g (M y) = g (σ y) := by simp [outputMap]

theorem outputMap_injective (M σ : Equiv.Perm β) :
    Function.Injective (outputMap M σ) := by
  intro g g' he
  ext y
  simpa only [outputMap_apply, Equiv.apply_symm_apply] using
    congrArg (fun q : Equiv.Perm β => q (M (σ.symm y))) he

def encodeTest (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : Equiv.Perm β)
    (f : X ↪ α) (z : Test X β θ m) : Data α β θ m :=
  (z.1, outputMap M (σ z.1) z.2.1, record f (M ∘ e) ∘ z.2.2)

theorem encodeTest_injective (e : α ↪ β) (σ : θ → Equiv.Perm β)
    (M : Equiv.Perm β) (f : X ↪ α) :
    Function.Injective (encodeTest (m := m) e σ M f) := by
  rintro ⟨s,g,x⟩ ⟨s',g',x'⟩ he
  simp only [encodeTest, Prod.mk.injEq] at he
  obtain ⟨hs,hq,hx⟩ := he
  subst s'
  have hg := outputMap_injective M (σ s) hq
  have hl : x = x' := by
    funext i
    exact f.injective (congrArg Prod.fst (congrFun hx i))
  rw [hg, hl]

/-- One test word suffices for all concatenated pairs, even from other tests. -/
theorem shared_word (e : α ↪ β) (σ : Equiv.Perm β) (τ : Equiv.Perm α)
    (hs : ∀ x, σ (e x) = e (τ x)) (M g : Equiv.Perm β) (f : X ↪ α)
    (x : X) :
    g (e (τ (record f (M ∘ e) x).1)) = outputMap M σ g (record f (M ∘ e) x).2 := by
  change g (e (τ (f x))) = outputMap M σ g (M (e (f x)))
  rw [outputMap_apply, hs]

abbrev Wide (α β θ : Type*) (t w : ℕ) := Fin t → Test α β θ w
abbrev Draw (α β θ X : Type*) (t w m : ℕ) :=
  Wide α β θ t w × Test X β θ m × Test X β θ m
abbrev Recorded (α β θ : Type*) (t w m : ℕ) :=
  (Fin t → Data α β θ w) × Data α β θ m × Data α β θ m

def encode (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : Equiv.Perm β)
    (select : Wide α β θ t w → (X ↪ α)) (z : Draw α β θ X t w m) :
    Recorded α β θ t w m :=
  (fun i => encodeTest e σ M (Function.Embedding.refl α) (z.1 i),
   encodeTest e σ M (select z.1) z.2.1,
   encodeTest e σ M (select z.1) z.2.2)

/-- Different wide outcomes can give different selected sets. Equality of
the wide data fixes that set before the narrow data are compared. -/
theorem encode_injective (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : Equiv.Perm β)
    (select : Wide α β θ t w → (X ↪ α)) :
    Function.Injective (encode (m := m) e σ M select) := by
  rintro ⟨v,x,y⟩ ⟨v',x',y'⟩ he
  simp only [encode, Prod.mk.injEq] at he
  have hv : v = v' := funext fun i =>
    encodeTest_injective e σ M (Function.Embedding.refl α) (congrFun he.1 i)
  subst v'
  exact Prod.ext rfl (Prod.ext (encodeTest_injective e σ M (select v) he.2.1)
    (encodeTest_injective e σ M (select v) he.2.2))

/-- The independence requirement of the reciprocal calculation is fulfilled
for each retained auxiliary set. -/
theorem recovers (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : ι → Equiv.Perm β)
    (select : Wide α β θ t w → (X ↪ α)) (W : Finset ι) (G : Finset (Draw α β θ X t w m)) :
    Recovers W G (fun z => encode e σ (M z.1) select z.2) :=
  fun i _ => (encode_injective e σ (M i) select).injOn

end Six.PromoRecovery
end

section
/- Six/PromoSplit.lean -/
/-! Recovering a record from the header, the concatenated initial pairs
and the two narrow continuations, paper.tex 1312–1316 and 1950–1958. -/

namespace Six.PromoSplit
open PromoDecoder PromoRecovery

variable {h k m s t w : ℕ} {α β θ X : Type*}

abbrev Header (β θ : Type*) (t : ℕ) :=
  (Fin t → θ × Equiv.Perm β) × (θ × Equiv.Perm β) × (θ × Equiv.Perm β)

def header (z : Recorded α β θ t w m) : Header β θ t :=
  (fun i => ((z.1 i).1, (z.1 i).2.1), (z.2.1.1, z.2.1.2.1), (z.2.2.1, z.2.2.2.1))

abbrev Index (t w h : ℕ) := (Fin t × Fin w) ⊕ (Fin h ⊕ Fin h)

noncomputable def layout (t w h : ℕ) : Fin (2*h + t*w) ≃ Index t w h :=
  Fintype.equivOfCardEq (by simp [Index]; omega)

def heads (len : h+k=m) (z : Recorded α β θ t w m) : Index t w h → Letter α β
  | .inl (i,j) => (z.1 i).2.2 j
  | .inr (.inl j) => z.2.1.2.2 ⟨j.val, by omega⟩
  | .inr (.inr j) => z.2.2.2.2 ⟨j.val, by omega⟩

def both (z : Recorded α β θ t w m) (i : Fin m) : Round α β :=
  (z.2.1.2.2 i, z.2.2.2.2 i)

def splitAt (len : h+k=m) (π : Fin s ≃ Index t w h) (z : Recorded α β θ t w m) :
    (Fin s → Letter α β) × (Fin k → Round α β) :=
  (heads len z ∘ π, segment h k len (both z))

theorem split_injective (len : h+k=m) (π : Fin s ≃ Index t w h)
    {z z' : Recorded α β θ t w m} (hh : header z = header z')
    (he : splitAt len π z = splitAt len π z') : z = z' := by
  have hi (i : Index t w h) : heads len z i = heads len z' i := by
    obtain ⟨j, rfl⟩ := π.surjective i
    exact congrFun (congrArg Prod.fst he) j
  have hn (i : Fin m) : both z i = both z' i := by
    by_cases hl : i.val < h
    · exact Prod.ext (hi (.inr (.inl ⟨i.val,hl⟩))) (hi (.inr (.inr ⟨i.val,hl⟩)))
    · let j : Fin k := ⟨i.val-h, by omega⟩
      have hj : (⟨h+j.val, by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_of_le (not_lt.mp hl))
      have htail := congrFun (congrArg Prod.snd he) j
      dsimp only [splitAt, PromoDecoder.segment] at htail
      rwa [hj] at htail
  simp only [header, Prod.mk.injEq] at hh
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
  · have hwi := congrFun hh.1 i
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj hwi
    exact Prod.ext he₁
      (Prod.ext he₂ (funext fun j => hi (.inl (i,j))))
  · exact Prod.ext hh.2.1.1 (Prod.ext hh.2.1.2 (funext fun i => congrArg Prod.fst (hn i)))
  · exact Prod.ext hh.2.2.1 (Prod.ext hh.2.2.2 (funext fun i => congrArg Prod.snd (hn i)))

/-- All entries of an encoded record obey the same mask relation. -/
theorem common_mask (len : h+k=m) (e : α ↪ β) (σ : θ → Equiv.Perm β)
    (M : Equiv.Perm β) (select : Wide α β θ t w → (X ↪ α))
    (z : Draw α β θ X t w m) (j : Index t w h) :
    let y := heads len (encode e σ M select z) j
    y.2 = M (e y.1) := by
  rcases j with ⟨i,l⟩ | (l | l) <;> rfl

/-- The first narrow test decodes the concatenation, independent of which
slots were supplied by which of the two narrow or t wide tests. -/
theorem shared_header (len : h+k=m) (π : Fin s ≃ Index t w h)
    (e : α ↪ β) (σ : θ → Equiv.Perm β) (τ : θ → Equiv.Perm α)
    (hs : ∀ j x, σ j (e x) = e (τ j x)) (M : Equiv.Perm β)
    (select : Wide α β θ t w → (X ↪ α)) (z : Draw α β θ X t w m) (i : Fin s) :
    let r := encode e σ M select z
    let v := header r
    let a := (splitAt len π r).1 i
    z.2.1.2.1 (e (τ v.2.1.1 a.1)) = v.2.1.2 a.2 := by
  intro r v a
  have hm : a.2 = M (e a.1) := common_mask len e σ M select z (π i)
  change z.2.1.2.1 (e (τ z.2.1.1 a.1)) = outputMap M (σ z.2.1.1) z.2.1.2.1 a.2
  rw [hm, outputMap_apply, hs]

open PromoTraining PromoCross PromoDiagonal

/-- The decoder-start state is obtained directly from the concatenation. -/
def start (π : Fin s ≃ Index t w h) (pad : Fin m → Round α β)
    (x : Fin s → Letter α β) : History m α β :=
  (h, fun i => if e : i.val < h then
    (x (π.symm (.inr (.inl ⟨i.val,e⟩))), x (π.symm (.inr (.inr ⟨i.val,e⟩)))) else pad i)

theorem start_split (len : h+k=m) (π : Fin s ≃ Index t w h) (pad : Fin m → Round α β)
    (r : Recorded α β θ t w m) :
    view pad h (both r) = start π pad (splitAt len π r).1 := by
  refine Prod.ext rfl ?_
  funext i
  by_cases hi : i.val < h
  · simp [start, splitAt, hi, both, heads]
  · simp [start, hi]

/-- Constants and predictor data fixed throughout a batch. -/
structure Plan (α β θ X : Type*) (s t w h m : ℕ) where
  e : α ↪ β
  B : Finset (Equiv.Perm β)
  N : ℝ
  σ : θ → Equiv.Perm β
  τ : θ → Equiv.Perm α
  restrict : ∀ j x, σ j (e x) = e (τ j x)
  select : Wide α β θ t w → (X ↪ α)
  π : Fin s ≃ Index t w h
  pad : Fin m → Round α β
  wide : Header β θ t → (Fin s → Letter α β) → Letter α β → Fin t → ℝ

namespace Plan
variable (P : Plan α β θ X s t w h m)

def decoder (r : Header β θ t) (x : Fin s → Letter α β) : Decoder α β m t :=
  ⟨P.e, P.B, P.N, P.τ r.2.1.1, P.τ r.2.2.1, r.2.1.2, r.2.2.2, P.wide r x,
    P.pad, start P.π P.pad x⟩

def code (M : Equiv.Perm β) (z : Draw α β θ X t w m) : Recorded α β θ t w m :=
  encode P.e P.σ M P.select z

variable [Fintype X] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

/-- A retained training draw meets the two narrow-loss tests, the
normaliser test and the wide-loss test. -/
def Good (len : h+k=m) (a : ℕ) (F b v K J : ℝ)
    (M : Equiv.Perm β) (z : Draw α β θ X t w m) : Prop :=
  let r := P.code M z
  let D := P.decoder (header r) (splitAt len P.π r).1
  let x : TwoLists m X := (z.2.1.2.2, z.2.2.2.2)
  z.2.1.2.1 ∈ P.B ∧ z.2.2.2.1 ∈ P.B ∧
  x ∉ failed (rounds h m) (trainingLoss (D.σ₁ ∘ P.select z.1) P.e P.B z.2.1.2.1 P.N) K ∧
  x.swap ∉ failed (rounds h m) (trainingLoss (D.σ₂ ∘ P.select z.1) P.e P.B z.2.2.2.1 P.N) K ∧
  D.passes h k a F b v J (both r)

theorem retained {len : h+k=m} {a : ℕ} {F b v K J : ℝ}
    {M : Equiv.Perm β} {z : Draw α β θ X t w m}
    (hz : P.Good len a F b v K J M z) :
    let r := P.code M z
    let y := splitAt len P.π r
    (P.decoder (header r) y.1).retained X len a F b v K J y.2 := by
  intro r y
  obtain ⟨hg,hg',hl,hl',hp⟩ := hz
  refine ⟨P.select z.1, M ∘ P.e, z.2.1.2.1, z.2.2.2.1, (z.2.1.2.2, z.2.2.2.2),
    hg, hg', ?_, ?_, hl, hl', hp, start_split len P.π P.pad r, rfl⟩
  · intro x
    change outputMap M (P.σ z.2.1.1) z.2.1.2.1 (M (P.e x)) =
      z.2.1.2.1 (P.e (P.τ z.2.1.1 x))
    rw [outputMap_apply, P.restrict]
  · intro x
    change outputMap M (P.σ z.2.2.1) z.2.2.2.1 (M (P.e x)) =
      z.2.2.2.1 (P.e (P.τ z.2.2.1 x))
    rw [outputMap_apply, P.restrict]

end Plan
end Six.PromoSplit
end

section
/- Six/PromoKernel.lean -/
/-! The wide predictor and mask-independent retention, paper.tex 3019,
3044–3056 and 3076. A plan may use any selection rule depending on the
wide data. All tests here use the same smoothed insertion predictor. -/

noncomputable section

namespace Six.PromoKernel
open Finset PromoDecoder PromoRecovery PromoSplit PromoTraining PromoMask PromoRecords PromoWide

variable {α β θ X : Type*} {s t w h k m : ℕ}
variable [DecidableEq α] [Fintype α] [DecidableEq β]
variable (P : Plan α β θ X s t w h m)

def wideState (π : Fin s ≃ Index t w h) (x : Fin s → Letter α β) (i : Fin t) :
    History w α β :=
  (w, fun j => let y := x (π.symm (.inl (i,j))); (y,y))

def score (c : Header β θ t) (x : Fin s → Letter α β) (y : Letter α β) (i : Fin t) : ℝ :=
  query P.e P.B P.N Prod.fst (P.τ (c.1 i).1) (c.1 i).2 (wideState P.π x i) y

def actual : Plan α β θ X s t w h m := {P with wide := score P}

theorem score_pos [Nonempty α] (hN : 1 < P.N)
    (c : Header β θ t) (x : Fin s → Letter α β) (y : Letter α β) (i : Fin t) :
    0 < (actual P).wide c x y i := query_pos P.e P.B hN _ _ _ _ _

omit [DecidableEq α] [Fintype α] [DecidableEq β] in
theorem wideState_mask (len : h+k=m) (M : Equiv.Perm β) (z : Draw α β θ X t w m)
    (i : Fin t) :
    wideState P.π (splitAt len P.π (P.code M z)).1 i =
      history M (wideState P.π (splitAt len P.π (P.code (Equiv.refl β) z)).1 i) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [wideState, splitAt, Function.comp_apply, Equiv.apply_symm_apply]
  rfl

def decode (len : h+k=m) (M : Equiv.Perm β) (z : Draw α β θ X t w m) : Decoder α β m t :=
  (actual P).decoder (header (P.code M z)) (splitAt len P.π (P.code M z)).1

theorem score_mask (len : h+k=m) (M : Equiv.Perm β) (z : Draw α β θ X t w m) :
    (decode P len M z).p = (mask M (decode P len (Equiv.refl β) z)).p := by
  funext x i
  obtain ⟨a, rfl⟩ := (letter M (α := α)).surjective x
  rw [wide_mask]
  change query P.e P.B P.N Prod.fst (P.τ (z.1 i).1)
    ((outputMap (Equiv.refl β) (P.σ (z.1 i).1) (z.1 i).2.1) ∘ M.symm)
    (wideState P.π (splitAt len P.π (P.code M z)).1 i) (letter M a) = _
  rw [wideState_mask, query_mask M _ _ _ Prod.fst (fun _ => rfl)]
  rfl

end Six.PromoKernel
end
end

section
/- Six/PromoCriterion.lean -/
/-! Mask invariance of the actual decoder tests, paper.tex 3076. -/
noncomputable section
namespace Six.PromoCriterion
open Finset PromoDecoder PromoRecovery PromoSplit PromoTraining PromoMask PromoRecords PromoWide PromoKernel
variable {α β θ X : Type*} {s t w h k m : ℕ}
variable [DecidableEq α] [Fintype α] [DecidableEq β]
variable (P : Plan α β θ X s t w h m)
set_option maxHeartbeats 160000

lemma query_pad (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (σ : α → α) (Q : β → β)
    (r pad pad' : Fin m → Round α β) (i : Fin m) :
    query e B N pick σ Q (view pad i.val r) = query e B N pick σ Q (view pad' i.val r) := by
  funext a
  unfold query
  rw [window_view, window_view]

variable [Fintype β]

lemma passes_congr (D E : Decoder α β m t)
    (he : D.e = E.e) (hb : D.B = E.B) (hn : D.N = E.N) (h₁ : D.σ₁ = E.σ₁)
    (h₂ : D.σ₂ = E.σ₂) (hq₁ : D.Q₁ = E.Q₁) (hq₂ : D.Q₂ = E.Q₂) (hp : D.p = E.p)
    (h k a : ℕ) (F b v J : ℝ) (r : Fin m → Round α β) :
    D.passes h k a F b v J r ↔ E.passes h k a F b v J r := by
  have hw (i : Fin m) :
      weight a D.p D.q₁ D.q₂ (view D.pad i.val r) =
      weight a E.p E.q₁ E.q₂ (view E.pad i.val r) := by
    funext x
    unfold weight Decoder.q₁ Decoder.q₂
    rw [hp, he, hb, hn, h₁, h₂, hq₁, hq₂,
      query_pad _ _ _ _ _ _ r D.pad E.pad, query_pad _ _ _ Prod.snd _ _ r D.pad E.pad]
  have heq (i : Fin m) :
      normalizer (weight a D.p D.q₁ D.q₂) (view D.pad i.val r) =
      normalizer (weight a E.p E.q₁ E.q₂) (view E.pad i.val r) :=
    congrArg (fun f : Letter α β → ℝ => ∑ x, f x) (hw i)
  simp only [Decoder.passes, heq]
  simp only [wideLoss, hp]

/-- The two aggregate tests have the same values with every mask. -/
theorem passes_iff (len : h+k=m) (a : ℕ) (F b v J : ℝ)
    (M : Equiv.Perm β) (z : Draw α β θ X t w m) :
    (decode P len M z).passes h k a F b v J (both (P.code M z)) ↔
    (decode P len (Equiv.refl β) z).passes h k a F b v J (both (P.code (Equiv.refl β) z)) := by
  refine (passes_congr (decode P len M z) (mask M (decode P len (Equiv.refl β) z)) rfl rfl rfl rfl rfl rfl rfl (score_mask P len M z)
    h k a F b v J _).trans ?_
  exact passes_mask M (decode P len (Equiv.refl β) z) h k a F b v J (both (P.code (Equiv.refl β) z))

/-- The complete criterion for retaining a draw uses no hidden word.
The explicit subset-averaged wide predictor is included. -/
theorem good_iff [Fintype X] (len : h+k=m) (a : ℕ) (F b v K J : ℝ)
    (M : Equiv.Perm β) (z : Draw α β θ X t w m) :
    (actual P).Good len a F b v K J M z ↔
      (actual P).Good len a F b v K J (Equiv.refl β) z := by
  unfold Plan.Good
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact passes_iff P len a F b v J M z

#print axioms good_iff
end Six.PromoCriterion
end
end

section
/- Six/PromoRetention.lean -/
/-! Finite exclusion of bad training lists, paper.tex 1995–2011 and 3056.
We condition on all wide data and shifts. Their remaining contribution is
the explicit sum of the normalisers, which can be averaged subsequently. -/

noncomputable section

namespace Six.PromoRetention
set_option maxHeartbeats 160000
open Finset Real PromoInsert PromoDecoder PromoRecovery PromoSplit PromoTraining
open PromoRecords PromoWide PromoMeans PromoDiagonal PromoExposure PromoCross PromoKernel
open PromoCriterion

variable {α β θ X : Type*} {s t w h k m a : ℕ}
variable [Fintype X] [Nonempty X]

/-- Concentration on any fixed set of rounds of the two independent lists. -/
theorem two_sample_tail (R : Finset (Fin m)) (f : X → ℝ) {M v ε : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hb : ∑ x, f x ≤ Fintype.card X * v) (hε : 0 ≤ ε) :
    (((univ : Finset (TwoLists m X)).filter fun x =>
       2 * R.card * v + ε ≤ ∑ i ∈ R, (f (x.1 i) + f (x.2 i))).card : ℝ) * ε^2 ≤
      Fintype.card (TwoLists m X) * (R.card * (2*M)^2) := by
  let μ := (∑ x, f x) / Fintype.card X
  have hpos : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 ≤ μ := div_nonneg (sum_nonneg fun x _ => (hf x).1) hpos.le
  have hv : μ ≤ v := (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hb)
  have hM : μ ≤ M := by
    apply (div_le_iff₀ hpos).mpr
    simpa [mul_comm] using sum_le_sum (s := univ) (fun x _ => (hf x).2)
  let V (x : X × X) := f x.1 + f x.2 - 2 * μ
  have hzero : ∑ x, V x = 0 := by
    simp only [V, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, ← mul_sum, μ, Fintype.card_prod, Nat.cast_mul]
    field_simp
    ring
  let D (i : Fin m) (x : TwoLists m X) := V (x.1 i, x.2 i)
  have orth (i j : Fin m) (hij : i < j) : ∑ x, D i x * D j x = 0 := by
    let e : (Fin m → X × X) ≃ TwoLists m X :=
      Equiv.arrowProdEquivProdArrow _ (fun _ => X) (fun _ => X)
    rw [← Equiv.sum_comp e]
    have hs : samples (univ : Finset (X × X)) (Fin m) = univ := by
      ext y; simp [samples]
    have hz := sum_cross_zero univ V hzero i j hij.ne
    rw [hs] at hz
    exact hz
  apply count_deviations R D _ (fun i _ j _ hij => orth i j hij) hε
  · intro x hx
    have hn := (mem_filter.mp hx).2
    simp only [D, V, sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [hn, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) R.card)]
  · intro i _ x
    dsimp only [D, V]
    exact sq_le_sq' (by linarith only [hf (x.1 i), hf (x.2 i), hM])
      (by linarith only [hf (x.1 i), hf (x.2 i), hm])

/-- Fix all auxiliary information except the two narrow lists. -/
structure Fixed (α β θ : Type*) (t w : ℕ) where
  wide : Wide α β θ t w
  s₁ : θ
  s₂ : θ
  g₁ : Equiv.Perm β
  g₂ : Equiv.Perm β

variable [DecidableEq α] [Fintype α] [DecidableEq β]
variable (P : Plan α β θ X s t w h m) (Z : Fixed α β θ t w)

def draw (x : TwoLists m X) : Draw α β θ X t w m :=
  (Z.wide, (Z.s₁,Z.g₁,x.1), (Z.s₂,Z.g₂,x.2))

/-- One wide probability at a true sampled letter, computed before any
of the narrow data are drawn. -/
def wideProb (u : X) (i : Fin t) : ℝ :=
  let a := Z.wide i
  let rows (j : Fin w) := record id P.e (a.2.2 j)
  query P.e P.B P.N Prod.fst (P.τ a.1) (a.2.1 ∘ P.σ a.1)
    (w, fun j => (rows j, rows j)) (record (P.select Z.wide) P.e u)

omit [Nonempty X] [Fintype X] in
theorem wideProb_eq (len : h+k=m) (x : TwoLists m X) (u : X) :
    (decode P len (Equiv.refl β) (draw Z x)).p (record (P.select Z.wide) P.e u) =
      wideProb P Z u := by
  funext i
  let y := (splitAt len P.π (P.code (Equiv.refl β) (draw Z x))).1
  let a := Z.wide i
  let rows (j : Fin w) := record id P.e (a.2.2 j)
  have hs : wideState P.π y i = (w, fun j => (rows j, rows j)) := by
    refine Prod.ext rfl ?_
    funext j
    simp only [wideState, y, splitAt, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  dsimp only [decode, Plan.decoder, actual, score]
  rw [hs]
  rfl

omit [Nonempty X] [Fintype X] in
theorem wideProb_bounds [Nonempty α] (hN : 1 < P.N) (hc : (Fintype.card α:ℝ) ≤ P.N)
    (u : X) (i : Fin t) :
    0 < wideProb P Z u i ∧ wideProb P Z u i ≤ 1 ∧ -log (wideProb P Z u i) ≤ 2 * log P.N := by
  have he : 1/P.N ≤ 1 := (div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le)
  have hp : 0 < P.N := zero_lt_one.trans hN
  exact ⟨query_pos _ _ hN _ _ _ _ _, predict_le_one _ _ _ _ (by positivity) he,
    (bounded_loss _ _ _ _ hN.le hc).2⟩

lemma rounds_size (len : h+k=m) : (rounds h m).card = k := by
  have eq : rounds h m = univ.image (fun i : Fin k => (⟨h+i.val, by omega⟩ : Fin m)) := by
    ext i
    simp only [rounds, mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
    constructor
    · intro hi
      exact ⟨⟨i.val-h, by omega⟩, Nat.add_sub_of_le hi⟩
    · rintro ⟨j,hj⟩
      omega
  rw [eq, card_image_of_injective _ (fun _ _ he =>
    Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val m) he))), card_univ, Fintype.card_fin]

def cost (a : ℕ) (x : TwoLists m X) : ℝ :=
  let f (u : X) := -log (factor a (wideProb P Z u))
  ∑ i ∈ rounds h m, (f (x.1 i) + f (x.2 i))

variable [Nonempty α] [Fintype β]

omit [Fintype β] in
theorem cost_tail (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N)
    (hc : (Fintype.card α:ℝ) ≤ P.N) {v ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∑ u, -log (∏ i, wideProb P Z u i) ≤ Fintype.card X * (t * v)) :
    (((univ : Finset (TwoLists m X)).filter fun x => 2 * k * (a * v) + ε ≤ cost P Z a x).card : ℝ)
      * ε^2 ≤ Fintype.card (TwoLists m X) * (k * (2 * (a * (2 * log P.N)))^2) := by
  let f (u : X) := -log (factor a (wideProb P Z u))
  have he := wideProb_bounds P Z hN hc
  have hf (u) : 0 ≤ f u ∧ f u ≤ a * (2 * log P.N) :=
    neg_log_factor_bounds ha _ (fun i => (he u i).1)
      (fun i => (he u i).2.1) _ (fun i => (he u i).2.2)
  have hb := sum_neg_log_factor_le univ ha (wideProb P Z) (fun u _ i => (he u i).1) v
    (by rw [card_univ]; exact hv)
  rw [card_univ] at hb
  have ht := two_sample_tail (rounds h m) f hf hb hε
  rw [rounds_size len] at ht
  exact ht

def normalCost (len : h+k=m) (a : ℕ) (x : TwoLists m X) : ℝ :=
  let D := decode P len (Equiv.refl β) (draw Z x)
  let r := both (P.code (Equiv.refl β) (draw Z x))
  ∑ i ∈ rounds h m, normalizer (weight a D.p D.q₁ D.q₂) (view D.pad i.val r)

omit [Fintype X] [Nonempty X] [Nonempty α] in
lemma passes_unmasked (len : h+k=m) (a : ℕ) (F b v J : ℝ) (x : TwoLists m X) :
    (decode P len (Equiv.refl β) (draw Z x)).passes h k a F b v J
        (both (P.code (Equiv.refl β) (draw Z x))) ↔
      normalCost P Z len a x ≤ k * exp (log F + b) ∧ cost P Z a x ≤ 2 * k * (a * v) + J := by
  let D := decode P len (Equiv.refl β) (draw Z x)
  let r := both (P.code (Equiv.refl β) (draw Z x))
  have eq : (∑ i ∈ rounds h m, wideLoss a D.p (view D.pad i.val r) (r i)) = cost P Z a x := by
    unfold cost
    refine sum_congr rfl fun i _ => ?_
    let A := record (P.select Z.wide) P.e
    change -log (factor a (D.p (A (x.1 i)))) + -log (factor a (D.p (A (x.2 i)))) = _
    dsimp only [D,A]
    rw [wideProb_eq, wideProb_eq]
  unfold Decoder.passes
  rw [eq]
  rfl

private theorem exc_count {A : Type*} [Fintype A] [DecidableEq A]
    (S D C : Finset A) (z : A → ℝ) {b : ℝ}
    (hb : 0 < b) (hz : ∀ x, 0 ≤ z x)
    (h : ∀ x ∈ S, x ∉ D → x ∉ C → b ≤ z x) :
    (S.card:ℝ) ≤ D.card + (C.card:ℝ) + (∑ x, z x) / b := by
  let N := univ.filter fun x => b ≤ z x
  have sub : S ⊆ D ∪ C ∪ N := by
    intro x hx
    by_cases hd : x ∈ D
    · exact mem_union_left _ (mem_union_left _ hd)
    by_cases hc : x ∈ C
    · exact mem_union_left _ (mem_union_right _ hc)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h x hx hd hc⟩)
  have ub := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le D C) le_rfl))
  have hN : (N.card : ℝ) ≤ (∑ x, z x) / b := by
    rw [le_div_iff₀ hb, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hz x)
  have ue := Nat.cast_le (α := ℝ) |>.mpr ub
  rw [Nat.cast_add, Nat.cast_add] at ue
  exact ue.trans (add_le_add le_rfl hN)

omit [Fintype X] [Nonempty X] in
theorem normal_nonneg (len : h+k=m) (ha : a ≤ t) (hN : 1 < P.N) (x : TwoLists m X) :
    0 ≤ normalCost P Z len a x := by
  let D := decode P len (Equiv.refl β) (draw Z x)
  have hp (u i) : 0 < D.p u i := score_pos P hN _ _ u i
  have h₁ (s y) : 0 < D.q₁ s y :=
    query_pos D.e D.B (show 1 < D.N from hN) _ _ _ _ _
  have h₂ (s y) : 0 < D.q₂ s y :=
    query_pos D.e D.B (show 1 < D.N from hN) _ _ _ _ _
  have hw (s y) : 0 ≤ weight a D.p D.q₁ D.q₂ s y :=
    (mul_pos (mul_pos (h₁ s y) (h₂ s y)) (factor_pos ha _ (hp y))).le
  unfold normalCost
  exact sum_nonneg fun _ _ => sum_nonneg fun y _ => hw _ y

def allowance (U N ε : ℝ) (m h k : ℕ) := U * log ((m:ℝ)/h) - k * log (1-1/N) + 2*ε

open scoped Classical in
/-- Explicit failure count for the mask-independent test. All non-normaliser
terms are bounded conditionally on fixed wide data, shifts and narrow words.
The final term is linear in the sum of normalisers for subsequent averaging. -/
theorem failed_count [DecidableEq X] (len : h+k=m) (hh : 0 < h) (hk : 0 < k)
    (ha : a ≤ t) (hN : 1 < P.N) (hc : (Fintype.card α:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U v ε : ℝ} (F b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn P.e P.B y).card ≤ U)
    (hv : ∑ u, -log (∏ i, wideProb P Z u i) ≤ Fintype.card X * (t * v)) :
    (((univ : Finset (TwoLists m X)).filter fun x =>
      ¬ (actual P).Good len a F b v (allowance U P.N ε m h k) ε
        (Equiv.refl β) (draw Z x)).card : ℝ) ≤
      4 * Fintype.card (TwoLists m X) * (k * (2 * log P.N)^2) / ε^2 +
      Fintype.card (TwoLists m X) * (k * (2 * (a * (2 * log P.N)))^2) / ε^2 +
      (∑ x, normalCost P Z len a x) / (k * exp (log F+b)) := by

  let K := allowance U P.N ε m h k
  let L₁ : Loss X := trainingLoss (P.τ Z.s₁ ∘ P.select Z.wide) P.e P.B Z.g₁ P.N
  let L₂ : Loss X := trainingLoss (P.τ Z.s₂ ∘ P.select Z.wide) P.e P.B Z.g₂ P.N
  let D := (univ : Finset (TwoLists m X)).filter fun x =>
    x ∈ failed (rounds h m) L₁ K ∨ x.swap ∈ failed (rounds h m) L₂ K
  let C := (univ : Finset (TwoLists m X)).filter fun x =>
    2 * k * (a * v) + ε ≤ cost P Z a x
  have ht := four_losses (P.τ Z.s₁ ∘ P.select Z.wide) (P.τ Z.s₂ ∘ P.select Z.wide)
    P.e P.B hB hg hg' hc hN hε.le hh (show h ≤ m by omega) hU himages
  rw [rounds_size len] at ht
  have hd : (D.card:ℝ) ≤ 4 * Fintype.card (TwoLists m X) * (k * (2 * log P.N)^2) / ε^2 :=
    (le_div_iff₀ (sq_pos_of_pos hε)).mpr ht
  have hw := (le_div_iff₀ (sq_pos_of_pos hε)).mpr (cost_tail P Z len ha hN hc hε.le hv)
  refine le_trans (exc_count _ D C (normalCost P Z len a) (by positivity)
     (normal_nonneg P Z len ha hN) ?_) (add_le_add (add_le_add hd hw) le_rfl)
  intro x hx hD hC
  have hx' := (mem_filter.mp hx).2
  have hl := not_or.mp (show ¬(x ∈ failed (rounds h m) L₁ K ∨ x.swap ∈ failed (rounds h m) L₂ K)
    from fun h => hD (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hcost : cost P Z a x ≤ 2 * k * (a*v) + ε :=
    (not_le.mp (fun h => hC (mem_filter.mpr ⟨mem_univ _,h⟩))).le
  exact le_of_not_ge (fun h => hx' ⟨hg,hg',hl.1,hl.2,
    (passes_unmasked P Z len a F b v ε x).mpr ⟨h,hcost⟩⟩)

open scoped Classical in
/-- A nonempty simultaneous retained set as soon as the explicit finite error
bound is smaller than the number of samples. The same lists then work against
every hidden mask. -/
theorem exists_good [DecidableEq X] (len : h+k=m) (hh : 0 < h) (hk : 0 < k)
    (ha : a ≤ t) (hN : 1 < P.N) (hc : (Fintype.card α:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U v ε : ℝ} (F b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn P.e P.B y).card ≤ U)
    (hv : ∑ u, -log (∏ i, wideProb P Z u i) ≤ Fintype.card X * (t * v))
    (hbudget :
      4 * Fintype.card (TwoLists m X) * (k * (2 * log P.N)^2) / ε^2 +
      Fintype.card (TwoLists m X) * (k * (2 * (a * (2 * log P.N)))^2) / ε^2 +
      (∑ x, normalCost P Z len a x) / (k * exp (log F+b)) < Fintype.card (TwoLists m X)) :
    ∃ x : TwoLists m X, ∀ M, (actual P).Good len a F b v (allowance U P.N ε m h k)
      ε M (draw Z x) := by
  have ht := (failed_count P Z len hh hk ha hN hc hB hg hg' F b hε hU himages hv).trans_lt hbudget
  let ok : TwoLists m X → Prop := fun x =>
    (actual P).Good len a F b v (allowance U P.N ε m h k) ε (Equiv.refl β) (draw Z x)
  have ex : ∃ x, ok x := by
    by_contra! he
    have hall : (univ.filter fun x => ¬ ok x) = univ := filter_true_of_mem fun x _ => he x
    change (((univ : Finset (TwoLists m X)).filter fun x => ¬ ok x).card : ℝ) <
      Fintype.card (TwoLists m X) at ht
    rw [hall, card_univ] at ht
    exact lt_irrefl _ ht
  obtain ⟨x,hx⟩ := ex
  exact ⟨x, fun M => (good_iff P len a F b v _ ε M (draw Z x)).mpr hx⟩

#print axioms failed_count
#print axioms exists_good

end Six.PromoRetention
end
end

section
/- Six/PromoDistribution.lean -/
/-! The full conditional insertion rule gives the kernels in the shift
estimate, paper.tex 1966–1988 and 3044–3054. -/

noncomputable section

namespace Six.PromoDistribution
open Finset PromoDecoder PromoInsert PromoShift CyclePredict

set_option maxHeartbeats 180000
variable {α β : Type*} {m d : ℕ}
variable [Fintype α] [DecidableEq α] [DecidableEq β]

/-- The rule for a proposed letter may use any placeholder at the unknown
position. Its conditional distribution therefore sums to one. -/
theorem query_placeholder (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (g : β → β) (s : History m α β)
    (hm : s.1 ≤ m) (y : β) (x x₀ : α) :
    let v := window pick s (x₀,y)
    query e B N pick id g s (x,y) =
      predict (candidates (restrictions e B) (fun i => g (v i).2))
        (fun i => (v i).1) (1/N) (Fin.last s.1) x := by
  intro v
  have he : (fun i => g (window pick s (x,y) i).2) = fun i => g (v i).2 := by
    funext i
    dsimp only [v, window]
    split <;> rfl
  have hp (j : Fin (s.1+1)) (hj : j ≠ Fin.last s.1) :
      (window pick s (x,y) j).1 = (v j).1 := by
    have hlt : j.val < s.1 := by
      have he' : j.val ≠ s.1 := fun h => hj (Fin.ext h)
      omega
    simp only [v, window, hlt, hlt.trans_le hm, and_self, dite_true]
  dsimp only [query, id]
  rw [he]
  exact predict_congr hp _ _ _

theorem query_sum [Nonempty α] (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (g : β → β) (s : History m α β)
    (hs : s.1 ≤ m) (y : β) :
    ∑ x, query e B N pick id g s (x,y) = 1 := by
  let x₀ := Classical.arbitrary α
  exact (sum_congr rfl (fun x _ => query_placeholder e B N pick g s hs y x x₀)).trans
    (sum_predict _ _ _ _)

/-- An unshifted history and word. The length may be that of a wide or a
narrow test. -/
structure Rule (α β : Type*) (m : ℕ) where
  g : β → β
  pick : Round α β → Letter α β
  hist : History m α β
  valid : hist.1 ≤ m

def shiftLetter (σ : Equiv.Perm α) (τ : Equiv.Perm β) : Equiv.Perm (Letter α β) :=
  Equiv.prodCongr σ τ

def shiftRound (σ : Equiv.Perm α) (τ : Equiv.Perm β) : Equiv.Perm (Round α β) :=
  Equiv.prodCongr (shiftLetter σ τ) (shiftLetter σ τ)

def unshift (pick : Round α β → Letter α β) (σ : Equiv.Perm α) (τ : Equiv.Perm β) :=
  fun r => (shiftLetter σ τ).symm (pick (shiftRound σ τ r))

abbrev back (σ : Equiv.Perm α) (τ : Equiv.Perm β) (s : History m α β) : History m α β :=
  (s.1, (shiftRound σ τ).symm ∘ s.2)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
lemma window_back (pick : Round α β → Letter α β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (s : History m α β) (a : Letter α β) :
    window (unshift pick σ τ) (back σ τ s) a =
      (shiftLetter σ τ).symm ∘ window pick s (shiftLetter σ τ a) := by
  funext i
  simp only [window, unshift, back, Function.comp_apply]
  split <;> simp

/-- Covariance of the smoothed prediction on a shifted training list. The
unshift operation fixes both projections, which are the actual two tests. -/
theorem query_back (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (L : Rule α β m) (a : Letter α β) :
    query e B N (unshift L.pick σ τ) σ (L.g ∘ τ) (back σ τ L.hist) a =
      query e B N L.pick id L.g L.hist (shiftLetter σ τ a) := by
  unfold query
  rw [window_back]
  simp [shiftLetter, back]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
@[simp] lemma unshift_first (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    unshift Prod.fst σ τ = Prod.fst := by
  funext r
  exact (shiftLetter σ τ).symm_apply_apply r.1

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
@[simp] lemma unshift_second (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    unshift Prod.snd σ τ = Prod.snd := by
  funext r
  exact (shiftLetter σ τ).symm_apply_apply r.2

variable [Fintype β] {u : Equiv.Perm β} [Nonempty (colour u d)]

/-- A conditional distribution on the exact period class, extended by zero. -/
def kernel (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ} (hN : 1 < N)
    (L : Rule (colour u d) β m) : Kernel u d where
  p y x := if h : x ∈ colour u d then query e B N L.pick id L.g L.hist (⟨x,h⟩,y) else 0
  nonneg y x := by
    split
    · exact (query_pos _ _ hN _ _ _ _ _).le
    · exact le_rfl
  mass y := by
    let f (x : β) := if h : x ∈ colour u d then
      query e B N L.pick id L.g L.hist (⟨x,h⟩,y) else 0
    change ∑ x, f x = 1
    rw [← sum_subset (subset_univ (colour u d)) (fun x _ hx => by unfold f; simp only [hx, dite_false]),
      ← sum_coe_sort]
    refine (sum_congr rfl ?_).trans (query_sum e B N L.pick L.g L.hist L.valid y)
    intro x _
    unfold f
    simp only [x.property, dite_true]
  support _ _ hx := by simp only [hx, dite_false]

theorem kernel_at (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ}
    (hN : 1 < N) (L : Rule (colour u d) β m) (x : colour u d) (y : β) :
    (kernel e B hN L).p y x = query e B N L.pick id L.g L.hist (x,y) := by
  dsimp only [kernel]
  simp only [x.property, dite_true]

variable {D : ℕ}

/-- The test on shifted-back data. -/
def shifted (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (τ : Fin D → Equiv.Perm (colour u d)) (L : Rule (colour u d) β m)
    (s : Fin D) (a : Letter (colour u d) β) : ℝ :=
  query e B N (unshift L.pick (τ s) (u ^ s.val)) (τ s) (L.g ∘ (u ^ s.val : Equiv.Perm β))
    (back (τ s) (u ^ s.val) L.hist) a

theorem shifted_kernel (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ}
    (hN : 1 < N) (τ : Fin D → Equiv.Perm (colour u d))
    (hτ : ∀ s x, (τ s x).val = (u ^ s.val) x)
    (L : Rule (colour u d) β m) (s : Fin D) (x : colour u d) (y : β) :
    shifted e B N τ L s (x,y) = (kernel e B hN L).p ((u ^ s.val) y) ((u ^ s.val) x) := by
  rw [shifted, query_back, ← hτ s x, kernel_at]
  rfl

end Six.PromoDistribution
end
end

section
/- Six/PromoAverage.lean -/
/-! Conditional normalisation estimate from the actual predictor, paper.tex
1985–1993 and 3050–3054. Both narrow histories may depend on every wide
shift. No restriction is imposed on how they are selected. -/

noncomputable section

namespace Six.PromoAverage
open Finset PromoDecoder PromoDistribution PromoShift PromoMeans CyclePredict
open PromoRecords PromoWide
set_option maxHeartbeats 220000

variable {β : Type*} {d t m w D a : ℕ}

abbrev Shifts (t D : ℕ) := Fin t → Fin D

def avg (f : Shifts t D → Fin D → Fin D → ℝ) : ℝ :=
  ∑ v, ((D:ℝ)⁻¹)^t * ∑ i : Fin D, ∑ j : Fin D, ((D:ℝ)⁻¹ * (D:ℝ)⁻¹) * f v i j

lemma avg_sum {J : Type*} (R : Finset J) (f : J → Shifts t D → Fin D → Fin D → ℝ) :
    avg (fun v i j => ∑ s ∈ R, f s v i j) = ∑ s ∈ R, avg (f s) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := R)]
  exact sum_congr rfl fun i _ => sum_comm

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}
  [Nonempty (colour u d)]

/-- One round's raw normaliser. On fixed original training histories the
recorded inputs and outputs have both been shifted back. -/
def roundCost (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (τ : Fin D → Equiv.Perm (colour u d)) (a : ℕ)
    (P : Fin t → Rule (colour u d) β w)
    (A C : Shifts t D → Rule (colour u d) β m)
    (v : Shifts t D) (i j : Fin D) : ℝ :=
  ∑ y, ∑ x : colour u d, shifted e B N τ (A v) i (x,y) *
    shifted e B N τ (C v) j (x,y) *
    factor a (fun l => shifted e B N τ (P l) (v l) (x,y))

theorem avg_roundCost (peak : Peak u d) {Δ N : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (ha : a ≤ t)
    (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (hN : 1 < N)
    (τ : Fin D → Equiv.Perm (colour u d)) (hτ : ∀ s x, (τ s x).val = (u ^ s.val) x)
    (P : Fin t → Rule (colour u d) β w)
    (A C : Shifts t D → Rule (colour u d) β m) :
    avg (roundCost e B N τ a P A C) ≤
      3 * ((colour u d).card * (1 + Real.log (Fintype.card β)) * d.divisors.card) +
      (Fintype.card β : ℝ) * (3 * Δ) ^ (a + 1) := by
  let P' := fun i => kernel e B hN (P i)
  let A' := fun v => kernel e B hN (A v)
  let C' := fun v => kernel e B hN (C v)
  apply le_trans _ (shifted_normalizer peak hn hcut hΔ ha P' A' C')
  unfold roundCost
  rw [avg_sum]
  refine sum_le_sum fun y _ => ?_
  rw [avg_sum]
  unfold PromoFalse.TestLaw.total
  refine sum_le_sum fun x _ => ?_
  unfold avg
  refine sum_le_sum fun v _ => le_of_eq ?_
  have hmass : (panel hn P' y).mass v = ((D:ℝ)⁻¹)^t := by
    simp [panel, PromoFalse.TestLaw.mass]
  rw [hmass]
  apply congrArg (fun z : ℝ => ((D:ℝ)⁻¹)^t * z)
  have hw : (fun l => shifted e B N τ (P l) (v l) (x,y)) =
      fun l => (panel hn P' y).p l (v l) x := by
    funext l
    exact shifted_kernel e B hN τ hτ (P l) (v l) x y
  simp only [hw, ← mul_assoc, ← sum_mul]
  rw [← independent_shifts]
  simp only [shifted_kernel e B hN τ hτ (A v), shifted_kernel e B hN τ hτ (C v),
    mul_assoc, A', C', PromoFalse.factor]

/-- The unshifted list of training letters supplies one test rule at each
prefix length, independent of the shift at which that test will be used. -/
def previous (e : (colour u d) ↪ β) (g : Equiv.Perm β) (x : Fin m → colour u d)
    (r : ℕ) (hr : r ≤ m) : Rule (colour u d) β m :=
  ⟨g, Prod.fst, (r, fun j => ((x j, e (x j)), (x j, e (x j)))), hr⟩

omit [Nonempty (colour u d)] [DecidableEq β] in
lemma inverse_restrict (e : (colour u d) ↪ β)
    (τ : Fin D → Equiv.Perm (colour u d)) (hτ : ∀ s x, (u ^ s.val) (e x) = e (τ s x))
    (s : Fin D) (x : colour u d) :
    e ((τ s).symm x) = (u ^ s.val).symm (e x) :=
  (u ^ s.val).injective (by rw [hτ, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

omit [Nonempty (colour u d)] in
lemma previous_eq (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (τ : Fin D → Equiv.Perm (colour u d)) (hτ : ∀ s x, (u ^ s.val) (e x) = e (τ s x))
    (g : Equiv.Perm β) (x : Fin m → colour u d) {r : ℕ} (hr : r ≤ m)
    (pick : Round (colour u d) β → Letter (colour u d) β)
    (rows : Fin m → Round (colour u d) β) (s : Fin D)
    (hrows : ∀ j : Fin m, j.val < r → pick (rows j) =
      ((τ s).symm (x j), e ((τ s).symm (x j))))
    (z : Letter (colour u d) β) :
    query e B N pick (τ s) (g ∘ (u ^ s.val : Equiv.Perm β)) (r, rows) z =
      shifted e B N τ (previous e g x r hr) s z := by
  have hw : window pick (r, rows) z =
      window Prod.fst (back (τ s) (u ^ s.val) (previous e g x r hr).hist) z := by
    funext i
    dsimp only [window, back, previous]
    split
    · next h =>
      rw [hrows _ h.1, inverse_restrict e τ hτ]
      rfl
    · rfl
  unfold shifted
  rw [show (previous e g x r hr).pick = Prod.fst from rfl, unshift_first]
  unfold query
  rw [hw]
  rfl

end Six.PromoAverage
end
end

section
/- Six/PromoHistories.lean -/
/-! Average over actual shifted wide and narrow histories, paper.tex
1985–1993 and 3050–3056. The shifted-back lists are parametrised by rank
permutations of the selected training alphabet. -/

noncomputable section

namespace Six.PromoHistories
open Finset Real PromoDecoder PromoDistribution PromoShift PromoMeans CyclePredict
open PromoRecords PromoWide PromoAverage PromoSplit PromoTraining PromoRecovery
open PromoRetention PromoDiagonal PromoCross PromoKernel
set_option maxHeartbeats 250000

variable {β X : Type*} {d t m w D a s h k : ℕ}
variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}

abbrev Setup (u : Equiv.Perm β) (d : ℕ) (X : Type*) (D s t w h m : ℕ) :=
  Plan (colour u d) β (Fin D) X s t w h m

/-- Wide data prior to drawing shifts. -/
structure Original (u : Equiv.Perm β) (d t w : ℕ) where
  g : Fin t → Equiv.Perm β
  x : Fin t → Fin w → colour u d
  g₁ : Equiv.Perm β
  g₂ : Equiv.Perm β

variable (P : Setup u d X D s t w h m) (Z : Original u d t w)

def broad (v : Shifts t D) : Wide (colour u d) β (Fin D) t w :=
  fun l => (v l, Z.g l, (P.τ (v l)).symm ∘ Z.x l)

def fixed (v : Shifts t D) (i j : Fin D) : Fixed (colour u d) β (Fin D) t w :=
  ⟨broad P Z v, i, j, Z.g₁, Z.g₂⟩

def wideRule (l : Fin t) : Rule (colour u d) β w :=
  previous P.e (Z.g l) (Z.x l) w le_rfl

variable (hσ : ∀ i, P.σ i = u ^ i.val)

include hσ in
omit [DecidableEq β] in
lemma restrict (i : Fin D) (x : colour u d) :
    (u ^ i.val) (P.e x) = P.e (P.τ i x) := by
  rw [← hσ]; exact P.restrict i x

include hσ in
lemma wide_eq (len : h+k=m) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) (y : Letter (colour u d) β) (l : Fin t) :
    (decode P len (Equiv.refl β) (draw (fixed P Z v i j) x)).p y l =
    shifted P.e P.B P.N P.τ (wideRule P Z l) (v l) y := by
  let z := draw (fixed P Z v i j) x
  let entries := (splitAt len P.π (P.code (Equiv.refl β) z)).1
  let rows := (wideState P.π entries l).2
  have hr (c : Fin w) (_ : c.val < w) : (rows c).1 =
      ((P.τ (v l)).symm (Z.x l c), P.e ((P.τ (v l)).symm (Z.x l c))) := by
    simp only [rows, wideState, entries, splitAt, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  change query P.e P.B P.N Prod.fst (P.τ (v l)) (Z.g l ∘ P.σ (v l)) (w,rows) y = _
  rw [hσ]
  exact previous_eq P.e P.B P.N P.τ (restrict P hσ) (Z.g l) (Z.x l) le_rfl
    Prod.fst rows (v l) hr y

/-- Inverse shifts act on ranks in the selected union of cycles. -/
structure Ranks where
  inv : Shifts t D → Fin D → Equiv.Perm X
  spec : ∀ v i x, P.select (broad P Z v) (inv v i x) =
    (P.τ i).symm (P.select (broad P Z v) x)

omit [DecidableEq β] in
theorem ranks_exist [Finite X]
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x)) :
    Nonempty (Ranks P Z) := by
  choose f hf using stable
  have hi (v i) : Function.Injective (f v i) := by
    intro x y he
    apply (P.select _).injective
    apply (P.τ i).injective
    rw [← hf v, ← hf v, he]
  let e (v i) := Equiv.ofBijective (f v i) (Finite.injective_iff_bijective.mp (hi v i))
  refine ⟨⟨fun v i => (e v i).symm, ?_⟩⟩
  intro v i x
  apply (P.τ i).injective
  rw [← hf, Equiv.apply_symm_apply]
  exact congrArg (P.select (broad P Z v)) ((e v i).apply_symm_apply x)

variable (L : Ranks P Z)

def backLists (v : Shifts t D) (i j : Fin D) : Equiv.Perm (TwoLists m X) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (L.inv v i))
    (Equiv.arrowCongr (Equiv.refl _) (L.inv v j))

def narrowRule (v : Shifts t D) (r : Fin m) (g : Equiv.Perm β) (x : Fin m → X) :
    Rule (colour u d) β m :=
  previous P.e g (P.select (broad P Z v) ∘ x) r.val r.isLt.le

abbrev shiftedDraw (v : Shifts t D) (i j : Fin D) (x : TwoLists m X) :=
  draw (fixed P Z v i j) (backLists P Z L v i j x)

abbrev state (v : Shifts t D) (i j : Fin D) (x : TwoLists m X) (r : Fin m) :=
  view P.pad r.val (both (P.code (Equiv.refl β) (shiftedDraw P Z L v i j x)))

include hσ in
lemma first_eq (len : h+k=m) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) (r : Fin m) (y : Letter (colour u d) β) :
    (decode P len (Equiv.refl β) (shiftedDraw P Z L v i j x)).q₁
      (state P Z L v i j x r) y =
    shifted P.e P.B P.N P.τ (narrowRule P Z v r Z.g₁ x.1) i y := by
  let rows := (state P Z L v i j x r).2
  let b := P.select (broad P Z v) ∘ x.1
  have hr (c : Fin m) (hc : c.val < r.val) :
      (rows c).1 = ((P.τ i).symm (b c), P.e ((P.τ i).symm (b c))) := by
    simp only [rows, hc, ite_true]
    change (P.select (broad P Z v) (L.inv v i (x.1 c)),
      P.e (P.select (broad P Z v) (L.inv v i (x.1 c)))) = _
    rw [L.spec]
    rfl
  change query P.e P.B P.N Prod.fst (P.τ i) (Z.g₁ ∘ P.σ i) (r.val,rows) y = _
  rw [hσ]
  exact previous_eq P.e P.B P.N P.τ (restrict P hσ) Z.g₁ b r.isLt.le
    Prod.fst rows i hr y

include hσ in
lemma second_eq (len : h+k=m) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) (r : Fin m) (y : Letter (colour u d) β) :
    (decode P len (Equiv.refl β) (shiftedDraw P Z L v i j x)).q₂
      (state P Z L v i j x r) y =
    shifted P.e P.B P.N P.τ (narrowRule P Z v r Z.g₂ x.2) j y := by
  let rows := (state P Z L v i j x r).2
  let b := P.select (broad P Z v) ∘ x.2
  have hr (c : Fin m) (hc : c.val < r.val) :
      (rows c).2 = ((P.τ j).symm (b c), P.e ((P.τ j).symm (b c))) := by
    simp only [rows, hc, ite_true]
    change (P.select (broad P Z v) (L.inv v j (x.2 c)),
      P.e (P.select (broad P Z v) (L.inv v j (x.2 c)))) = _
    rw [L.spec]
    rfl
  change query P.e P.B P.N Prod.snd (P.τ j) (Z.g₂ ∘ P.σ j) (r.val,rows) y = _
  rw [hσ]
  exact previous_eq P.e P.B P.N P.τ (restrict P hσ) Z.g₂ b r.isLt.le
    Prod.snd rows j hr y

def atRound (x : TwoLists m X) (a : ℕ) (r : Fin m) : Shifts t D → Fin D → Fin D → ℝ :=
  roundCost P.e P.B P.N P.τ a (wideRule P Z)
    (fun v => narrowRule P Z v r Z.g₁ x.1) (fun v => narrowRule P Z v r Z.g₂ x.2)

include hσ in
lemma normalCost_eq (len : h+k=m) (a : ℕ) (v : Shifts t D) (i j : Fin D)
    (x : TwoLists m X) :
    normalCost P (fixed P Z v i j) len a (backLists P Z L v i j x) =
      ∑ r ∈ rounds h m, atRound P Z x a r v i j := by
  refine sum_congr rfl fun r _ => ?_
  let D' := decode P len (Equiv.refl β) (shiftedDraw P Z L v i j x)
  change normalizer (weight a D'.p D'.q₁ D'.q₂) (state P Z L v i j x r) = _
  rw [normalizer, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun u' _ => ?_
  have hw : D'.p (u',y) = fun l => shifted P.e P.B P.N P.τ (wideRule P Z l) (v l) (u',y) :=
    funext fun l => wide_eq P Z hσ len v i j (backLists P Z L v i j x) (u',y) l
  rw [weight, hw, first_eq P Z hσ L len v i j x r, second_eq P Z hσ L len v i j x r]

def limit (u : Equiv.Perm β) (d a : ℕ) (Δ : ℝ) :=
  3 * ((colour u d).card * (1 + Real.log (Fintype.card β)) * d.divisors.card) +
    (Fintype.card β : ℝ) * (3 * Δ) ^ (a + 1)

variable [Nonempty (colour u d)]

include hσ in
lemma list_mean (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (hN : 1 < P.N) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (len : h+k=m) (ha : a ≤ t) (x : TwoLists m X) :
    avg (fun v i j => normalCost P (fixed P Z v i j) len a (backLists P Z L v i j x)) ≤
      k * limit u d a Δ := by
  simp only [normalCost_eq P Z hσ L len a]
  rw [avg_sum]
  calc
    _ ≤ ∑ _r ∈ rounds h m, limit u d a Δ := by
      refine sum_le_sum fun r _ => ?_
      exact avg_roundCost peak hn hcut hΔ ha P.e P.B hN P.τ hτ (wideRule P Z)
        (fun v => narrowRule P Z v r Z.g₁ x.1) (fun v => narrowRule P Z v r Z.g₂ x.2)
    _ = _ := by rw [sum_const, nsmul_eq_mul, rounds_size len]

include hσ in
/-- The expectation after summing over all actual training histories is
bounded uniformly in the selection rule and the unshifted wide data. -/
theorem history_mean [Fintype X] (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (hN : 1 < P.N) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (ha : a ≤ t) :
    avg (fun v i j => ∑ x, normalCost P (fixed P Z v i j) len a x) ≤
      Fintype.card (TwoLists m X) * (k * limit u d a Δ) := by
  obtain ⟨L⟩ := ranks_exist P Z stable
  have he (v : Shifts t D) (i j : Fin D) :
      (∑ x, normalCost P (fixed P Z v i j) len a x) =
      ∑ x, normalCost P (fixed P Z v i j) len a (backLists P Z L v i j x) :=
    (Equiv.sum_comp (backLists P Z L v i j) _).symm
  simp only [he]
  rw [avg_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => list_mean P Z hσ L peak hn hcut hΔ hN hτ len ha x

#print axioms history_mean

end Six.PromoHistories
end
end

section
/- Six/PromoSuccess.lean -/
/-! Retaining the narrow training lists after the wide tests, paper.tex
3019–3028 and 3050–3076. The number excluded by either concentration
estimate and by the normaliser test is bounded over the entire shift space. -/

noncomputable section
namespace Six.PromoSuccess
open Finset Real PromoAverage PromoHistories PromoRetention PromoCross PromoKernel
open PromoCriterion CyclePredict
open scoped Classical

set_option maxHeartbeats 230000

variable {β X : Type*} {d t m w D a s h k : ℕ}

lemma avg_mono {f g : Shifts t D → Fin D → Fin D → ℝ} (h : ∀ v i j, f v i j ≤ g v i j) :
    avg f ≤ avg g := by
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h v i j) (by positivity)) (by positivity)

lemma avg_affine (hn : 0 < D) (f : Shifts t D → Fin D → Fin D → ℝ) (b C : ℝ) :
    avg (fun v i j => C + f v i j / b) = C + avg f / b := by
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr hn
  have hc : avg (fun (_v : Shifts t D) _ _ => C) = C := by
    simp only [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Shifts, Fintype.card_fun, Nat.cast_pow, inv_pow]
    field_simp
  calc
    _ = avg (fun (_v : Shifts t D) _ _ => C) + avg f / b := by
      simp only [avg, mul_add, sum_add_distrib, sum_div, mul_div_assoc]
    _ = _ := by rw [hc]

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}
  [Nonempty (colour u d)] [Fintype X] [DecidableEq X] [Nonempty X]
variable (P : Setup u d X D s t w h m) (Z : Original u d t w)

/-- Fixed wide test histories, including all shifts. The narrow shift
indices in this expression are arbitrary placeholders. -/
def eligible (hn : 0 < D) (V : ℝ) (v : Shifts t D) : Prop :=
  ∑ x, -log (∏ i, wideProb P (fixed P Z v ⟨0,hn⟩ ⟨0,hn⟩) x i) ≤
    Fintype.card X * (t * V)

def bad (len : h+k=m) (a : ℕ) (b V K J : ℝ) (v : Shifts t D) (i j : Fin D) :=
  (univ : Finset (TwoLists m X)).filter fun x =>
    ¬ (actual P).Good len a (colour u d).card b V K J (Equiv.refl β) (draw (fixed P Z v i j) x)

def error (N Δ b ε : ℝ) (u : Equiv.Perm β) (d k a : ℕ) :=
  4 * k * (2 * log N)^2 / ε^2 + k * (2 * (a * (2 * log N)))^2 / ε^2 +
    limit u d a Δ / exp (log (colour u d).card + b)

/-- The three exceptional counts in a common space. The two narrow words
are fixed. The wide shifts in S have already passed the
wide-data tests. Their contributions can be bounded without dividing by the
chance of that selection. -/
theorem bad_average
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U V ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → β,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (S : Finset (Shifts t D)) (hS : ∀ v ∈ S, eligible P Z hn V v) :
    avg (fun v i j => if v ∈ S then
      ((bad P Z len a b V (allowance U P.N ε m h k) ε v i j).card:ℝ) else 0)
      ≤ Fintype.card (TwoLists m X) * error P.N Δ b ε u d k a := by
  let L := (Fintype.card (TwoLists m X) : ℝ)
  let B := exp (log (colour u d).card + b)
  let C := 4 * L * (k * (2 * log P.N)^2) / ε^2 + L * (k * (2 * (a * (2 * log P.N)))^2) / ε^2
  let f (v : Shifts t D) (i j : Fin D) := ∑ x, normalCost P (fixed P Z v i j) len a x
  have hbp : 0 < B := exp_pos _
  have hkp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have him : (Fintype.card (colour u d):ℝ) ≤ P.N := by rw [Fintype.card_coe]; exact hc
  calc
    _ ≤ avg (fun v i j => C + f v i j / (k*B)) := by
      refine avg_mono fun v i j => ?_
      by_cases hv : v ∈ S
      · simp only [hv, ite_true]
        exact failed_count P (fixed P Z v i j) len hh hk ha hN him hB hg hg'
          (colour u d).card b hε hU himages (hS v hv)
      · simp only [hv, ite_false]
        have hf : 0 ≤ f v i j := sum_nonneg fun x _ =>
          normal_nonneg P (fixed P Z v i j) len ha hN x
        dsimp only [C, L]
        positivity
    _ = C + avg f / (k*B) := avg_affine hn f _ _
    _ ≤ C + L * (k * limit u d a Δ) / (k*B) := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right
        (history_mean P Z hσ peak hn hcut hΔ hN hτ stable len ha) (mul_pos hkp hbp).le
    _ = _ := by
      rw [show L * (k * limit u d a Δ) / (k*B) = L * (limit u d a Δ / B) by field_simp]
      dsimp only [C, L, error, B]
      ring

omit [Fintype β] [DecidableEq β] in
lemma avg_indicator (hn : 0 < D) (S : Finset (Shifts t D)) (L : ℝ) :
    avg (fun v (_i _j : Fin D) => if v ∈ S then L else 0) = (S.card:ℝ) / (D:ℝ)^t * L := by
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr hn
  unfold avg
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    filter_mem_eq_inter, univ_inter, inv_pow]
  field_simp

/-- When the eligible fraction exceeds the explicit error, at least one
choice of all shifts and lists is retained for every mask. -/
theorem simultaneous
    (hσ : ∀ i, P.σ i = u ^ i.val) (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
    (peak : Peak u d) {Δ : ℝ} (hn : 0 < D)
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (stable : ∀ v i x, ∃ y, P.select (broad P Z v) y = P.τ i (P.select (broad P Z v) x))
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hN : 1 < P.N) (hc : ((colour u d).card:ℝ) ≤ P.N)
    (hB : ∀ g ∈ P.B, g.symm ∈ P.B) (hg : Z.g₁ ∈ P.B) (hg' : Z.g₂ ∈ P.B)
    {U V ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → β,
      log (PromoInsert.imagesIn P.e P.B y).card ≤ U)
    (S : Finset (Shifts t D)) (hS : ∀ v ∈ S, eligible P Z hn V v)
    (hs : error P.N Δ b ε u d k a < S.card / (D:ℝ)^t) :
    ∃ v ∈ S, ∃ (i j : Fin D) (x : TwoLists m X), ∀ M,
      (actual P).Good len a (colour u d).card b V (allowance U P.N ε m h k) ε M
        (draw (fixed P Z v i j) x) := by
  have hu := bad_average P Z hσ hτ peak hn hcut hΔ stable len hh hk ha hN hc hB hg hg'
    b hε hU himages S hS
  by_contra! hfail
  let L := (Fintype.card (TwoLists m X):ℝ)
  have hl : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have he (v) (i j : Fin D) :
      (if v ∈ S then ((bad P Z len a b V (allowance U P.N ε m h k) ε v i j).card:ℝ) else 0) =
        if v ∈ S then L else 0 := by
    by_cases hv : v ∈ S
    · have hall : bad P Z len a b V (allowance U P.N ε m h k) ε v i j = univ := by
        apply filter_true_of_mem
        intro x _ hx
        obtain ⟨M,hM⟩ := hfail v hv i j x
        exact hM ((good_iff P len _ _ _ _ _ _ M _).mpr hx)
      simp only [hall, card_univ, L]
    · simp [hv]
  simp only [he] at hu
  rw [avg_indicator hn, mul_comm] at hu
  exact (not_le.mpr (mul_lt_mul_of_pos_left hs hl)) hu

#print axioms bad_average
#print axioms simultaneous

end Six.PromoSuccess
end
end

section
/- Six/PromoSelector.lean -/
/-! A choice of the whole-cycle selector, paper.tex 3023–3028 and 3076.
The ranks have fixed cardinality. The choices are made for all outcomes
before the narrow shifts are drawn, including the abandoned wide draws. -/
noncomputable section

namespace Six.PromoSelector

open Finset Real PromoDecoder PromoInsert PromoRecovery PromoCross PromoSplit PromoHistories
open PromoRetention PromoSuccess CyclePredict

set_option maxHeartbeats 220000
variable {β X : Type*} {d t m w D s h : ℕ}
variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β}
variable [Fintype X]

/-- Enumerate the selected H by an embedding into the full alphabet. -/
theorem choose_ranks (hd : 0 < d) (hD : 4 * d ≤ D)
    (τ : Fin D → Equiv.Perm (colour u d))
    (hτ : ∀ i x, (τ i x).val = (u ^ i.val) x)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    (Z : colour u d → ℝ) (hZ : ∀ x, 0 ≤ Z x) {b : ℝ} (hb : 0 < b)
    (h : ∑ x, Z x ≤ 0.99993 * b * (colour u d).card) :
    ∃ f : X ↪ (colour u d), (∀ i x, ∃ y, f y = τ i (f x)) ∧
      (∑ x, Z (f x)) ≤ Fintype.card X * b := by
  let F := colour u d
  let z (i : β) : ℝ := if hi : i ∈ F then Z ⟨i,hi⟩ else 0
  have iz (x : F) : z x.val = Z x := by simp only [z, x.property, dite_true]; rfl
  have hz (i) (hi : i ∈ F) : 0 ≤ z i := (hZ ⟨i,hi⟩).trans_eq (iz ⟨i,hi⟩).symm
  have he : (∑ i ∈ F, z i) = ∑ x, Z x := by
    rw [← sum_coe_sort]
    exact sum_congr rfl fun x _ => iz x
  obtain ⟨H, sub, hs, _, inv, cost, _⟩ :=
    PromoCycles.choose_for_wide (u := u) hd hD F (fun _ => mem_colour) z hz hb (he.trans_le h)
  let r : X ≃ H := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hsize]; exact hs.symm)
  let f : X ↪ F := ⟨fun x => ⟨(r x).val, sub (r x).property⟩,
    fun _ _ he => r.injective (Subtype.ext (congrArg (@Subtype.val β (· ∈ F)) he))⟩
  refine ⟨f, ?_, ?_⟩
  · intro i x
    have hi : (τ i (f x)).val ∈ H := by
      rw [hτ, Equiv.Perm.coe_pow]
      exact inv _ (r x).property _
    obtain ⟨y, hy⟩ := r.surjective ⟨_,hi⟩
    exact ⟨y, Subtype.ext (congrArg (@Subtype.val β (· ∈ H)) hy)⟩
  · have hc : Fintype.card X = H.card := hsize.trans hs.symm
    calc
      _ = ∑ x, z (r x).val := sum_congr rfl fun x _ => (iz (f x)).symm
      _ = ∑ i ∈ H, z i := by rw [← sum_coe_sort H z]; exact Equiv.sum_comp r (fun y => z y.val)
      _ ≤ _ := by rw [hc]; linarith only [cost, mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) H.card)]

variable [Nonempty (colour u d)] (P : Setup u d X D s t w h m)

/-- All wide scores on the full alphabet. Neither the selected set nor
either narrow shift is used. -/
def before (A : Wide (colour u d) β (Fin D) t w) (x : colour u d) (i : Fin t) : ℝ :=
  let a := A i
  let y (j : Fin w) := record id P.e (a.2.2 j)
  query P.e P.B P.N Prod.fst (P.τ a.1) (a.2.1 ∘ P.σ a.1)
    (w, fun j => (y j, y j)) (x,P.e x)

def loss (A : Wide (colour u d) β (Fin D) t w) (x : colour u d) :=
  -log (∏ i, before P A x i)

omit [Fintype X] in
theorem nonneg (hN : 1 < P.N) (A : Wide (colour u d) β (Fin D) t w) (x) :
    0 ≤ loss P A x := by
  have hp (i) : 0 < before P A x i := query_pos _ _ hN _ _ _ _ _
  have hc (i) : before P A x i ≤ 1 :=
    predict_le_one _ _ _ _ (one_div_nonneg.mpr (zero_le_one.trans hN.le))
      ((div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le))
  exact neg_nonneg.mpr (log_nonpos (prod_nonneg fun i _ => (hp i).le)
    (prod_le_one₀ (fun i _ => (hp i).le) fun i _ => hc i))

/-- Rank sets are chosen uniformly in size even on an abandoned wide draw.
The fallback selection uses a zero score. -/
theorem selector (hd : 0 < d) (hD : 4 * d ≤ D)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    {V : ℝ} (hV : 0 < t * V) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      (∀ A i x, ∃ y, sel A y = P.τ i (sel A x)) ∧
      ∀ A, (∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card →
        (∑ x, loss P A (sel A x)) ≤ Fintype.card X * (t * V) := by
  have give (A : Wide (colour u d) β (Fin D) t w) :
      ∃ f : X ↪ (colour u d), (∀ i x, ∃ y, f y = P.τ i (f x)) ∧
        ((∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card →
        (∑ x, loss P A (f x)) ≤ Fintype.card X * (t * V)) := by
    by_cases he : (∑ x, loss P A x) ≤ 0.99993 * (t * V) * (colour u d).card
    · obtain ⟨f,hf,hc⟩ := choose_ranks hd hD P.τ hτ hsize (loss P A) (nonneg P hN A) hV he
      exact ⟨f,hf,fun _ => hc⟩
    · obtain ⟨f,hf,_⟩ := choose_ranks hd hD P.τ hτ hsize (fun _ => 0) (fun _ => le_rfl)
        hV (by rw [sum_const_zero]; positivity)
      exact ⟨f,hf, fun h => False.elim (he h)⟩
  choose f hf hc using give
  exact ⟨f,hf,hc⟩

open PromoAverage PromoDistribution

variable (Z : Original u d t w)

/-- Wide losses at unshifted letters. -/
def unshifted (i : Fin t) (x : colour u d) : ℝ :=
  query P.e P.B P.N Prod.fst id (Z.g i) (wideRule P Z i).hist (x, P.e x)

omit [Fintype X] [Nonempty (colour u d)] in
theorem before_shift (hσ : ∀ i, P.σ i = u ^ i.val)
    (v : Shifts t D) (x : colour u d) (l : Fin t) :
    before P (broad P Z v) x l = unshifted P Z l (P.τ (v l) x) := by
  let rows := fun j : Fin w =>
    let y := record id P.e ((P.τ (v l)).symm (Z.x l j))
    (y, y)
  change query P.e P.B P.N Prod.fst (P.τ (v l)) (Z.g l ∘ P.σ (v l))
    (w,rows) (x,P.e x) = _
  rw [hσ, previous_eq P.e P.B P.N P.τ (restrict P hσ) (Z.g l) (Z.x l) le_rfl
    Prod.fst rows (v l) (fun _ _ => rfl), shifted, query_back]
  have eq : shiftLetter (P.τ (v l)) (u ^ (v l).val) (x,P.e x) =
      (P.τ (v l) x,P.e (P.τ (v l) x)) := by rw [← restrict P hσ]; rfl
  rw [eq]
  rfl

omit [Fintype X] in
theorem loss_shift (hσ : ∀ i, P.σ i = u ^ i.val) (hN : 1 < P.N) (v : Shifts t D) :
    (∑ x, loss P (broad P Z v) x) = ∑ i, ∑ x, -log (unshifted P Z i x) := by
  have hp (x) (i) : before P (broad P Z v) x i ≠ 0 := (query_pos _ _ hN _ _ _ _ _).ne'
  unfold loss
  simp only [Real.log_prod (fun i _ => hp _ i), ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_congr rfl fun x _ => by rw [before_shift P Z hσ v x i]).trans
    (Equiv.sum_comp (P.τ (v i)) (fun x => -log (unshifted P Z i x)))

/-- A single selector works for every admissible wide dataset and every
shift. In particular the selector is independent of all narrow samples. -/
theorem eligible_all (hd : 0 < d) (hD : 4 * d ≤ D)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hsize : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    {V : ℝ} (hV : 0 < t * V) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      (∀ A i x, ∃ y, sel A y = P.τ i (sel A x)) ∧
      ∀ Z : Original u d t w, (∑ i, ∑ x, -log (unshifted P Z i x)) ≤
        0.99993 * (t * V) * (colour u d).card →
      ∀ v, eligible ({P with select:=sel}) Z (by omega) V v := by
  obtain ⟨f,hf,he⟩ := selector P hd hD hτ hN hsize hV
  refine ⟨f,hf,fun Z hz v => ?_⟩
  exact he (broad P Z v) ((loss_shift P Z hσ hN v).trans_le hz)

#print axioms eligible_all

end Six.PromoSelector
end
end

section
/- Six/PromoTrials.lean -/
/-! Abandoning large average losses on wide training data, paper.tex
3019–3028. The estimate is uniform in all test words from the ball. -/

noncomputable section

namespace Six.PromoTrials
open Finset Real PromoInsert PromoHistories PromoSelector PromoDecoder PromoAverage
open CyclePredict

set_option maxHeartbeats 190000
variable {β X α : Type*} {d t m w D s h : ℕ}

lemma coordinate [Fintype α] [Nonempty α] (i : Fin t) (f : α → ℝ)
    {b : ℝ} (hb : ∑ x, f x ≤ Fintype.card α * b) :
    ∑ x : Fin t → α, f (x i) ≤ Fintype.card (Fin t → α) * b := by
  let e : Equiv.Perm ((Fin t → α) × α) :=
    let z : (Fin t → α) × α → (Fin t → α) × α :=
      fun x => (Function.update x.1 i x.2,x.1 i)
    have inv : Function.Involutive z := by intro x; simp [z]
    ⟨z,z,inv,inv⟩
  have hs := Equiv.sum_comp e (fun x => f x.2)
  change (∑ x : (Fin t → α) × α, f (x.1 i)) = ∑ x : (Fin t → α) × α, f x.2 at hs
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card α by positivity)
  rw [hs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)


section
variable [Fintype α] [DecidableEq α] [Nonempty α] [DecidableEq β]

def lastScore (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (g : Equiv.Perm β) (x : Fin w → α) (z : α) : ℝ :=
  query e B N Prod.fst id g
    (w,fun i => ((x i,e (x i)),(x i,e (x i)))) (z,e z)

omit [Nonempty α] in
lemma snoc_eq (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (g : Equiv.Perm β) (x : Fin w → α) (z : α) :
    let a := Fin.snocEquiv (fun _ : Fin (w+1) => α) (z,x)
    lastScore e B N g x z =
      predict (candidates (restrictions e B) ((g ∘ e) ∘ a)) a (1/N) (Fin.last w) (a (Fin.last w)) := by
  let a := Fin.snoc (α:=fun _ : Fin (w+1) => α) x z
  let H : History w α β := (w,fun i => ((x i,e (x i)),(x i,e (x i))))
  have hw : window Prod.fst H (z,e z) = fun i => (a i,e (a i)) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [a, window, H]
    · simp [a, window, H, i.isLt]
  change query e B N Prod.fst id g H (z,e z) = predict _ a _ _ (a (Fin.last w))
  rw [query, hw]
  rw [show a (Fin.last w) = z from Fin.snoc_last _ _]
  rfl

lemma last_mean (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) {g : Equiv.Perm β} (hg : g ∈ B)
    {N K U : ℝ} (hn : 1 < N) (hK : 1 < K) (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (N-1) ≤ log K)
    (hU : ∀ y : Fin (w+1) → β, log (imagesIn e B y).card ≤ U) :
    (∑ x : Fin w → α, ∑ z, -log (lastScore e B N g x z)) ≤
      Fintype.card (Fin w → α) * (0.99991 * log K * Fintype.card α) := by
  have hpos : (0:ℝ) < Fintype.card α := by positivity
  have hn' := zero_lt_one.trans hn
  have hi := ball_iid_insert_loss e B hB hg (Fin.last w) (p:=fun _ => (Fintype.card α:ℝ)⁻¹)
    (fun _ => by positivity) (by simp [hpos.ne']) (show 0 ≤ 1/N by positivity)
    ((div_lt_iff₀ hn').mpr (by simpa)) hU
  have hu := hi.trans (rate_bound hn hK (Nat.succ_pos _) hlength hsize)
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (w+1) => α)),
    Fintype.sum_prod_type, sum_comm] at hu
  simp only [prod_const, card_univ, Fintype.card_fin, ← mul_sum, inv_pow] at hu
  rw [inv_mul_le_iff₀ (by positivity)] at hu
  simp only [snoc_eq]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hu.trans_eq (by ring)
end

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β} [Nonempty (colour u d)]
variable (P : Setup u d X D s t w h m)

abbrev Lists (u : Equiv.Perm β) (d t w : ℕ) := Fin t → Fin w → colour u d

def total (g : Fin t → Equiv.Perm β) (x : Lists u d t w) :=
  ∑ i, ∑ z, -log (lastScore P.e P.B P.N (g i) (x i) z)

lemma mean (hB : ∀ g ∈ P.B, g.symm ∈ P.B) {g : Fin t → Equiv.Perm β}
    (hg : ∀ i, g i ∈ P.B)
    {K U : ℝ} (hn : 1 < P.N) (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log K)
    (hU : ∀ y : Fin (w+1) → β, log (imagesIn P.e P.B y).card ≤ U) :
    (∑ x, total P g x) ≤
      Fintype.card (Lists u d t w) * (0.99991 * (t * log K) * (colour u d).card) := by
  unfold total
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) (fun i _ => coordinate i
    (fun x => ∑ z, -log (lastScore P.e P.B P.N (g i) x z))
    (last_mean _ _ hB (hg i) hn hK hlength hsize hU))).trans_eq
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_coe]
  unfold Lists
  ring

lemma fraction {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {b : ℝ} (hb : 0 < b) (hf : ∀ x, 0 ≤ f x)
    (hu : ∑ x, f x ≤ Fintype.card Ω * (0.99991 * b)) :
    0.00002 * Fintype.card Ω ≤ ((univ.filter fun x => f x ≤ 0.99993 * b).card:ℝ) := by
  let S := univ.filter fun x => f x ≤ 0.99993 * b
  have ha : (0.99993 * b) * Fintype.card Ω ≤
      (∑ x, f x) + S.card * (0.99993 * b) := by
    rw [mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    simp only [S, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    · linarith only [hf x]
    · linarith
  change _ ≤ (S.card : ℝ)
  apply le_of_mul_le_mul_right _ hb
  linarith only [ha, hu, mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) hb.le]

variable [Fintype X]
open PromoSplit PromoRecovery PromoSuccess

/-- The rank selector is fixed independently of the words. For every tuple
of wide words and any two narrow words, all shifts are eligible on a
proportion at least 0.00002 of the wide draws. -/
theorem wide_trials (hd : 0 < d) (hD : 4 * d ≤ D)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hc : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    (ht : 0 < t) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    {K U : ℝ} (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log K)
    (hU : ∀ y : Fin (w+1) → β, log (imagesIn P.e P.B y).card ≤ U) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      (∀ A i x, ∃ y, sel A y = P.τ i (sel A x)) ∧
      ∀ g : Fin t → Equiv.Perm β, (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w), 0.00002 * Fintype.card (Lists u d t w) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible ({P with select:=sel}) ⟨g,x,g₁,g₂⟩ (by omega) (log K) v := by
  have hp : 0 < t * log K := mul_pos (by positivity) (log_pos hK)
  have hc' : (0:ℝ) < (colour u d).card := by
    rw [← Fintype.card_coe]
    positivity
  obtain ⟨sel,hs,he⟩ := eligible_all P hd hD hσ hτ hN hc hp
  refine ⟨sel,hs,fun g hg => ?_⟩
  have hpos : ∀ x, 0 ≤ total P g x := by
    intro x
    refine sum_nonneg fun i _ => sum_nonneg fun z _ => neg_nonneg.mpr (log_nonpos ?_ ?_)
    · exact (query_pos _ _ hN _ _ _ _ _).le
    · exact predict_le_one _ _ _ _ (one_div_nonneg.mpr (zero_le_one.trans hN.le))
        ((div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le))
  have hf := fraction _ (mul_pos hp hc') hpos (by
    rw [← mul_assoc (0.99991:ℝ)]
    exact mean P hB hg hN hK hlength hsize hU)
  refine ⟨_, hf, fun x hx g₁ g₂ => he ⟨g,x,g₁,g₂⟩ ?_⟩
  rw [mul_assoc (0.99993:ℝ)]
  exact (mem_filter.mp hx).2

#print axioms wide_trials

end Six.PromoTrials
end
end

section
/- Six/PromoMass.lean -/
/-! Counting retained training draws among all auxiliary draws,
paper.tex lines 3023–3028, 3050–3056 and 3076. -/

noncomputable section

namespace Six.PromoMass
open Finset Real PromoInsert PromoHistories PromoSelector PromoDecoder PromoAverage
open CyclePredict PromoSplit PromoRecovery PromoSuccess PromoRetention PromoTrials
open PromoCross PromoKernel
open scoped Classical

set_option maxHeartbeats 250000
variable {β X : Type*} {d t m w D s h k a : ℕ}

abbrev Short (t D m : ℕ) (X : Type*) := Shifts t D × Fin D × Fin D × TwoLists m X

theorem normalized [Fintype X] (hn : 0 < D) (f : Short t D m X → Prop) :
    avg (fun v i j => ((univ.filter (fun x => ¬ f (v,i,j,x))).card:ℝ)) =
      ((univ.filter fun x => ¬ f x).card : ℝ) / ((D:ℝ)^t * D * D) := by
  have hd : (0:ℝ) < D := by positivity
  simp only [avg, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Fintype.sum_prod_type, ← mul_sum, inv_pow, Short]
  field_simp

theorem retain [Fintype X] (hn : 0 < D) (f : Short t D m X → Prop) {δ : ℝ}
    (h : avg (fun v i j => ((univ.filter (fun x => ¬ f (v,i,j,x))).card:ℝ)) ≤
      Fintype.card (TwoLists m X) * δ) :
    (1-δ) * Fintype.card (Short t D m X) ≤ ((univ.filter f).card:ℝ) := by
  rw [normalized hn, div_le_iff₀ (by positivity)] at h
  have hp : ((univ.filter f).card:ℝ) + ((univ.filter fun x => ¬ f x).card : ℝ) =
      Fintype.card (Short t D m X) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=univ) f).trans card_univ
  have he : (Fintype.card (Short t D m X):ℝ) =
      Fintype.card (TwoLists m X) * ((D:ℝ)^t * D * D) := by
    simp only [Short, Shifts, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow]
    ring
  rw [he] at hp ⊢
  linarith only [h,hp]


theorem portion {A B : Type*} [Fintype A] [Fintype B] (f : A × B → Prop)
    (S : Finset A) {p q : ℝ} (hq : 0 ≤ q) (hp : p * Fintype.card A ≤ (S.card:ℝ))
    (hf : ∀ a ∈ S, q * Fintype.card B ≤ ((univ.filter fun b => f (a,b)).card : ℝ)) :
    p * q * Fintype.card (A × B) ≤ ((univ.filter f).card : ℝ) := by
  calc
    _ = p * Fintype.card A * (q * Fintype.card B) := by
      rw [Fintype.card_prod,Nat.cast_mul]; ring
    _ ≤ S.card * (q * Fintype.card B) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = ∑ _ ∈ S, q * (Fintype.card B:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ S, ((univ.filter fun b => f (a,b)).card : ℝ) := sum_le_sum hf
    _ ≤ ∑ a, ((univ.filter fun b => f (a,b)).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by simp only [card_filter,Fintype.sum_prod_type,Nat.cast_sum]

variable [Fintype β] [DecidableEq β] {u : Equiv.Perm β} [Nonempty (colour u d)]
variable (P : Setup u d X D s t w h m)

abbrev Bundle (u : Equiv.Perm β) (d t w D m : ℕ) (X : Type*) :=
  Lists u d t w × Short t D m X

abbrev Words (β : Type*) (t : ℕ) :=
  (Fin t → Equiv.Perm β) × Equiv.Perm β × Equiv.Perm β

def pack (g : Words β t) (z : Bundle u d t w D m X) :
    Draw (colour u d) β (Fin D) X t w m :=
  draw (fixed P ⟨g.1,z.1,g.2.1,g.2.2⟩ z.2.1 z.2.2.1 z.2.2.2.1) z.2.2.2.2

omit [Nonempty (colour u d)] [DecidableEq β] in
theorem injective :
    Function.Injective (fun x : Words β t × Bundle u d t w D m X => pack P x.1 x.2) := by
  rintro ⟨⟨g,g₁,g₂⟩,x,v,i,j,p,q⟩ ⟨⟨g',g₁',g₂'⟩,x',v',i',j',p',q'⟩ he
  simp only [pack, draw, fixed, broad, Prod.mk.injEq, funext_iff, Function.comp_apply] at he ⊢
  exact ⟨⟨fun l => (he.1 l).2.1, he.2.1.2.1, he.2.2.2.1⟩,
    fun l c => (P.τ (v l)).symm.injective (by
      have hx := (he.1 l).2.2 c
      rw [← (he.1 l).1] at hx
      exact hx),
    fun l => (he.1 l).1, he.2.1.1, he.2.2.1, he.2.1.2.2, he.2.2.2.2⟩

variable [Fintype X] [Nonempty X] [DecidableEq X]

def success (len : h+k=m) (a : ℕ) (b V H J : ℝ)
    (g : Words β t) (z : Bundle u d t w D m X) : Prop :=
  (actual P).Good len a (colour u d).card b V H J (Equiv.refl β) (pack P g z)

theorem retained (hd : 0 < d) (hD : 4 * d ≤ D)
    (hσ : ∀ i, P.σ i = u ^ i.val)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (hN : 1 < P.N)
    (hc : Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d)
    (ht : 0 < t) (hB : ∀ g ∈ P.B, g.symm ∈ P.B)
    {K U : ℝ} (hK : 1 < K)
    (hlength : U / (0.9999 * log K) ≤ (↑(w+1:ℕ) : ℝ))
    (hsize : 100000 / (P.N-1) ≤ log K)
    (hu : ∀ y : Fin (w+1) → β, log (imagesIn P.e P.B y).card ≤ U)
    (peak : Peak u d) {Δ : ℝ}
    (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D) (hΔ : 0 ≤ Δ)
    (len : h+k=m) (hh : 0 < h) (hk : 0 < k) (ha : a ≤ t)
    (hcard : ((colour u d).card:ℝ) ≤ P.N)
    {ε : ℝ} (b : ℝ) (hε : 0 < ε) (hU : 0 ≤ U)
    (himages : ∀ i ∈ PromoDiagonal.rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn P.e P.B y).card ≤ U)
    (herr : error P.N Δ b ε u d k a ≤ 1) :
    ∃ sel : Wide (colour u d) β (Fin D) t w → (X ↪ colour u d),
      ∀ g : Words β t, (∀ i, g.1 i ∈ P.B) → g.2.1 ∈ P.B → g.2.2 ∈ P.B →
      0.00002 * (1-error P.N Δ b ε u d k a) * Fintype.card (Bundle u d t w D m X) ≤
      ((univ.filter (success ({P with select:=sel}) len a b (log K)
        (allowance U P.N ε m h k) ε g)).card:ℝ) := by
  obtain ⟨sel,stable,he⟩ := wide_trials P hd hD hσ hτ hN hc ht hB hK hlength hsize hu
  refine ⟨sel,fun g hg hg₁ hg₂ => ?_⟩
  obtain ⟨S,hs,ok⟩ := he g.1 hg
  have hn : 0 < D := by omega
  refine portion _ S (sub_nonneg.mpr herr) hs (fun x hx => retain hn _ ?_)
  let R : Setup u d X D s t w h m := {P with select:=sel}
  let Z : Original u d t w := ⟨g.1,x,g.2.1,g.2.2⟩
  have hbad := bad_average R Z hσ hτ peak hn hcut hΔ
    (fun v => stable (broad R Z v)) len hh hk ha hN hcard hB hg₁ hg₂ b hε hU himages
    univ (fun v _ => ok x hx g.2.1 g.2.2 v)
  simp only [mem_univ, ite_true] at hbad
  exact hbad

#print axioms retained

/-- All t+2 test words are sampled in the same ball. -/
def tuples (B : Finset (Equiv.Perm β)) (t : ℕ) : Finset (Words β t) :=
  (Fintype.piFinset fun _ : Fin t => B) ×ˢ (B ×ˢ B)

def draws : Finset (Draw (colour u d) β (Fin D) X t w m) :=
  (tuples P.B t ×ˢ (univ : Finset (Bundle u d t w D m X))).image
    (fun x => pack P x.1 x.2)

omit [DecidableEq β] [Nonempty (colour u d)] [Nonempty X] [DecidableEq X] in
theorem draws_card :
    (draws P).card = P.B.card^(t+2) * (colour u d).card^(w*t) * D^(t+2) *
      (Fintype.card X)^(2*m) := by
  rw [draws, card_image_of_injective _ (injective P)]
  simp only [tuples, card_product, Fintype.card_piFinset, prod_const, card_univ, Bundle, Lists,
    Short, Shifts, TwoLists, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, pow_add, pow_mul]
  ring

omit [Nonempty X] [Nonempty (colour u d)] [DecidableEq X] in
theorem draws_fraction (len : h+k=m) (a : ℕ) (b V H J : ℝ) {p : ℝ}
    (hf : ∀ g : Words β t, (∀ i, g.1 i ∈ P.B) → g.2.1 ∈ P.B → g.2.2 ∈ P.B →
      p * Fintype.card (Bundle u d t w D m X) ≤
      ((univ.filter (success P len a b V H J g)).card:ℝ)) :
    p * (draws P).card ≤
      (((draws P).filter ((actual P).Good len a (colour u d).card b V H J (Equiv.refl β))).card:ℝ) := by
  have he := injective P
  rw [draws, filter_image, card_image_of_injective _ he, card_image_of_injective _ he,
    card_product, card_univ, Nat.cast_mul]
  calc
    _ = ∑ _g ∈ tuples P.B t, p * (Fintype.card (Bundle u d t w D m X):ℝ) := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ g ∈ tuples P.B t, ((univ.filter (success P len a b V H J g)).card:ℝ) := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨hg₁,hg₂⟩ := mem_product.mp hg
      exact hf g (Fintype.mem_piFinset.mp hg₁) (mem_product.mp hg₂).1 (mem_product.mp hg₂).2
    _ = _ := by
      simp only [card_filter, Nat.cast_sum, sum_product, success]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr 2

end Six.PromoMass
end
end
