import Six.PromoRecovery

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
