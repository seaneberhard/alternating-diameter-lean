import Six.PromoSplit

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
