import Six.PromoKernel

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
