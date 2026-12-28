import Six.PromoTraining

/-! Independence of abandonment from the mask, paper.tex 1985, 2011,
3044 and 3076. Postcomposing all recorded outputs by T and precomposing
the recorded output maps by T⁻¹ leaves each normaliser and the wide charge
on each actual pair unchanged. -/

noncomputable section

namespace Six.PromoMask
open Finset PromoTraining PromoDecoder PromoWide PromoRecords PromoDiagonal

variable {α β X : Type*} {m t : ℕ} (T : Equiv.Perm β)

def letter : Equiv.Perm (Letter α β) := Equiv.prodCongr (Equiv.refl _) T
def two : Equiv.Perm (Round α β) := Equiv.prodCongr (letter T) (letter T)
abbrev history (s : History m α β) : History m α β := (s.1, two T ∘ s.2)

def mask (D : Decoder α β m t) : Decoder α β m t :=
  { D with
    Q₁ := D.Q₁ ∘ T.symm
    Q₂ := D.Q₂ ∘ T.symm
    p := D.p ∘ (letter T).symm
    pad := two T ∘ D.pad
    start := history T D.start }

theorem view_mask (pad r : Fin m → Round α β) (j : ℕ) :
    view (two T ∘ pad) j (two T ∘ r) = history T (view pad j r) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [Function.comp_apply, apply_ite (two T)]

theorem window_mask (pick : Round α β → Letter α β)
    (hp : ∀ z, pick (two T z) = letter T (pick z))
    (s : History m α β) (a : Letter α β) :
    window pick (history T s) (letter T a) = letter T ∘ window pick s a := by
  funext l
  simp only [window, history, Function.comp_apply]
  split <;> simp [hp]

variable [DecidableEq α] [DecidableEq β] [Fintype α]

theorem query_mask (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (hp : ∀ z, pick (two T z) = letter T (pick z))
    (σ : α → α) (Q : β → β) (s : History m α β) (a : Letter α β) :
    query e B N pick σ (Q ∘ T.symm) (history T s) (letter T a) = query e B N pick σ Q s a := by
  unfold query
  rw [window_mask T pick hp]
  simp [history, letter]

variable (D : Decoder α β m t)

omit [DecidableEq α] [DecidableEq β] [Fintype α] in
lemma wide_mask (a : Letter α β) : (mask T D).p (letter T a) = D.p a :=
  congrArg D.p ((letter T).symm_apply_apply a)

theorem weight_mask (a : ℕ) (s : History m α β) (x : Letter α β) :
    weight a (mask T D).p (mask T D).q₁ (mask T D).q₂ (history T s) (letter T x) =
      weight a D.p D.q₁ D.q₂ s x := by
  rw [weight, wide_mask]
  unfold Decoder.q₁ Decoder.q₂ weight
  dsimp only [mask]
  rw [query_mask T _ _ _ Prod.fst (fun _ => rfl),
    query_mask T _ _ _ Prod.snd (fun _ => rfl)]

variable [Fintype β]

theorem normalizer_mask (a : ℕ) (s : History m α β) :
    normalizer (weight a (mask T D).p (mask T D).q₁ (mask T D).q₂) (history T s) =
      normalizer (weight a D.p D.q₁ D.q₂) s := by
  rw [normalizer, ← Equiv.sum_comp (letter T)]
  exact sum_congr rfl fun x _ => weight_mask T D a s x

/-- The abandonment criterion can be applied to the auxiliary draw before
the mask is chosen, including if a = 0 or there are no wide tests. -/
theorem passes_mask (h k a : ℕ) (F b v J : ℝ) (r : Fin m → Round α β) :
    (mask T D).passes h k a F b v J (two T ∘ r) ↔ D.passes h k a F b v J r := by
  have hw (i : Fin m) :
      wideLoss a (mask T D).p (view (mask T D).pad i.val (two T ∘ r)) ((two T ∘ r) i) =
      wideLoss a D.p (view D.pad i.val r) (r i) := by
    unfold wideLoss
    rw [show ((two T ∘ r) i).1 = letter T (r i).1 from rfl,
        show ((two T ∘ r) i).2 = letter T (r i).2 from rfl, wide_mask, wide_mask]
  simp only [Decoder.passes, hw]
  simp only [show (mask T D).pad = two T ∘ D.pad from rfl,
    view_mask, normalizer_mask]

/-- The same auxiliary witness works for the transformed decoder and path,
with the map M replaced by T ∘ M. -/
theorem retained_mask [Fintype X] {h k a : ℕ} {len : h+k=m} {F b v K J : ℝ}
    {path : Fin k → Round α β} (hr : D.retained X len a F b v K J path) :
    (mask T D).retained X len a F b v K J (two T ∘ path) := by
  obtain ⟨f,M,g,g',x,hg,hg',hQ,hQ',hok,hok',hp,hs,he⟩ := hr
  refine ⟨f, T ∘ M, g, g', x, hg, hg', ?_, ?_, hok, hok', ?_, ?_, ?_⟩
  · intro y; simp [mask, hQ]
  · intro y; simp [mask, hQ']
  · exact (passes_mask T D h k a F b v J (paired f M x)).mpr hp
  · exact (view_mask T D.pad (paired f M x) h).trans (congrArg (history T) hs)
  · exact congrArg (fun y => two T ∘ y) he

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
theorem undo_mask (path : Fin k → Round α β) :
    two T.symm ∘ (two T ∘ path) = path := by
  funext i
  exact (two T).symm_apply_apply (path i)

end Six.PromoMask
