import Six.PromoMass

/-!
Initial plan for the two narrow draws and the wide draws,
short-conjugates.tex, lines 3023–3028 and 3076. The shifts are genuine
powers of the peak permutation. The argument with wide draws will replace
the initial rank selection by the choice based on the wide outcomes.
-/

noncomputable section
namespace Six.CostTrialPlan
open CyclePredict PromoHistories

variable {n d D t w h m : ℕ} {u : Equiv.Perm (Fin n)}

/-- Restriction of each shift to the period-d letters. -/
private def shift (u : Equiv.Perm (Fin n)) (d D : ℕ) (i : Fin D) :
    Equiv.Perm (colour u d) :=
  Equiv.subtypeEquiv (u ^ i.val) (fun x => by
    have hp : x ∈ Function.periodicPts u := by
      rw [Function.injective_iff_periodicPts_eq_univ.mp u.injective]
      trivial
    rw [mem_colour, mem_colour, Equiv.Perm.coe_pow]
    unfold period
    rw [Function.minimalPeriod_apply_iterate hp])

variable [Nonempty (colour u d)] [NeZero n]

/-- The wide score is filled in by PromoKernel.actual after selection. -/
private def base {X : Type} (B : Finset (Equiv.Perm (Fin n))) (f : X ↪ colour u d)
    (D t w h m : ℕ) : Setup u d X D (2*h+t*w) t w h m :=
  let x : colour u d := Classical.arbitrary _
  { e := Function.Embedding.subtype (fun j => j ∈ colour u d)
    B := B
    N := n
    σ := fun i => u ^ i.val
    τ := shift u d D
    restrict := fun _ _ => rfl
    select := fun _ => f
    π := PromoSplit.layout t w h
    pad := fun _ => ((x,0),(x,0))
    wide := fun _ _ _ _ => 0 }

theorem plan (peak : Peak u d) (B : Finset (Equiv.Perm (Fin n))) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (P : Setup u d X D (2*h+t*w) t w h m),
      P.e = Function.Embedding.subtype (fun j => j ∈ colour u d) ∧
      P.B = B ∧ P.N = (n:ℝ) ∧ (∀ i, P.σ i = u ^ i.val) ∧
      (∀ i x, (P.τ i x).val = (u ^ i.val) x) ∧
      0.00001*(colour u d).card ≤ (Fintype.card X:ℝ) ∧
      ((t > 0 ∧ Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d) ∨
       (t = 0 ∧ Fintype.card X = (colour u d).card ∧
        ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x))) := by
  classical
  by_cases ht : t = 0
  · let P : Setup u d (colour u d) D (2*h+t*w) t w h m :=
      base B (Function.Embedding.refl _) D t w h m
    refine ⟨colour u d, inferInstance, inferInstance, P, rfl, rfl, rfl, fun _ => rfl,
      fun _ _ => rfl, ?_, Or.inr ⟨ht, Fintype.card_coe _, ?_⟩⟩
    · rw [Fintype.card_coe]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    · exact fun _ i x => ⟨P.τ i x, rfl⟩
  · let K := ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d
    have hd : 0 < (d:ℝ) := by exact_mod_cast peak.pos
    have hs : 0.00001 * (colour u d).card ≤ (K:ℝ) := by
      unfold K
      rw [Nat.cast_mul, ← div_le_iff₀ hd]
      exact Nat.le_ceil _
    have hf : 0 < (colour u d).card := Finset.card_pos.mpr peak.positive
    have hk : 0 < K := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hs)
    let _ : NeZero K := ⟨hk.ne'⟩
    have he : Fintype.card (Fin K) = K := Fintype.card_fin K
    obtain ⟨f, _, _⟩ := PromoSelector.choose_ranks peak.pos (le_refl (4*d))
      (shift u d (4*d)) (fun _ _ => rfl) he (fun _ => 0) (fun _ => le_rfl)
      (by norm_num : (0:ℝ) < 1) (by simp; positivity)
    refine ⟨Fin K, inferInstance, inferInstance, base B f D t w h m,
      rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, Or.inl ⟨Nat.pos_of_ne_zero ht, he⟩⟩
    rwa [he]

end Six.CostTrialPlan
