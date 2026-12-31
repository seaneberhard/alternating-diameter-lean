import InsideGrowth.Depth

/-!
# A radius of n^0.14 suffices in the order test
-/
open Finset Equiv Real Filter JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace JoinScale
variable {L : ℝ} {n : ℕ}

theorem Far.radius_bound10 (s : Far L) (hn : 1 ≤ n) (e : L = log (n:ℝ)) :
    radius (w L) (R n) (depth10 L) ≤ (n:ℝ)^(0.138:ℝ) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have p : 0 < factor (w L) := by linarith only [factor_low s.batches]
  unfold radius R
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_rpow pn,log_rpow pn,← e]
  linarith only [mul_le_mul_of_nonneg_left s.factor_log
    (Nat.cast_nonneg (α:=ℝ) (depth10 L)),s.logs10.2,s.pos]

theorem eventual_price10 :
    ∀ᶠ n : ℕ in atTop, let L := log (n:ℝ)
      (TwoReadings.budget (t L) (N L):ℝ)*radius (w L) (R n) (depth10 L) ≤ (n:ℝ)^(0.14:ℝ) := by
  filter_upwards [eventually_far,eventually_ge_atTop 1,
    Ten.Reload.polylog (by norm_num : (0:ℝ) < 0.001) (10^16) 8] with n s hn cost
  dsimp only
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le p
  have pr : 0 ≤ radius (w (log (n:ℝ))) (R n) (depth10 (log (n:ℝ))) := by
    unfold radius R factor
    positivity
  refine (mul_le_mul (s.bill.trans cost) (s.radius_bound10 hn rfl) pr (by positivity)).trans ?_
  rw [← rpow_add pn]
  exact rpow_le_rpow_of_exponent_le p (by norm_num)

theorem parameters10 {n : ℕ} (s : Far (log (n:ℝ))) (hn : 1 ≤ n) :
    let L := log (n:ℝ)
    Parameters n (k L) (m L) (b L) (r L) (w L) (depth10 L) (t L) (R n) (A L) :=
  ⟨hn,by unfold R; positivity,s.batches,s.block,s.pos10,s.space,s.balance10⟩

universe u v

theorem assemble10 :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n → Offer f d n →
      ∃ x, d.dist x ≤ (n:ℝ)^(0.14:ℝ) ∧ n < orderOf x := by
  filter_upwards [eventually_far,eventually_ge_atTop 1,eventual_price10] with n s hn price
  intro G Ω _ _ _ f d degree offer
  obtain ⟨x,c,h⟩ := join_full (f:=f) (d:=d) degree (parameters10 s hn) rfl s.offer offer
  exact ⟨x,c.trans price,(s.order hn rfl).trans_le h⟩

theorem obstruction10 :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n →
      (∀ x, d.dist x ≤ (n:ℝ)^(0.14:ℝ) → orderOf x ≤ n) →
      ∃ P : Finset Ω, P.card < N (log (n:ℝ)) ∧
        ∀ Z, Disjoint P Z → Z.card=k (log (n:ℝ)) → ¬ Full f d (R n) P Z := by
  filter_upwards [assemble10.{u,v}] with n yes
  intro G Ω _ _ _ f d degree low
  by_contra! bad
  obtain ⟨x,c,h⟩ := yes f d degree bad
  exact h.not_ge (low _ c)

#print axioms assemble10
#print axioms obstruction10
end JoinScale
end
