import Structure.Budget

/-!
# A list of short conjugates distinguishes the preceding alphabet

With the same displacement constraint that shortens a single conjugator,
at most 16 log n tests suffice for all differences of letters in S.
We count their images before any new points are pinned.
-/
open Real Filter Equiv Finset Ten.Reload Ten.LocalBreak
open scoped Classical
noncomputable section
namespace ShortNormal
variable {n : ℕ} {x : A n} {D : Ten.Law.Gauge (A n)} {S : Set (A n)}
    {R B C : ℝ}

def detects (S : Set (A n)) (x : A n) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Break S (u⁻¹*v) x

theorem Safe.detector (safe : Safe D R) (letter : ∀ u ∈ S, D.dist u ≤ C)
    (pc : 0 ≤ C) (room : B+2*reach n*C ≤ R) (room' : 2*C ≤ R)
    (hx : D.dist x ≤ B)
    (can : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ g, Path S (reach n) g ∧ (u⁻¹*v)*signal x g ≠ signal x g*(u⁻¹*v)) :
    ∃ f : ℕ → A n, (∀ i, Path S (reach n) (f i)) ∧
      ∀ u ∈ S, ∀ v ∈ S, (∀ i < reach n, signal x (f i)*(u⁻¹*v) = u⁻¹*v*signal x (f i)) →
        u=v := by
  by_contra! e
  have run (j : ℕ) (hj : j ≤ reach n+1) : ∃ f Y : ℕ → A n,
      (∀ i, Path S (reach n) (f i)) ∧
      (∀ i < j, D.dist (Y i) ≤ R ∧ signal x (f i)*Y i ≠ Y i*signal x (f i)) ∧
      ∀ i l, i < l → l < j → signal x (f i)*Y l = Y l*signal x (f i) := by
    induction j with
    | zero => exact ⟨fun _ => 1,fun _ => 1,fun _ => Path.zero.mono (Nat.zero_le _),
        fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ j ih =>
      obtain ⟨f,Y,hf,hY,c⟩ := ih (by omega)
      obtain ⟨u,hu,v,hv,all,ne⟩ := e f hf
      obtain ⟨b,hb,test⟩ := can u hu v hv ne
      have short : D.dist (u⁻¹*v) ≤ R := by
        have t := D.triangle u⁻¹ v
        rw [D.rev] at t
        linarith only [t,letter u hu,letter v hv,room']
      refine ⟨Function.update f j b,Function.update Y j (u⁻¹*v),?_,?_,?_⟩
      · intro i
        by_cases q : i = j
        · subst i; simpa using hb
        simpa [q] using hf i
      · intro i hi
        by_cases q : i = j
        · subst i; simpa using And.intro short test.symm
        simpa [q] using hY i (by omega)
      intro i l il lj
      have a : i ≠ j := by omega
      by_cases q : l = j
      · subst l; simpa [a] using all i (by omega)
      simpa [q,a] using c i l il (by omega)
  obtain ⟨f,Y,hf,hY,cross⟩ := run _ le_rfl
  have no := safe.bound (fun i => signal x (f i)) Y cross
    (fun i hi => by
      obtain ⟨p,q⟩ := hY i hi
      exact ⟨by linarith only [signalBound D x (f i),(hf i).cost letter pc,hx,room],p,q⟩)
  omega

def signals (S : Set (A n)) (x : A n) : Finset (A n) :=
  univ.filter fun y => ∃ g, Path S (1+reach n) g ∧ signal x g = y

theorem Safe.count (safe : Safe D R) (letter : ∀ u ∈ S, D.dist u ≤ C)
    (pc : 0 ≤ C) (room : B+2*reach n*C ≤ R) (room' : 2*C ≤ R)
    (hx : D.dist x ≤ B)
    (can : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ g, Path S (reach n) g ∧ (u⁻¹*v)*signal x g ≠ signal x g*(u⁻¹*v)) :
    Fintype.card S ≤ (signals S x).card ^ reach n := by
  obtain ⟨f,hf,all⟩ := safe.detector letter pc room room' hx can
  let code (u : S) (i : Fin (reach n)) : signals S x :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,u.val*(f i),(Path.atom u.property).append (hf i),rfl⟩⟩
  have inj : Function.Injective code := by
    intro u v e
    apply Subtype.ext
    apply all u.val u.property v.val v.property
    intro i hi
    have c := congrArg Subtype.val (congrFun e ⟨i,hi⟩)
    change signal x (u.val*f i) = signal x (v.val*f i) at c
    have z := equivComm (signal x (f i)) u.val⁻¹ v.val⁻¹
    rw [inv_inv,inv_inv] at z
    apply z.mp
    simpa [signal,mul_assoc] using c
  have z := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at z

end ShortNormal
end

open Real Filter Equiv Finset Ten.Reload Ten.LocalBreak ShortNormal
open scoped Classical
noncomputable section
namespace Ten.Passage.Chain.Residual

theorem countSignals :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (A n) E} {ξ : E}, Basic ρ ξ →
      ∀ S : Set (A n), (∀ a ∈ S, a⁻¹ ∈ S) →
      (∀ a ∈ S, (ρ.gauge ξ).dist a ≤ (n:ℝ)^(1.055:ℝ)) →
      ∀ x, (ρ.gauge ξ).dist x ≤ (n:ℝ)^(1.092:ℝ) → detects S x →
      Fintype.card S ≤ (signals S x).card ^ reach n := by
  filter_upwards [logs,polylog (show (0:ℝ) < 0.037 by norm_num) 16 1,
    shiftPower (show (1.055:ℝ) < 1.092 by norm_num) 2,eventually_ge_atTop 1]
    with n allowed h up large
  intro E _ _ ρ ξ test S symm letter x hx can
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast large
  have np := zero_lt_one.trans_le hn
  obtain ⟨safe,short⟩ := allowed test
  refine safe.count letter (by positivity) ?_ ?_ hx ?_
  · rw [pow_one] at h
    have small : (reach n:ℝ) ≤ (n:ℝ)^(0.037:ℝ) :=
      (Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg hn))).trans h
    have b := mul_le_mul_of_nonneg_right small (rpow_nonneg np.le 1.055)
    rw [← rpow_add np,show (0.037:ℝ)+1.055=1.092 by norm_num] at b
    linarith only [b,rpow_nonneg np.le 1.092]
  · linarith only [up,rpow_nonneg np.le 1.092]
  · intro u hu v hv ne
    apply short S symm letter _ x _ hx (can u hu v hv ne)
    have t := (ρ.gauge ξ).triangle u⁻¹ v
    rw [Law.Gauge.rev] at t
    linarith only [t,letter _ hu,letter _ hv,up]

#print axioms countSignals
end Ten.Passage.Chain.Residual
end

