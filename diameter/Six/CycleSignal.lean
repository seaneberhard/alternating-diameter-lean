import Six.CycleMoments
import Improved.Hits

/-!
# A typical first mask

Paper.tex, lines 128–136. The directed moving arrows contribute close to np.
The diagonal contributes separately, from the m fixed letters that mostly land
in the eligible set.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleSecond Six.CycleProof Six.CycleConcentration
namespace Six.CycleSignal

variable {n m N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}

def targets (w σ : A n) (N : ℕ) := univ.filter fun y => (y,(σ⁻¹).val y) ∈ relation w N

def moving (w u : A n) (N : ℕ) (W : A n) :=
  matchesOn univ (relation w N) u.val 1 W

lemma small_ratio (sc : Scale n m) : (m:ℝ) / n ≤ 1/1000000000000000 := by
  have a := sc.room.power (x:=804/1000) (y:=1) (by norm_num)
  rw [Real.rpow_one] at a
  have c : 1000000000000000 ≤ log (n:ℝ)^10 :=
    (by linarith only [sc.room.long] : 1000000000000000 ≤ log (n:ℝ)).trans
      (le_self_pow₀ (by linarith only [sc.room.long]) (by decide : (10:ℕ) ≠ 0))
  rw [div_le_div_iff₀ sc.room.pos (by norm_num), one_mul,mul_comm]
  exact (mul_le_mul c sc.high (Nat.cast_nonneg _) (by have := sc.room.plus; positivity)).trans a

lemma mass_le (hn : Room n) (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) :
    ((relation w N).card:ℝ)/n ≤ m := by
  rw [div_le_iff₀ hn.pos,mul_comm]
  exact_mod_cast relation_le classes

private lemma lower_arith {X M a b : ℝ} (hp : 0 ≤ X) (hX : X ≤ M)
    (hl : 10^16 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1/1000000000000000)
    (hb : 0 ≤ b) (hb' : b ≤ 1/1000000000000000) :
    X - M/100000000000 ≤ (1-a)*(1-b)*(X-1) := by
  have up : (1-a)*(1-b) ≤ 1 := by
    exact (mul_le_mul (sub_le_self _ ha) (sub_le_self _ hb)
      (by linarith only [hb']) zero_le_one).trans (one_mul _).le
  have lo : 1-2/1000000000000000 ≤ (1-a)*(1-b) := by
    linarith only [ha',hb',mul_nonneg ha hb]
  linarith only [up, mul_le_mul_of_nonneg_right lo hp,hl,hX]

lemma moving_lower (sc : Scale n m) (law : Opening μ) (hu : (fixed u).card = m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) :
    ((relation w N).card:ℝ)/n - m/100000000000 ≤ μ.mean (fun W => ((moving w u N W).card:ℝ)) := by
  have hn := sc.room
  have np := hn.pos
  have cut : ((univ.filter fun y => u.val y ≠ (1 : Perm (Fin n)) y).card:ℝ) =
      (n:ℝ) - m := by
    have c := card_filter_add_card_filter_not (s := univ) (p := fun y => u.val y = y)
    have f : (univ.filter fun y => u.val y = y) = fixed u := by ext; simp
    rw [f,hu,card_univ,Fintype.card_fin] at c
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (Nat.add_comm _ _).trans c
  refine le_trans ?_ (CycleMoments.lower hn law univ (relation w N) u.val 1)
  rw [cut]
  refine (lower_arith (by positivity) (mass_le hn classes) (large_m sc)
    (by positivity) (small_error hn) (by positivity) (small_ratio sc)).trans_eq ?_
  field_simp

lemma moving_upper (hn : Room n) (law : Opening μ) (w u : A n) (N : ℕ) :
    μ.mean (fun W => ((moving w u N W).card:ℝ)^2) ≤
    3 * μ.mean (fun W => ((moving w u N W).card:ℝ)) +
      (1+1/100000000000) * (((relation w N).card:ℝ)/n)^2 := by
  refine (CycleMoments.upper hn law univ (relation w N) u.val 1).trans
    (add_le_add le_rfl ?_)
  rw [card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (falling hn (le_refl 4)) (sq_nonneg _)).trans_eq ?_
  have np := hn.pos
  field_simp

lemma moving_tail (sc : Scale n m) (law : Opening μ) (hu : (fixed u).card = m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) :
    μ.prob (fun W => ((moving w u N W).card:ℝ) <
      ((relation w N).card:ℝ)/n - m/10) ≤ 1/100000000 :=
  tail μ _ (by linarith only [large_m sc]) (by positivity) (mass_le sc.room classes)
    (fun _ _ => Nat.cast_nonneg _) (moving_lower sc law hu classes)
    (moving_upper sc.room law w u N)

lemma diagonal (sc : Scale n m) (law : Opening μ) (hu : (fixed u).card = m)
    (cov : Coverage w N m) :
    μ.prob (fun W => (fixed u).card ≤ 200 *
      (hits (fixed u) (eligible w (window n m) N)ᶜ 1 W).card) ≤ 1/100000000 := by
  have hn := sc.room
  have np := hn.pos
  have hp : 0 < ((fixed u).card:ℝ) := by rw [hu]; exact sc.mp
  let D := (eligible w (window n m) N)ᶜ
  have hd : 1000000000000*(D.card:ℝ) ≤ n := by
    unfold D
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ (eligible w (window n m) N))]
    linarith only [eligible_large hn cov]
  apply le_of_mul_le_mul_left _ (show 0 < ((fixed u).card:ℝ)/200 by positivity)
  refine (μ.markov (f:=fun W => ((hits (fixed u) D 1 W).card:ℝ)) (fun _ _ => by positivity)
    (fun W _ hg => ?_)).trans ((Spread.first_upper law (by have := hn.start_low; omega)
      (fixed u) D 1).trans ?_)
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hg
  rw [← mul_div_assoc,div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_left hd hp.le,
    mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn.one.le)
      (show (0:ℝ) ≤ (fixed u).card*D.card by positivity),
    mul_pos hp np]

lemma deposit (w u W : A n) (N T : ℕ) :
    (moving w u N W).card + (fixed u).card ≤
      (targets w (signal u W) N).card + (hits (fixed u) (eligible w T N)ᶜ 1 W).card := by
  let L := hits (fixed u) (eligible w T N)ᶜ 1 W
  let D := fixed u \ L
  let F := moving w u N W
  have dis : Disjoint F D := disjoint_left.mpr (fun _ h h' =>
    (mem_filter.mp h).2.1 (mem_fixed.mp (mem_sdiff.mp h').1))
  have sub : F.card + D.card ≤ (targets w (signal u W) N).card := by
    rw [← card_union_of_disjoint dis]
    apply card_le_card_of_injOn (W.val * u.val) _ (W.val * u.val).injective.injOn
    intro y hy
    have eq : ((signal u W)⁻¹).val ((W.val * u.val) y) = W.val y := by
      change (signal u W).val.symm _ = _
      rw [Equiv.symm_apply_eq]
      simp [signal,Perm.mul_apply]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [eq]
    rcases mem_union.mp hy with h|h
    · exact (mem_filter.mp h).2.2
    obtain ⟨hfix,hl⟩ := mem_sdiff.mp h
    have ok : W.val y ∈ eligible w T N := by
      by_contra bad
      exact hl (mem_filter.mpr ⟨hfix,mem_compl.mpr bad⟩)
    rw [Perm.mul_apply,mem_fixed.mp hfix,mem_relation]
    exact ⟨rfl,(mem_filter.mp ok).2.2⟩
  have h : (fixed u).card ≤ D.card + L.card := card_le_card_sdiff_add_card
  change F.card + _ ≤ _ + L.card
  omega

/-- The lower density estimate for the second column after fixing W. -/
theorem typical (sc : Scale n m) (law : Opening μ) (hu : (fixed u).card = m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) (cov : Coverage w N m) :
    μ.prob (fun W => ¬ (((relation w N).card:ℝ)/n + 3*m/4 ≤
      (targets w (signal u W) N).card)) ≤ 2/100000000 := by
  refine ((μ.split_le ?_).trans (add_le_add (moving_tail sc law hu classes)
    (diagonal sc law hu cov))).trans (by norm_num)
  intro W _ h
  by_contra! e
  have s : ((moving w u N W).card : ℝ) + (fixed u).card ≤
      (targets w (signal u W) N).card + (hits (fixed u) (eligible w (window n m) N)ᶜ 1 W).card :=
    by exact_mod_cast deposit w u W N (window n m)
  have low : 200*((hits (fixed u) (eligible w (window n m) N)ᶜ 1 W).card:ℝ) <
      (fixed u).card := by exact_mod_cast e.2
  rw [hu] at low s
  exact h (by linarith only [e.1,s,low,sc.mp])

end Six.CycleSignal
end
