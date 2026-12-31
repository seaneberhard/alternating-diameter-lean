import Formation.Step41

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CycleSharp.lean -/
/-!
# Accuracy for the walk reading

Paper.tex, lines 141–146, 170 and 2199–2207. The same estimates for
four disjoint arrows and the fixed-letter count are needed with smaller
errors in the walk. The first inequality is the version of chance in
Improved/Chance.lean with 10^9 in place of 10^4.
-/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250 Diameter250.Code
open Six.CycleInterval Six.CycleList Six.CycleSecond
namespace Six.CycleSharp
variable {n m : ℕ} {B C : Finset (A n)} {μ : Babai.Law B} {u w a c : A n} {x : Fin n}

private lemma chance {n q j t : ℕ} {ε a : ℝ} (hn : Room n) (he : ε ≤ 1) (hq : 0 < q) (hg : 200*q ≤ n)
    (ha : 0 < a) (hb : a*(11/4*(t:ℝ)*j) ≤ (q:ℝ)*(99/100*(n:ℝ))^2)
    (hl : 105/100*log (n:ℝ) ≤ q*log a) :
    (t.choose q:ℝ) * ((j:ℝ)^q*((1+ε)*(n.descFactorial (2*q):ℝ)⁻¹)) ≤
      1/(1000000000*(n:ℝ)) := by
  have np := hn.pos
  have hd : 0 < (n.descFactorial (2*q):ℝ) :=
    lt_of_lt_of_le (by positivity) (falling hg)
  have hp : (1+ε)*(1000000000*(n:ℝ)) ≤ a^q := by
    apply le_trans (b := 2000000000*(n:ℝ))
    · linarith only [mul_le_mul_of_nonneg_right he np.le]
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) np.ne',log_pow]
    linarith only [hl,hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2000000000)]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000000000*(n:ℝ)),
    ← mul_assoc _ (1+ε) ((n.descFactorial (2*q):ℝ)⁻¹),
    ← mul_assoc _ _ ((n.descFactorial (2*q):ℝ)⁻¹),
    mul_right_comm _ ((n.descFactorial (2*q):ℝ)⁻¹),← div_eq_mul_inv,div_le_iff₀ hd,one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^q by positivity)
  calc
    _ = ((1+ε)*(1000000000*(n:ℝ)))*(((q:ℝ)^q * t.choose q) * (j:ℝ)^q) := by ring
    _ ≤ a^q*((11/4*(t:ℝ))^q * (j:ℝ)^q) :=
      mul_le_mul hp (mul_le_mul_of_nonneg_right (short_choose q t) (by positivity))
        (by positivity) (by positivity)
    _ = (a*(11/4*(t:ℝ)*j))^q := by simp only [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb q
    _ ≤ (q:ℝ)^q * (n.descFactorial (2*q):ℝ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (falling hg) (by positivity)

lemma fixed_count (sc : Scale n m) (law : Opening μ) {T : Finset (Fin n)}
    (ht : T.card = window n m) (hu : (fixed u).card = m) (f : Perm (Fin n)) :
    μ.prob (fun W => ((hits T (fixed u) f W⁻¹).card:ℝ) ≤ CycleTrue.rate n m / 2) ≤ 1/100000000 := by
  have hn := sc.room
  have hp := CycleConcentration.large_rate sc
  have hk : 2 ≤ start n := by have := hn.start_low; omega
  have low := (Spread.inverse law).first_lower (by omega) T (fixed u) f
  have high := (Spread.inverse law).second_upper hk (by positivity) T (fixed u) f
  rw [ht,hu] at low high
  let z := CycleTrue.rate n m
  let g (W : A n) := ((hits T (fixed u) f W⁻¹).card:ℝ)
  have zp : 0 ≤ z := by linarith only [hp]
  change (1-(n:ℝ)⁻¹)*z ≤ μ.mean g at low
  have e := mul_le_mul_of_nonneg_right (CycleConcentration.small_error hn) zp
  have lo : z-z/100000000000 ≤ μ.mean g := by linarith only [low,e,zp]
  have hi : μ.mean (fun W => g W ^ 2) ≤ 3*μ.mean g + (1 + 1/100000000000)*z^2 := by
    have h := mul_le_mul_of_nonneg_left (CycleConcentration.falling hn (by decide : 2 ≤ 4))
      (sq_nonneg ((window n m:ℝ)*m))
    have d : ((window n m:ℝ) * m)^2 * ((1+1/100000000000)/(n:ℝ)^2) =
        (1+1/100000000000)*z^2 := by unfold z CycleTrue.rate; rw [div_pow]; ring
    rw [d] at h
    apply high.trans
    exact add_le_add (show (1+(n:ℝ)⁻¹)*z ≤ 3*μ.mean g by linarith only [e,low,zp]) h
  refine (μ.prob_mono ?_).trans (CycleConcentration.tail μ g (by linarith only [hp])
    zp le_rfl (fun _ _ => Nat.cast_nonneg _) lo hi)
  intro W _ h
  change g W ≤ z/2 at h
  change 10^16 ≤ z at hp
  linarith only [h,hp]

variable (sc : Scale n m)
include sc

lemma graph_chance
    (v : A n) :
    (↑((window n m).choose 4):ℝ) * ((↑(graph v).card:ℝ)^4 *
      ((1+(n:ℝ)⁻¹)*(n.descFactorial (2*4):ℝ)⁻¹)) ≤ 1/(1000000000*(n:ℝ)) := by
  have hn := sc.room
  have np := hn.pos
  have lp := hn.plus
  have mp := sc.mp
  have tp : 0 < (window n m:ℝ) :=
    (by positivity : 0 < (log (n:ℝ))^(2/3:ℝ) * n / m).trans_le (Nat.le_ceil _)
  have high := sc.high.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (804:ℝ)/1000 ≤ 895/1000))
  have logt := (log_le_log tp (Nat.cast_le.mpr sc.span_bound)).trans
    (time hn sc.root high true).1.small
  refine chance (q := 4) hn (inv_le_one_of_one_le₀ hn.one.le)
    (by decide) (by have := hn.size; omega) (by positivity : 0 < (n:ℝ)/window n m) ?_ ?_
  · rw [show (n:ℝ)/window n m*(11/4*window n m*(graph v).card) =
        11/4*n*(graph v).card by field_simp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (graph_le v)) np.le,
      sq_nonneg (n:ℝ)]
  rw [log_div np.ne' tp.ne']
  push_cast
  linarith only [logt,lp]


lemma four (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (v : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => ∃ U ⊆ T, U.card = 4 ∧ Uncrossed f g U ∧
      Babai.Alt.matched (fun W : A n => W⁻¹) f g (graph v) U W) ≤ 1/(1000000000*(n:ℝ)) := by
  classical
  let D := (T.powersetCard 4).filter (Uncrossed f g)
  have hc : (D.card:ℝ) ≤ ((window n m).choose 4:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard, ht])
  refine le_trans ?_ (graph_chance sc v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine μ.union_bound D (Babai.Alt.matched (fun W : A n => W⁻¹) f g (graph v)) ?_ ?_
  · rintro W _ ⟨U,hU,hc,hu,hm⟩
    exact ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hU,hc⟩,hu⟩,hm⟩
  intro U hU
  obtain ⟨hu,hg⟩ := mem_filter.mp hU
  exact (Spread.inverse law).matches (by positivity) (by have := sc.room.start_low; omega)
    (mem_powersetCard.mp hu).2 hg (graph v)

lemma graph_bound (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (v : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => 12 ≤ (matchesOn T (graph v) f g W⁻¹).card) ≤ 1/(1000000000*(n:ℝ)) := by
  refine le_trans (μ.prob_mono ?_) (four sc law ht v f g)
  intro W _ h
  obtain ⟨U,hU,hg,hm⟩ := matches_subset (q := 4) h
  exact ⟨U,(mem_powersetCard.mp hU).1,(mem_powersetCard.mp hU).2,hg,hm⟩


end Six.CycleSharp
end
end

section
/- Six/CycleMoments.lean -/
/-! The directed-edge moments from Sharper/EdgeFirst.lean and
Sharper/EdgeSecond.lean, with the opening law written out. The same estimates
apply at the shorter interval in paper.tex, lines 128–136. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm Diameter250
namespace Six.CycleMoments

variable {n : ℕ} {B : Finset (A n)} {μ : Babai.Law B}

private lemma pair_mem (μ : Babai.Law B) (z : A n → Fin n × Fin n)
    (D : Finset (Fin n × Fin n)) :
    μ.prob (fun V => z V ∈ D) = ∑ p ∈ D, μ.prob (fun V => z V = p) := by
  rw [← μ.mean_count D (fun p V => z V = p)]
  apply μ.congr
  intro V _
  rw [Finset.filter_eq]
  by_cases e : z V ∈ D <;> simp [e]

private lemma off_count (R : Finset (Fin n × Fin n)) :
    (R.card:ℝ) - n ≤ ((R.filter fun p => p.1 ≠ p.2).card:ℝ) := by
  have sub : (R.filter fun p => ¬ p.1 ≠ p.2) ⊆
      (univ : Finset (Fin n)).image (fun i => (i,i)) := by
    rintro ⟨a,b⟩ hab
    have e : a = b := not_not.mp (mem_filter.mp hab).2
    subst b
    exact mem_image_of_mem _ (mem_univ a)
  have cap := (card_le_card sub).trans card_image_le
  rw [card_univ,Fintype.card_fin] at cap
  have tot := card_filter_add_card_filter_not (s:=R) (fun p => p.1 ≠ p.2)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show R.card ≤ (R.filter fun p => p.1 ≠ p.2).card + n by omega)

lemma one_pair (hn : Room n) (law : Spread μ (fun g => g) (start n) (n:ℝ)⁻¹) (R : Finset (Fin n × Fin n))
    {x y : Fin n} (ne : x ≠ y) :
    (1-(n:ℝ)⁻¹)*(((R.card:ℝ) - n) / (n:ℝ)^2) ≤
      μ.prob (fun V => (V.val x, V.val y) ∈ R) := by
  let D := R.filter fun p => p.1 ≠ p.2
  have pos : 0 ≤ 1-(n:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn.one.le)
  have np : 0 < (n.descFactorial 2:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := hn.size; omega))
  have compare : ((n:ℝ)^2)⁻¹ ≤ (n.descFactorial 2:ℝ)⁻¹ := by
    apply inv_anti₀ np
    exact_mod_cast Nat.descFactorial_le_pow n 2
  have each (p : Fin n × Fin n) (hp : p ∈ D) :
      (1-(n:ℝ)⁻¹) * ((n:ℝ)^2)⁻¹ ≤ μ.prob (fun V => (V.val x,V.val y) = p) := by
    have h₂ : 2 ≤ start n := by have := hn.start_low; omega
    apply (mul_le_mul_of_nonneg_left compare pos).trans
    apply (Spread.lower law h₂ (pair x y ne) (pair p.1 p.2 (mem_filter.mp hp).2)).trans
    apply μ.prob_mono
    intro V _ h
    exact Prod.ext (pair_eq.mp h).1 (pair_eq.mp h).2
  apply le_trans _ (μ.prob_mono (P:=fun V => (V.val x,V.val y) ∈ D)
    (fun _ _ h => (mem_filter.mp h).1))
  rw [pair_mem μ (fun V => (V.val x,V.val y)) D]
  apply le_trans _ (sum_le_sum (s:=D) each)
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (off_count R) (sq_nonneg (n:ℝ))) pos).trans
  unfold D
  exact le_of_eq (by ring)

theorem lower (hn : Room n) (law : Spread μ (fun g => g) (start n) (n:ℝ)⁻¹) (T : Finset (Fin n))
    (R : Finset (Fin n × Fin n)) (f g : Equiv.Perm (Fin n)) :
    (1-(n:ℝ)⁻¹)*(((T.filter fun z => f z ≠ g z).card:ℝ) * ((R.card:ℝ) - n) / (n:ℝ)^2) ≤
      μ.mean (fun V => ((matchesOn T R f g V).card:ℝ)) := by
  let D := T.filter fun z => f z ≠ g z
  have e (V : A n) :
      matchesOn T R f g V = D.filter (fun z => (V.val (f z),V.val (g z)) ∈ R) := by
    ext z
    simp only [matchesOn, D, mem_filter, and_assoc]
  simp_rw [e]
  rw [μ.mean_count D (fun z V => (V.val (f z),V.val (g z)) ∈ R)]
  apply le_trans _ (sum_le_sum (s:=D) fun z hz =>
    one_pair hn law R (x:=f z) (y:=g z) (mem_filter.mp hz).2)
  rw [sum_const, nsmul_eq_mul]
  unfold D
  exact le_of_eq (by ring)


private lemma count (T : Finset (Fin n)) (P : Fin n → A n → Prop)
    [∀ x, DecidablePred fun i => P i x] (D : Fin n → Finset (Fin n))
    (hd : ∀ i, (D i).card ≤ 3) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, j ∉ D i → μ.prob (fun x => P i x ∧ P j x) ≤ r) :
    μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)^2) ≤
      3 * μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)) + T.card^2 * r := by
  classical
  have hb (i) (_hi : i ∈ T) :
      ∑ j ∈ T, μ.prob (fun x => P i x ∧ P j x) ≤ 3 * μ.prob (P i) + T.card*r := by
    have ht (j) (_hj : j ∈ T) :
        μ.prob (fun x => P i x ∧ P j x) ≤ (if j ∈ D i then μ.prob (P i) else 0) + r := by
      by_cases hj : j ∈ D i
      · rw [ite_eq_left hj]
        exact (μ.prob_mono (Q:=P i) (fun _ _ hq => hq.1)).trans (le_add_of_nonneg_right hr)
      rw [ite_eq_right hj,zero_add]
      exact h i j hj
    refine (sum_le_sum ht).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    have hc : ((T.filter fun j => j ∈ D i).card:ℝ) ≤ 3 := by
      exact_mod_cast (card_le_card (show (T.filter fun j => j ∈ D i) ⊆ D i from
        fun _ hj => (mem_filter.mp hj).2)).trans (hd i)
    exact add_le_add_left (mul_le_mul_of_nonneg_right hc (μ.prob_nonneg _)) _
  have hs : μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)^2) =
      ∑ i ∈ T, ∑ j ∈ T, μ.prob (fun x => P i x ∧ P j x) := by
    unfold Law.prob
    simp_rw [← μ.linear_sum]
    apply μ.congr
    intro x _
    simp only [bit_and,← Finset.mul_sum,← Finset.sum_mul,bit_sum,sq]
  rw [hs,μ.mean_count T P]
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,sq,mul_assoc]

theorem upper (hn : Room n) (law : Spread μ (fun g => g) (start n) (n:ℝ)⁻¹)
    (T : Finset (Fin n)) (R : Finset (Fin n × Fin n)) (f g : Perm (Fin n)) :
    μ.mean (fun V => ((matchesOn T R f g V).card:ℝ)^2) ≤
      3*μ.mean (fun V => ((matchesOn T R f g V).card:ℝ)) +
      ((T.card:ℝ)*R.card)^2*((1+(n:ℝ)⁻¹)*(n.descFactorial 4:ℝ)⁻¹) := by
  let D (i : Fin n) : Finset (Fin n) := {i,f.symm (g i),g.symm (f i)}
  have hd (i) : (D i).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  unfold matchesOn
  rw [mul_pow,mul_assoc ((T.card:ℝ)^2)]
  apply count T (fun i V => f i ≠ g i ∧ (V.val (f i),V.val (g i)) ∈ R) D hd (by positivity)
  intro i j hj
  have hij : i ≠ j := by
    intro he
    exact hj (mem_insert.mpr (.inl he.symm))
  have ha : f i ≠ g j := by
    intro he
    exact hj (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (g.eq_symm_apply.mpr he.symm))))
  have hb : f j ≠ g i := by
    intro he
    exact hj (mem_insert_of_mem (mem_insert.mpr (.inl (f.eq_symm_apply.mpr he))))
  by_cases h₁ : f i ≠ g i
  · by_cases h₂ : f j ≠ g j
    · have hu : Uncrossed f g {i,j} := by
        intro x hx y hy
        simp only [mem_insert,mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> assumption
      have hk : 2*2 ≤ start n := by have := hn.start_low; omega
      refine le_trans (μ.prob_mono ?_) (law.matches (by positivity) hk
        (show ({i,j} : Finset (Fin n)).card = 2 from card_pair hij) hu R)
      intro V _ hV x hx
      rcases mem_insert.mp hx with hx|hx
      · rw [hx]; exact hV.1.2
      rw [mem_singleton.mp hx]; exact hV.2.2
    refine le_trans (μ.prob_mono (Q:=fun _ => False) (fun _ _ hv => h₂ hv.2.1)) ?_
    simp only [Law.prob,bit_no (show ¬ False from fun h => h),Law.const]
    positivity
  refine le_trans (μ.prob_mono (Q:=fun _ => False) (fun _ _ hv => h₁ hv.1.1)) ?_
  simp only [Law.prob,bit_no (show ¬ False from fun h => h),Law.const]
  positivity

end Six.CycleMoments
end
end

section
/- Six/CycleSignal.lean -/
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
end

section
/- Six/CycleSample.lean -/
/-!
# Sampling the column belonging to a true row

Paper.tex, lines 132–136. The second mask is only queried at pairs and
triples. We count hits only on the event that the initial letter has a
suitable period, so that all the queried positions are distinct.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleSecond Six.CycleProof Six.CycleConcentration
namespace Six.CycleSample

variable {n m T N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}
  {U : A n → A n} {D : Finset (Fin n)} {z : Fin n}

lemma right_mul (law : Opening μ) (c : A n) :
    Spread μ (fun V => V*c) (start n) (n:ℝ)⁻¹ := by
  intro j hj a b
  exact law j hj (c • a) b

def step (w : A n) (i : ℕ) (x : Fin n) := (w^(i+1)).val x

def point (w : A n) (z : Fin n) (i : ℕ) (V : A n) :=
  (V⁻¹).val (step w i (V.val z))

lemma step_ne {x : Fin n} (h : T < period w x) {i : ℕ} (hi : i < T) : x ≠ step w i x := by
  intro he
  have e : (w^0).val x = (w^(i+1)).val x := by rw [pow_zero]; exact he
  have := (period_inj (period_pos w x) (show i+1 < period w x by omega)).mp e
  omega

def Row (w : A n) (T N : ℕ) (D : Finset (Fin n)) (z : Fin n) (i : ℕ) (V : A n) :=
  V.val z ∈ eligible w T N ∧ point w z i V ∈ D

private lemma mem_prob {α : Type*} [DecidableEq α] (μ : Babai.Law B)
    (f : A n → α) (I : Finset α) :
    μ.prob (fun V => f V ∈ I) = ∑ y ∈ I, μ.prob (fun V => f V = y) := by
  rw [← μ.mean_count I (fun y V => f V = y)]
  apply μ.congr
  intro V _
  rw [Finset.filter_eq]
  by_cases e : f V ∈ I <;> simp [e]

lemma lower (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (w : A n) (N : ℕ) (D : Finset (Fin n)) (z : Fin n) {i : ℕ} (hi : i < T) :
    (eligible w T N).card * ((D.erase z).card:ℝ) * ((1-(n:ℝ)⁻¹) * ((n:ℝ)^2)⁻¹) ≤
      μ.prob (fun V => Row w T N D z i (U V)) := by
  let I := eligible w T N ×ˢ D.erase z
  let f (V : A n) := ((U V).val z,point w z i (U V))
  have hk : 2 ≤ start n := by have := hn.start_low; omega
  have pos : 0 ≤ 1-(n:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn.one.le)
  have np : 0 < (n.descFactorial 2:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := hn.size; omega))
  have den : ((n:ℝ)^2)⁻¹ ≤ (n.descFactorial 2:ℝ)⁻¹ :=
    inv_anti₀ np (by exact_mod_cast Nat.descFactorial_le_pow n 2)
  have each (p : Fin n × Fin n) (hp : p ∈ I) :
      (1-(n:ℝ)⁻¹) * ((n:ℝ)^2)⁻¹ ≤ μ.prob (fun V => f V = p) := by
    obtain ⟨h,h'⟩ := mem_product.mp hp
    have a := step_ne (mem_filter.mp h).2.1 hi
    have b := (mem_erase.mp h').1.symm
    refine (mul_le_mul_of_nonneg_left den pos).trans ((Spread.lower law hk (pair z p.2 b)
      (pair p.1 (step w i p.1) a)).trans (μ.prob_mono ?_))
    intro V _ he
    obtain ⟨h₁,h₂⟩ := pair_eq.mp he
    refine Prod.ext h₁ ?_
    change (U V).val.symm (step w i ((U V).val z)) = p.2
    rw [h₁,Equiv.symm_apply_eq]
    exact h₂.symm
  refine le_trans ?_ (μ.prob_mono (P := fun V => f V ∈ I) (fun _ _ h =>
    ⟨(mem_product.mp h).1, (mem_erase.mp (mem_product.mp h).2).2⟩))
  rw [mem_prob μ f I]
  refine le_trans ?_ (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul,show I.card = _ from card_product _ _, Nat.cast_mul]

lemma upper (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (w : A n) (N : ℕ) (D : Finset (Fin n)) (z : Fin n) {i j : ℕ}
    (hi : i < T) (hj : j < T) (ne : i ≠ j) :
    μ.prob (fun V => Row w T N D z i (U V) ∧ Row w T N D z j (U V)) ≤
      ((1+1/100000000000) * ((D.card:ℝ)/n)^2) := by
  let I := eligible w T N ×ˢ D ×ˢ D
  let f (V : A n) := ((U V).val z,point w z i (U V),point w z j (U V))
  have hk : 3 ≤ start n := by have := hn.start_low; omega
  have each (p : Fin n × Fin n × Fin n) (hp : p ∈ I) :
      μ.prob (fun V => f V = p) ≤ (1+1/100000000000)/(n:ℝ)^3 := by
    have h := (mem_filter.mp (mem_product.mp hp).1).2.1
    have a := step_ne h hi
    have b := step_ne h hj
    have d : step w i p.1 ≠ step w j p.1 := by
      intro he
      have := (period_inj (show i+1 < period w p.1 by omega)
        (show j+1 < period w p.1 by omega)).mp he
      omega
    have eq (V) (he : f V = p) : (U V).val z = p.1 ∧
        (U V).val p.2.1 = step w i p.1 ∧ (U V).val p.2.2 = step w j p.1 := by
      rw [←he]
      simp [f,point]
    by_cases e : ∃ V, f V = p
    · obtain ⟨V,hV⟩ := e
      obtain ⟨h₁,h₂,h₃⟩ := eq V hV
      have a' : z ≠ p.2.1 := by intro h'; rw [h',h₂] at h₁; exact a h₁.symm
      have b' : z ≠ p.2.2 := by intro h'; rw [h',h₃] at h₁; exact b h₁.symm
      have d' : p.2.1 ≠ p.2.2 := by intro h'; rw [h',h₃] at h₂; exact d h₂.symm
      exact (μ.prob_mono (fun V _ he => triple_eq.mpr (eq V he))).trans
        ((Spread.upper law hk (triple _ _ _ a' b' d') (triple _ _ _ a b d)).trans
          (falling hn (by decide)))
    apply μ.cap
    intro V _
    rw [bit_no (fun he => e ⟨V,he⟩)]
    positivity
  apply (μ.prob_mono (Q:=fun V => f V ∈ I)
    (fun V _ h => mem_product.mpr ⟨h.1.1,mem_product.mpr ⟨h.1.2,h.2.2⟩⟩)).trans
  rw [mem_prob μ f I]
  refine (sum_le_sum each).trans ?_
  simp only [sum_const,nsmul_eq_mul,I,card_product,Nat.cast_mul]
  have bound : ((eligible w T N).card:ℝ) ≤ n := by
    exact_mod_cast (show (eligible w T N).card ≤ n by simpa using card_le_univ (eligible w T N))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (by positivity))
    (by positivity)).trans_eq ?_
  have np := hn.pos
  field_simp

end Six.CycleSample
end
end

section
/- Six/CycleMean.lean -/
/-!
# The one-row frequency bound

Paper.tex, lines 132–139. Both moments are expressed at the actual
density of the target set for the second mask.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleSecond Six.CycleProof Six.CycleConcentration
  Six.CycleSample Six.CycleSignal
namespace Six.CycleMean

variable {n m T N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}
  {U : A n → A n} {D : Finset (Fin n)} {z : Fin n}

def samples (w : A n) (T N : ℕ) (D : Finset (Fin n)) (z : Fin n) (V : A n) : Finset ℕ := by
  classical
  exact (range T).filter (fun i => Row w T N D z i V)

lemma sample_lower (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (cov : Coverage w N m) (hD : (10:ℝ)^14 ≤ D.card) (z : Fin n) :
    (window n m:ℝ)*D.card/n - ((window n m:ℝ)*D.card/n)/100000000000 ≤
      μ.mean (fun V => ((samples w (window n m) N D z (U V)).card:ℝ)) := by
  classical
  unfold samples
  rw [μ.mean_count (range (window n m)) (fun i V => Row w (window n m) N D z i (U V))]
  refine le_trans ?_ (sum_le_sum (s := range (window n m)) (fun i hi =>
    CycleSample.lower hn law w N D z (mem_range.mp hi)))
  rw [sum_const,nsmul_eq_mul,card_range]
  let b : ℝ := 1 - 1/1000000000000
  have nonneg : 0 ≤ b := by norm_num [b]
  have erase : b * D.card ≤ ((D.erase z).card:ℝ) := by
    have h : (D.card:ℝ) ≤ (D.erase z).card + 1 := by
      exact_mod_cast (show D.card ≤ (D.erase z).card + 1 by rw [card_erase_eq_ite]; split <;> omega)
    dsimp [b]
    linarith only [h,hD]
  have err : b ≤ 1-(n:ℝ)⁻¹ := sub_le_sub_left ((small_error hn).trans (by norm_num : (1:ℝ)/1000000000000000 ≤ 1/1000000000000)) _
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (eligible_large hn cov) erase (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right err (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹))
      (by positivity) (by positivity)) (show 0 ≤ (window n m:ℝ) by positivity)
  refine le_trans ?_ bound
  have np := hn.pos
  calc
    _ = (1-1/100000000000) * ((window n m:ℝ)*D.card/n) := by ring
    _ ≤ b^3 * ((window n m:ℝ)*D.card/n) :=
      mul_le_mul_of_nonneg_right (by norm_num [b]) (by positivity)
    _ = _ := by change _ = _ * ((b*n * _) * _); field_simp

lemma sample_upper (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (w : A n) (N T : ℕ) (D : Finset (Fin n)) (z : Fin n) :
    μ.mean (fun V => ((samples w T N D z (U V)).card:ℝ)^2) ≤
      3 * μ.mean (fun V => ((samples w T N D z (U V)).card:ℝ)) +
        (1+1/100000000000)*((T:ℝ)*D.card/n)^2 := by
  classical
  have nonneg : 0 ≤ μ.mean (fun V => ((samples w T N D z (U V)).card:ℝ)) :=
    (μ.const 0).symm.le.trans (μ.mono (fun _ _ => Nat.cast_nonneg _))
  unfold samples at *
  refine (μ.second_count (range T) (fun i V => Row w T N D z i (U V))
    (by positivity : 0 ≤ (1+1/100000000000) * ((D.card:ℝ)/n)^2)
    (fun i hi j hj h => CycleSample.upper hn law w N D z (mem_range.mp hi)
      (mem_range.mp hj) h)).trans (add_le_add ?_ ?_)
  · exact le_mul_of_one_le_left nonneg (by norm_num)
  rw [card_range]
  exact le_of_eq (by ring)

theorem deviation (sc : Scale n m) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (cov : Coverage w N m) (hd : 3*(m:ℝ)/4 ≤ D.card) (z : Fin n) :
    μ.prob (fun V => ((samples w (window n m) N D z (U V)).card:ℝ) <
      (window n m:ℝ)*D.card/n - ((window n m:ℝ)*D.card/n)/10) ≤ 1/100000000 := by
  have hD : (10:ℝ)^14 ≤ D.card := by linarith only [hd,large_m sc]
  have big : (10:ℝ)^13 ≤ (window n m:ℝ)*D.card/n := by
    have hr := large_rate sc
    unfold CycleTrue.rate at hr
    rw [le_div_iff₀ sc.room.pos] at hr ⊢
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (window n m)),hr,sc.room.pos]
  exact tail μ _ big (by positivity) le_rfl (fun _ _ => Nat.cast_nonneg _)
    (sample_lower sc.room law cov hD z) (sample_upper sc.room law w N _ D z)

end Six.CycleMean
end
end

section
/- Six/CycleSingle.lean -/
/-!
# The true image in the reading test

Paper.tex, lines 128–139. The first mask gives an excess of at least 3m/4
in the number of possible targets. A loss of one tenth in the second
sampling still leaves an excess of half the signal.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleSecond Six.CycleProof Six.CycleConcentration
  Six.CycleSample Six.CycleSignal Six.CycleMean Six.CycleTrue
namespace Six.CycleSingle

variable {n m T N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}
  {D : Finset (Fin n)} {z : Fin n}

lemma hit_subset (w U σ : A n) (T N : ℕ) (z : Fin n) :
    samples w T N (targets w σ N) z U ⊆
      CycleRead.hits w.val N T U.val (U*σ).val (U.val z) (U.val z) := by
  classical
  intro i hi
  obtain ⟨h,_,r⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨h,?_⟩
  have e := (mem_filter.mp (mem_filter.mp r).2).2
  rw [Subgroup.coe_mul,mul_inv_rev,Perm.mul_apply]
  exact e

lemma high (sc : Scale n m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (hd : ((relation w N).card:ℝ)/n + 3*m/4 ≤ D.card) :
    (window n m:ℝ) * density w N + CycleTrue.rate n m / 2 ≤
      (window n m:ℝ)*D.card/n - ((window n m:ℝ)*D.card/n)/10 := by
  have hp := mass_le sc.room classes
  change (window n m:ℝ) * ((relation w N).card / (n:ℝ)^2) + ((window n m:ℝ)*m/n) / 2 ≤ _
  rw [show (window n m:ℝ) * ((relation w N).card / (n:ℝ)^2) =
    (window n m:ℝ)/n * ((relation w N).card/n) by ring]
  have q : 0 ≤ (window n m:ℝ)/n := by positivity
  have j : ((relation w N).card:ℝ)/n + m/2 ≤ D.card - (D.card:ℝ)/10 :=
    by linarith only [hp,hd,sc.mp]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left j q).trans_eq ?_) <;> ring

lemma low_event (sc : Scale n m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c V σ : A n) (z : Fin n)
    (hd : ((relation w N).card:ℝ)/n + 3*m/4 ≤ (targets w σ N).card)
    (fail : ¬ Good w c σ N (window n m) (thresholdScore w N m) z V) :
    ((samples w (window n m) N (targets w σ N) z (V*c)).card:ℝ) <
      (window n m:ℝ)*(targets w σ N).card/n -
        ((window n m:ℝ)*(targets w σ N).card/n)/10 := by
  classical
  by_contra! h
  let F := samples w (window n m) N (targets w σ N) z (V*c)
  have he := (high sc classes hd).trans h
  have pos : (0:ℝ) < F.card := by
    have den : 0 ≤ (window n m:ℝ) * density w N := by unfold density; positivity
    exact lt_of_lt_of_le (by linarith only [den,large_rate sc]) he
  have enough : thresholdScore w N m ≤ F.card := Nat.ceil_le.mpr he
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have a : (V*c).val z ∈ eligible w (window n m) N := (mem_filter.mp hi).2.1
  exact fail ⟨(mem_filter.mp a).2.1,(mem_filter.mp a).2.2,
    enough.trans (card_le_card (hit_subset w (V*c) σ _ _ z))⟩

theorem strong (sc : Scale n m) (law : Opening μ)
    (cov : Coverage w N m) (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c : A n) (hu : (fixed u).card = m) :
    ∃ Q : A n → Prop, μ.prob (fun W => ¬ Q W) ≤ 2/100000000 ∧
      ∀ W, Q W → ∀ z, μ.prob (fun V =>
        ¬ Good w c (signal u W) N (window n m) (thresholdScore w N m) z V) ≤ 1/100000000 := by
  refine ⟨_,typical sc law hu classes cov,?_⟩
  intro W hw z
  have hd : 3*(m:ℝ)/4 ≤ (targets w (signal u W) N).card :=
    (le_add_of_nonneg_left (by positivity)).trans hw
  exact (μ.prob_mono (fun V _ h => low_event sc classes c V _ z hw h)).trans
    (CycleMean.deviation sc (right_mul law c) cov hd z)

theorem single (sc : Scale n m) (law : Opening μ)
    (cov : Coverage w N m) (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c : A n) (hu : (fixed u).card = m) (x : Fin n) :
    Single μ w c u N (window n m) (thresholdScore w N m) x := by
  obtain ⟨Q,hQ,e⟩ := strong sc law cov classes c hu
  exact ⟨Q,hQ.trans (by norm_num),fun W _ h z _ _ => (e W h z).trans (by norm_num)⟩

/-- This is the outstanding upper tail for h simultaneous false readings. -/
def JointEstimates (n : ℕ) : Prop :=
  ∀ {B : Finset (A n)} {μ : Babai.Law B}, Opening μ →
    ∀ {m N : ℕ}, Scale n m → ∀ w : A n, Coverage w N m →
      (∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) →
      ∀ c d : A n, c*w = w*c → d*w = w*d →
        ∀ x, window n m < period w x → period w x ≤ N → d.val x ≠ c.val x →
          CycleWrong.Joint μ w c d N (window n m) (quota n m) (thresholdScore w N m) x

theorem score_of_joint (h : JointEstimates n) : ScoreEstimates n := by
  intro B μ law m N sc w cov classes
  exact ⟨fun c _ _ hu x _ _ => single sc law cov classes c hu x,
    h law sc w cov classes⟩

end Six.CycleSingle
end
end

section
/- Six/CycleSharpTrue.lean -/
/-! The true first image at the accuracy for paper.tex, lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleTrue Six.CycleWrong
  Six.CycleProof
namespace Six.CycleSharpTrue

variable {n m N : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c : A n} {x : Fin n}

lemma rare (sc : Scale n m) :
    CycleTrue.rate n m ^ 2 * (2*(m:ℝ)/n) ≤ 1/100000000 := by
  have hn := sc.room
  have np := hn.pos
  have lp := hn.plus
  have l8 : 16200000000 ≤ log (n:ℝ)^8 :=
    (by linarith only [hn.long] : 16200000000 ≤ log (n:ℝ)).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (8:ℕ) ≠ 0))
  have k : 200000000 * CycleTrue.rate n m ^ 2 ≤ log (n:ℝ)^10 := by
    have hp : 0 ≤ CycleTrue.rate n m := by unfold CycleTrue.rate; positivity
    rw [show (10:ℕ) = 8+2 by decide,pow_add]
    linarith only [pow_le_pow_left₀ hp (rate_upper sc) 2,
      mul_le_mul_of_nonneg_right l8 (sq_nonneg (log (n:ℝ)))]
  have e := hn.power (x := 804/1000) (y := 1) (by norm_num)
  rw [rpow_one] at e
  rw [← mul_div_assoc, div_le_div_iff₀ np (by norm_num)]
  linarith only [(mul_le_mul k sc.high (Nat.cast_nonneg _) (by positivity)).trans e]

lemma collision (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c : A n) {F : Finset (Fin n)} (hF : (F.card:ℝ) ≤ CycleTrue.rate n m) :
    μ.prob (Collision w c N F) ≤ 1/100000000 := by
  let Q (p : Fin n × Fin n) (V : A n) := p.1 ≠ p.2 ∧
    Clash w N (V.val (c.val p.1)) (V.val (c.val p.2))
  have bound (p : Fin n × Fin n) (_ : p ∈ F ×ˢ F) : μ.prob (Q p) ≤ 2*(m:ℝ)/n := by
    by_cases he : p.1 = p.2
    · apply μ.cap
      intro V _
      rw [bit_no (fun h => h.1 he)]
      positivity
    exact (μ.prob_mono (fun _ _ h => h.2)).trans
      (clash sc.room law classes (c.val.injective.ne he))
  refine (μ.union_bound (F ×ˢ F) Q ?_ bound).trans ?_
  · rintro _ _ ⟨y,hy,z,hz,h⟩
    exact ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,h⟩
  rw [card_product,Nat.cast_mul,←sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hF 2)
    (by positivity)).trans (rare sc)

lemma markov_rows {F : Finset (Fin n)} (pos : 0 < F.card) (P : Fin n → A n → Prop)
    (bad : ∀ z ∈ F, μ.prob (P z) ≤ 1/100000000) [∀ V, DecidablePred (fun z => P z V)] :
    μ.prob (fun V => F.card ≤ 4 * (F.filter fun z => P z V).card) ≤ 4/100000000 := by
  have fp : (0:ℝ) < F.card := Nat.cast_pos.mpr pos
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < F.card / 4 by positivity)
  refine (μ.markov (f := fun V => ((F.filter fun z => P z V).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) ?_).trans ?_
  · intro V _ hv
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hv
  rw [μ.mean_count F P]
  exact (sum_le_sum bad).trans (by rw [sum_const,nsmul_eq_mul]; ring_nf; exact le_rfl)

theorem true_bound (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (hu : (fixed u).card = m) (cov : Coverage w N m) :
    (μ.independent μ).prob (fun p =>
      ¬ pass C w a c u N (window n m) (quota n m) (thresholdScore w N m) x (c.val x) p) ≤ 8/100000000 := by
  classical
  let score := thresholdScore w N m
  obtain ⟨Q,hq,single⟩ := CycleSingle.strong sc law cov classes c hu
  let T := Babai.Alt.segment w x (window n m)
  have ht : T.card = window n m := segment_card hx
  let K (W : A n) := hits T (fixed u) 1 W⁻¹
  let h := quota n m
  let low (W : A n) := (K W).card < 4*h+16
  have hlo : μ.prob low ≤ 1/100000000 := by
    refine le_trans (μ.prob_mono ?_) (CycleSharp.fixed_count sc law ht hu 1)
    intro W _ hw
    exact (Nat.cast_le.mpr (le_of_lt hw)).trans (enough sc)
  have hw : μ.prob (fun W => ¬ Q W ∨ low W) ≤ 2/100000000 + 1/100000000 :=
    (μ.split_le (fun _ _ e => e)).trans (add_le_add hq hlo)
  rw [show (8:ℝ)/100000000 = (2/100000000 + 1/100000000) + (4/100000000 + 1/100000000) by norm_num]
  refine μ.conditional μ (by norm_num) hw ?_
  intro W hW high
  obtain ⟨hq,hk⟩ := not_or.mp high
  obtain ⟨F,hF,card⟩ := exists_subset_card_eq (show 4*h+16 ≤ (K W).card from not_lt.mp hk)
  have sub : F ⊆ T := hF.trans (filter_subset _ _)
  have fix (z) (hz : z ∈ F) : (signal u W).val z = z :=
    signal_fixed.mpr (mem_filter.mp (hF hz)).2
  let P (z : Fin n) (V : A n) := ¬ Good w c (signal u W) N (window n m) score z V
  have bad (z) (hz : z ∈ F) : μ.prob (P z) ≤ 1/100000000 :=
    single W (not_not.mp hq) z
  have hf : (F.card : ℝ) ≤ CycleTrue.rate n m := by
    rw [card]
    exact (enough sc).trans (by have h' : 10000 ≤ CycleTrue.rate n m := sc.expectation; linarith)
  refine (μ.split_le ?_).trans (add_le_add (markov_rows (by omega) P bad)
    (collision sc law classes c hf))
  intro V _ fail
  by_contra! e
  let E := F.filter fun z => ¬ P z V
  have count := card_filter_add_card_filter_not (s := F) (p := fun z => P z V)
  have big : 3*h+12 ≤ E.card := by unfold E; omega
  exact fail (good_pass comm ha hc sub fix (filter_subset _ _) big
    (fun z hz => not_not.mp (mem_filter.mp hz).2) e.2)

end Six.CycleSharpTrue
end
end

section
/- Six/CycleGreedy.lean -/
/-!
# Counting ordered choices of disjoint hits

Paper.tex, lines 145–165. One can count ordered choices directly. Each
earlier edge forbids at most four choices, since both shifted paths are
injective. This avoids the cost of choosing colours and dividing by
factorials.
-/

noncomputable section
open Finset Babai Babai.Alt
open Six.CycleSample
namespace Six.CycleGreedy

variable {α : Type*} [DecidableEq α] {T j H : ℕ}

lemma avoid (f : Fin T → Bool → α) (hf : ∀ s, Function.Injective (fun i => f i s))
    (P : Finset (Fin T)) (R : Finset α) :
    P.card ≤ (P.filter (fun i => ∀ s, f i s ∉ R)).card + 2*R.card := by
  let A (s : Bool) := P.filter fun i => f i s ∈ R
  have h (s : Bool) : (A s).card ≤ R.card :=
    card_le_card_of_injOn (fun i => f i s) (fun _ hi => (mem_filter.mp hi).2) (hf s).injOn
  have sub : P.filter (fun i => ¬ ∀ s, f i s ∉ R) ⊆ A true ∪ A false := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_filter.mp hi
    push Not at h'
    obtain ⟨s,hs⟩ := h'
    cases s
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hs⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hs⟩)
  have m := (card_le_card sub).trans (card_union_le _ _)
  have := card_filter_add_card_filter_not (s := P) (p := fun i => ∀ s, f i s ∉ R)
  have := h true
  have := h false
  omega

lemma pack (f : Fin T → Bool → α) (hf : ∀ s, Function.Injective (fun i => f i s))
    (hs : ∀ i, Function.Injective (f i)) (P : Finset (Fin T))
    (R : Finset α) (bound : H + 4*j + 2*R.card ≤ P.card) :
    ∃ F : (Fin j → Fin H) ↪ (Fin j → Fin T), ∀ x,
      (∀ i, F x i ∈ P) ∧ (∀ i s, f (F x i) s ∉ R) ∧
        Function.Injective (fun p : Fin j × Bool => f (F x p.1) p.2) := by
  induction j generalizing R with
  | zero =>
    exact ⟨⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩,
      fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun p => Fin.elim0 p.1⟩⟩
  | succ j ih =>
    let D := P.filter (fun i => ∀ s, f i s ∉ R)
    have hd : H ≤ D.card := by have := avoid f hf P R; unfold D; omega
    let g := (Fin.castLEEmb hd).trans D.equivFin.symm.toEmbedding
    let K (a : Fin H) := R ∪ univ.image (f (g a).val)
    have hk (a) : (K a).card ≤ R.card + 2 :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans
        (by simp : (univ : Finset Bool).card ≤ 2)) _)
    choose F hF using fun a => ih (K a) (by have := hk a; omega)
    let G (x : Fin (j+1) → Fin H) : Fin (j+1) → Fin T :=
      Fin.cons (g (x 0)).val (F (x 0) (fun i => x i.succ))
    have inj : Function.Injective G := by
      intro x y he
      have e : x 0 = y 0 := g.injective (Subtype.ext (by simpa [G] using congrFun he 0))
      have e' : (fun i : Fin j => x i.succ) = fun i => y i.succ := by
        apply (F (y 0)).injective
        funext i
        simpa [G,e] using congrFun he i.succ
      funext i
      cases i using Fin.cases
      · exact e
      exact congrFun e' _
    refine ⟨⟨G,inj⟩,?_⟩
    intro x
    let a := x 0
    let y := fun i : Fin j => x i.succ
    have e := mem_filter.mp (g a).property
    obtain ⟨hp,hr,hf'⟩ := hF a y
    have diff (i : Fin j) (s t : Bool) : f (F a y i) s ≠ f (g a).val t :=
      fun e => hr i s (mem_union_right _ (mem_image.mpr ⟨t,mem_univ _,e.symm⟩))
    change (∀ i, G x i ∈ P) ∧ (∀ i s, f (G x i) s ∉ R) ∧
      Function.Injective (fun p : Fin (j+1) × Bool => f (G x p.1) p.2)
    refine ⟨?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact e.1
      | succ i => exact hp i
    · intro i s
      cases i using Fin.cases with
      | zero => exact e.2 s
      | succ i => exact fun h => hr i s (mem_union_left _ h)
    rintro ⟨i,s⟩ ⟨k,t⟩ h
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact Prod.ext rfl (hs _ h)
      | succ k => exact (diff k t s h.symm).elim
    | succ i =>
      cases k using Fin.cases with
      | zero => exact (diff i s t h).elim
      | succ k =>
        have eq : (i,s) = (k,t) := hf' h
        cases eq
        rfl

end Six.CycleGreedy
end
end

section
/- Six/CyclePositions.lean -/
/-!
# Labels for the joint score moment

Paper.tex, lines 145–165. Slot none encodes the two initial images of a
row. Each other slot encodes both ends of a shifted hit.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleSample Six.CycleGreedy Six.CycleConcentration
namespace Six.CyclePositions

variable {n h j T N H : ℕ} {w : A n} {a b : Fin n}

def pick (p : Fin n × Fin n) (s : Bool) := if s then p.1 else p.2

def position (w : A n) (p : Fin n × Fin n) (t : Fin j → Fin T) :
    Option (Fin j) × Bool → Fin n
  | (none,s) => pick p s
  | (some k,s) => step w (t k) (pick p s)

def legal (w : A n) (p : Fin n × Fin n) (U Z : A n) (N : ℕ) (t : Fin j → Fin T) :=
  Function.Injective (position w p t) ∧
    ∀ k, (t k).val ∈ CycleRead.hits w.val N T U.val Z.val p.1 p.2

lemma rows (U Z : A n) (ha : T < period w a) (hb : T < period w b) (ne : a ≠ b)
    (bound : H + 4*j + 4 ≤ (CycleRead.hits w.val N T U.val Z.val a b).card) :
    ∃ F : (Fin j → Fin H) ↪ (Fin j → Fin T), ∀ x, legal w (a,b) U Z N (F x) := by
  classical
  let E := CycleRead.hits w.val N T U.val Z.val a b
  have sub (i) (hi : i ∈ E) : i < T := mem_range.mp (mem_filter.mp hi).1
  let f (i : Fin T) (s : Bool) := step w i (pick (a,b) s)
  have hp (s : Bool) : T < period w (pick (a,b) s) := by
    cases s
    · exact hb
    exact ha
  have hf (s : Bool) : Function.Injective (fun i => f i s) := by
    intro i l he
    exact Fin.ext (Nat.succ.inj ((period_inj ((show i.val+1 ≤ T from i.isLt).trans_lt (hp s))
      ((show l.val+1 ≤ T from l.isLt).trans_lt (hp s))).mp he))
  have hi : Function.Injective (pick (a,b)) := by
    intro s t e
    cases s <;> cases t <;> simp_all only [pick,Bool.false_eq_true,↓reduceIte,ne.symm]
  have hs (i : Fin T) : Function.Injective (f i) := (w^(i.val+1)).val.injective.comp hi
  let R : Finset (Fin n) := {a,b}
  have hR : R.card = 2 := by simp [R,ne]
  obtain ⟨F,hF⟩ := pack f hf hs (E.attachFin sub) R (H:=H) (j:=j)
    (by rw [card_attachFin,hR]; exact bound)
  have mid (s : Bool) : pick (a,b) s ∈ R := by cases s <;> simp [R,pick]
  refine ⟨F,?_⟩
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := hF x
  refine ⟨?_,fun k => (mem_attachFin sub).mp (h₁ k)⟩
  rintro ⟨_|i,s⟩ ⟨_|l,t⟩ e
  · exact Prod.ext rfl (hi e)
  · change pick (a,b) s = f (F x l) t at e
    exact (h₂ l t (e ▸ mid s)).elim
  · change f (F x i) s = pick (a,b) t at e
    exact (h₂ i s (e.symm ▸ mid t)).elim
  have e' : (i,s) = (l,t) := h₃ e
  cases e'
  rfl

lemma same (w : A n) (p : Fin n × Fin n) (t : Fin j → Fin T)
    (s : Option (Fin j) × Bool) :
    w.val.SameCycle (pick p s.2) (position w p t s) := by
  rcases s with ⟨_|i,s⟩
  · exact Perm.SameCycle.refl _ _
  exact ⟨((t i).val+1:ℕ),by rw [zpow_natCast]; rfl⟩

def locations (w : A n) (p : Fin h → Fin n × Fin n) (t : Fin h → Fin j → Fin T)
    (i : Fin h × Option (Fin j) × Bool) := position w (p i.1) (t i.1) i.2

lemma disjoint (p : Fin h → Fin n × Fin n) (t : Fin h → Fin j → Fin T)
    (sep : ∀ i l, i ≠ l → ∀ s r, ¬w.val.SameCycle (pick (p i) s) (pick (p l) r))
    (inj : ∀ i, Function.Injective (position w (p i) (t i))) :
    Function.Injective (locations w p t) := by
  rintro ⟨i,s⟩ ⟨l,r⟩ e
  by_cases ne : i = l
  · subst l; exact Prod.ext rfl (inj i e)
  change position _ _ _ _ = position _ _ _ _ at e
  have eq := same w (p i) (t i) s
  rw [e] at eq
  exact (sep i l ne s.2 r.2 (eq.trans (same w (p l) (t l) r).symm)).elim

end Six.CyclePositions
end
end

section
/- Six/CycleAtoms.lean -/
/-!
# Simultaneous assignments for all rows

Paper.tex, lines 145–165. Count initial period matches and all shifted
preimages in one assignment, using opening accuracy just once.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleSample Six.CycleGreedy Six.CycleConcentration Six.CyclePositions
  Six.CycleSecond
namespace Six.CycleAtoms

variable {n h j T N H q : ℕ} {w c d σ : A n} {B : Finset (A n)} {μ : Babai.Law B}

def Assignment {α : Type*} (a b : α → Fin n) (V : A n) : Prop :=
  Function.Injective b ∧ ∀ i, V.val (a i) = b i

lemma atom {α : Type*} [Fintype α] (law : Opening μ)
    (a b : α → Fin n) (size : Fintype.card α = q) (hk : q ≤ start n) :
    μ.prob (Assignment a b) ≤ (1+(n:ℝ)⁻¹)*(n.descFactorial q:ℝ)⁻¹ := by
  classical
  by_cases hit : ∃ V, Assignment a b V
  · obtain ⟨V,hinj,he⟩ := hit
    have ia : Function.Injective a := by
      intro i k e
      apply hinj
      rw [← he, ← he, e]
    let e := Fintype.equivFinOfCardEq size
    let x := e.symm.toEmbedding.trans (⟨a,ia⟩ : α ↪ Fin n)
    let y := e.symm.toEmbedding.trans (⟨b,hinj⟩ : α ↪ Fin n)
    refine (μ.prob_mono ?_).trans (Spread.upper law hk x y)
    exact fun U _ h => Function.Embedding.ext (fun i => h.2 (e.symm i))
  apply μ.cap
  intro V _
  rw [bit_no (fun h => hit ⟨V,h⟩)]
  positivity

def sources (c d σ : A n) (f : Fin h → Fin n) (b : Fin h → Fin j → Fin n × Fin n) :
    Fin h × Option (Fin j) × Bool → Fin n
  | (i,none,true) => d.val (f i)
  | (i,none,false) => c.val (σ.val (f i))
  | (i,some k,true) => c.val (b i k).1
  | (i,some k,false) => c.val (σ.val (b i k).2)

def Selected (w c d σ : A n) (N : ℕ) (f : Fin h → Fin n) (t : Fin h → Fin j → Fin T)
    (V : A n) : Prop :=
  ∃ a : Fin h → ↥(relation w N), ∃ b : Fin h → Fin j → ↥(relation w N),
    Assignment (sources c d σ f (fun i k => (b i k).val))
      (locations w (fun i => (a i).val) t) V

lemma selected_bound (law : Opening μ) (w c d σ : A n) (N : ℕ)
    (f : Fin h → Fin n) (t : Fin h → Fin j → Fin T)
    (hk : 2*(h*(j+1)) ≤ start n) :
    μ.prob (Selected w c d σ N f t) ≤
      ((relation w N).card:ℝ)^(h*(j+1)) *
        ((1+(n:ℝ)⁻¹)*(n.descFactorial (2*(h*(j+1))):ℝ)⁻¹) := by
  classical
  let L := (Fin h → ↥(relation w N)) × (Fin h → Fin j → ↥(relation w N))
  let P (p : L) := Assignment (sources c d σ f (fun i k => (p.2 i k).val))
    (locations w (fun i => (p.1 i).val) t)
  have size : Fintype.card (Fin h × Option (Fin j) × Bool) = 2*(h*(j+1)) := by
    simp; ring
  have a (p : L) (_ : p ∈ univ) := atom law (sources c d σ f (fun i k => (p.2 i k).val))
    (locations w (fun i => (p.1 i).val) t) size hk
  refine (μ.union_bound univ P ?_ a).trans_eq ?_
  · rintro _ _ ⟨a,b,h⟩; exact ⟨(a,b),mem_univ _,h⟩
  simp only [L,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    Nat.cast_pow,←pow_mul,←pow_add]
  rw [show h + j*h = h*(j+1) by ring]

lemma selected_of_legal (V : A n) (f : Fin h → Fin n) (t : Fin h → Fin j → Fin T)
    (a : Fin h → Fin n × Fin n)
    (e : ∀ i, a i = (V.val (d.val (f i)),V.val (c.val (σ.val (f i)))))
    (rel : ∀ i, a i ∈ relation w N)
    (sep : ∀ i l, i ≠ l → ∀ s r, ¬w.val.SameCycle (pick (a i) s) (pick (a l) r))
    (ok : ∀ i, legal w (a i) (V*c) (V*c*σ) N (t i)) :
    Selected w c d σ N f t V := by
  classical
  let b (i : Fin h) (k : Fin j) :=
    (((V*c)⁻¹).val (step w (t i k) (a i).1),
      ((V*c*σ)⁻¹).val (step w (t i k) (a i).2))
  have hb (i k) : b i k ∈ relation w N := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (mem_filter.mp ((ok i).2 k)).2
  refine ⟨fun i => ⟨_,rel i⟩, fun i k => ⟨_,hb i k⟩,
    CyclePositions.disjoint a t sep (fun i => (ok i).1),?_⟩
  rintro ⟨i,_|k,s⟩
  · cases s <;> simp [locations,position,pick,sources,e]
  cases s
  · exact (V*c*σ).val.apply_symm_apply _
  exact (V*c).val.apply_symm_apply _

end Six.CycleAtoms
end
end

section
/- Six/CycleJoint.lean -/
/-!
# The joint moment for wrong readings

Paper.tex, lines 145–165. Each choice of h initial letters and j shifts
for every letter contributes one event. Counting ordered choices gives
a lower bound of H^(hj) on the number of such events when the test passes.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleSample Six.CycleConcentration Six.CyclePositions Six.CycleAtoms
  Six.CycleSecond Six.CycleWrong
namespace Six.CycleJoint

variable {n h j T N H b : ℕ} {w c d σ : A n} {B : Finset (A n)} {μ : Babai.Law B}
  {x : Fin n}

abbrev Choices (w : A n) (x : Fin n) (T h j : ℕ) :=
  (Fin h → ↥(Babai.Alt.segment w x T)) × (Fin h → Fin j → Fin T)

def counted (w c d σ : A n) (N : ℕ) (x : Fin n)
    (p : Choices w x T h j) (V : A n) : Prop :=
  Selected w c d σ N (fun i => (p.1 i).val) p.2 V

lemma many (V : A n) (pass : Rows w c d N T h b x σ V) (gap : H+4*j+4 ≤ b) :
    ∃ G : (Fin h → Fin j → Fin H) ↪ Choices w x T h j, ∀ y, counted w c d σ N x (G y) V := by
  classical
  obtain ⟨F,sub,card,good,sep⟩ := pass
  let e := (Fintype.equivFinOfCardEq (α:=↥F) (by simpa : Fintype.card ↥F = h)).symm
  let f (i) := (e i).val
  have hf (i) := (e i).property
  let a (i) := (V.val (d.val (f i)),V.val (c.val (σ.val (f i))))
  have rel (i) : a i ∈ relation w N := mem_filter.mpr
    ⟨mem_univ _,(good _ (hf i)).2.2.1⟩
  have ok (i) :
      ∃ G : (Fin j → Fin H) ↪ (Fin j → Fin T), ∀ y, legal w (a i) (V*c) (V*c*σ) N (G y) := by
    obtain ⟨ne,ha,⟨he,_⟩,hb⟩ := good _ (hf i)
    have equal : period w (a i).1 = period w (a i).2 := he
    have high : T < period w (a i).2 := by rw [← equal]; exact ha
    exact CyclePositions.rows (V*c) (V*c*σ) ha high (V.val.injective.ne ne) (gap.trans hb)
  have ds (i l) (ne : i ≠ l) (s r) :
      ¬w.val.SameCycle (pick (a i) s) (pick (a l) r) := by
    have h : f i ≠ f l := fun eq => ne (e.injective (Subtype.ext eq))
    obtain ⟨h₁,h₂,h₃⟩ := sep _ (hf i) _ (hf l) h
    cases s <;> cases r
    · exact h₂
    · exact fun h' => (sep _ (hf l) _ (hf i) h.symm).2.2 h'.symm
    · exact h₃
    exact h₁
  choose g hg using ok
  let G (y : Fin h → Fin j → Fin H) : Choices w x T h j :=
    (fun i => ⟨_,sub (hf i)⟩,fun i => g i (y i))
  have inj : Function.Injective G := by
    intro y z h
    funext i
    exact (g i).injective (congrFun (congrArg Prod.snd h) i)
  exact ⟨⟨G,inj⟩,fun y => selected_of_legal V f (fun i => g i (y i)) a
    (fun _ => rfl) rel ds (fun i => hg i (y i))⟩

theorem moment (law : Opening μ) (w c d σ : A n) (N : ℕ) (x : Fin n)
    (hx : T ≤ period w x) (gap : H+4*j+4 ≤ b) (hk : 2*(h*(j+1)) ≤ start n) :
    (H:ℝ)^(h*j) * μ.prob (Rows w c d N T h b x σ) ≤
      (T:ℝ)^(h*(j+1)) * (((relation w N).card:ℝ)^(h*(j+1)) *
        ((1+(n:ℝ)⁻¹)*(n.descFactorial (2*(h*(j+1))):ℝ)⁻¹)) := by
  classical
  let D := (univ : Finset (Choices w x T h j))
  let P := counted (T:=T) (h:=h) (j:=j) w c d σ N x
  have card : D.card = T^(h*(j+1)) := by
    simp only [D,Choices,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_fin,segment_card hx,←pow_mul,←pow_add]
    rw [show h + j*h = h*(j+1) by ring]
  have bound (p : Choices w x T h j) (_ : p ∈ D) :=
    selected_bound law w c d σ N (fun i => (p.1 i).val) p.2 hk
  refine (μ.markov (f := fun V => ((D.filter fun p => P p V).card:ℝ))
    (fun _ _ => Nat.cast_nonneg _) ?_).trans ?_
  · intro V _ hV
    obtain ⟨G,hG⟩ := many V hV gap
    let X := D.filter fun p => P p V
    let g : (Fin h → Fin j → Fin H) → ↥X := fun y => ⟨_,mem_filter.mpr ⟨mem_univ _,hG y⟩⟩
    have hi : Function.Injective g := fun _ _ e => G.injective (congrArg Subtype.val e)
    have a := Fintype.card_le_of_injective g hi
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,←pow_mul,mul_comm j h] at a
    exact_mod_cast a
  rw [μ.mean_count D P]
  refine (sum_le_sum bound).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card,Nat.cast_pow]

end Six.CycleJoint
end
end

section
/- Six/CycleCostDraw.lean -/
/-!
# Size of the assignment and its exponential saving

Paper.tex, lines 154–168. The joint moment is of order
floor(λ/10) · floor(λ/20).
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleConcentration Six.CycleTrue Six.CycleSecond
namespace Six.CycleCostDraw

set_option maxHeartbeats 180000

variable {n m q : ℕ}

def count (n m : ℕ) := ⌊CycleTrue.rate n m / 20⌋₊

lemma draws (sc : Scale n m) :
    2*(quota n m*(count n m+1)) ≤ start n := by
  have hn := sc.room
  have hp := hn.plus
  have lo := large_rate sc
  have a : (quota n m:ℝ) ≤ 9*log (n:ℝ) := by
    have hi : (quota n m:ℝ) ≤ CycleTrue.rate n m / 10 := Nat.floor_le (by linarith only [lo])
    linarith only [lo,rate_upper sc,hi]
  have b : (count n m:ℝ)+1 ≤ 9*log (n:ℝ) := by
    have hi : (count n m:ℝ) ≤ CycleTrue.rate n m / 20 := Nat.floor_le (by linarith only [lo])
    linarith only [lo,rate_upper sc,hi]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [mul_le_mul a b (by positivity) (by positivity),show (1000*log (n:ℝ))^2 ≤ (start n:ℝ) from Nat.le_ceil _,sq_nonneg (log (n:ℝ))]

lemma denominator (hn : Room n) (hk : 2*q ≤ start n) :
    ((99/100*(n:ℝ))^2)^q ≤ (n.descFactorial (2*q):ℝ) := by
  have gap : 100 * start n ≤ n := by
    have h := hn.power (x:=0) (y:=1) (by norm_num)
    rw [rpow_zero,rpow_one,mul_one] at h
    have low : 100 ≤ log (n:ℝ)^5 :=
      (by linarith only [hn.long] : 100 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide : (5:ℕ) ≠ 0))
    have e := mul_le_mul low hn.toLarge.start_le (Nat.cast_nonneg _) (by positivity)
    rw [←pow_add] at e
    exact_mod_cast e.trans h
  have low : 99*(n:ℝ) ≤ 100*((n+1-2*q:ℕ):ℝ) :=
    by exact_mod_cast (show 99*n ≤ 100*(n+1-2*q) by omega)
  rw [←pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [low] : 99/100*(n:ℝ) ≤ ((n+1-2*q:ℕ):ℝ)) _)
  exact_mod_cast Nat.pow_sub_le_descFactorial n (2*q)


end Six.CycleCostDraw
end
end

section
/- Six/CycleCost.lean -/
/-!
# Size of the assignment and its exponential saving

Paper.tex, lines 154–168. The joint moment is of order
floor(λ/10) · floor(λ/20).
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleConcentration Six.CycleTrue Six.CycleSecond
open Six.CycleCostDraw
namespace Six.CycleCost

variable {n m q : ℕ}

lemma product_cost (sc : Scale n m) :
    40*log (n:ℝ) ≤ (quota n m:ℝ)*count n m := by
  have hn := sc.room
  have lp := hn.plus
  have low := large_rate sc
  have a : CycleTrue.rate n m / 20 ≤ (quota n m:ℝ) :=
    by unfold quota; linarith only [low,Nat.lt_floor_add_one (CycleTrue.rate n m/10)]
  have b : CycleTrue.rate n m / 40 ≤ (count n m:ℝ) :=
    by unfold count; linarith only [low,Nat.lt_floor_add_one (CycleTrue.rate n m/20)]
  have c : log (n:ℝ)^(2/3:ℝ) ≤ CycleTrue.rate n m :=
    (le_div_iff₀ hn.pos).mpr ((div_le_iff₀ sc.mp).mp (Nat.le_ceil _))
  have d : 32000 ≤ log (n:ℝ)^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) lp.le (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith only [hn.long]
  have e := mul_le_mul_of_nonneg_right d lp.le
  have eq : log (n:ℝ)^(1/3:ℝ)*log (n:ℝ) = (log (n:ℝ)^(2/3:ℝ))^2 := by
    rw [← Real.rpow_add_one lp.ne',←Real.rpow_mul_natCast lp.le]
    norm_num
  rw [eq] at e
  linarith only [e,pow_le_pow_left₀ (by positivity) c 2,
    mul_le_mul a b (by linarith only [low]) (by positivity)]

lemma log_cost (sc : Scale n m) :
    log (2*CycleTrue.rate n m) ≤ (count n m:ℝ)/20 := by
  have low := large_rate sc
  have pos : 0 < CycleTrue.rate n m := by linarith only [low]
  have b : CycleTrue.rate n m / 40 ≤ (count n m:ℝ) := by
    unfold count
    linarith only [low,Nat.lt_floor_add_one (CycleTrue.rate n m/20)]
  have d : 10000 ≤ √(2*CycleTrue.rate n m) := Real.le_sqrt_of_sq_le (by linarith only [low])
  have smooth := Real.log_le_rpow_div (by positivity : 0 ≤ 2*CycleTrue.rate n m) (by norm_num : (0:ℝ) < 1/2)
  rw [←Real.sqrt_eq_rpow] at smooth
  have e := mul_le_mul_of_nonneg_right d (Real.sqrt_nonneg (2*CycleTrue.rate n m))
  rw [←sq,Real.sq_sqrt (by positivity)] at e
  linarith only [smooth,e,b,low]

lemma decay (sc : Scale n m) :
    2*(2*CycleTrue.rate n m)^(quota n m)*(9/10)^(quota n m*count n m) ≤ 1/(1000000000*(n:ℝ)) := by
  have hn := sc.room
  have np := hn.pos
  have pos : 0 < CycleTrue.rate n m := by linarith only [large_rate sc]
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),log_one,log_mul (by norm_num) np.ne']
  push_cast
  have x := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10)
  linarith only [hn.long,product_cost sc,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000000),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left (log_cost sc) (Nat.cast_nonneg (quota n m)),
    mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ (quota n m:ℝ)*count n m)]

end Six.CycleCost
end
end

section
/- Six/CycleDecay.lean -/
/-!
# The false candidate error

Paper.tex, lines 145–168. A pass leaves at least Tp+λ/4 ordered choices
at every step. Since Tp ≤ λ, the ratio for each further hit is at most
9/10 even after replacing the falling factorial by its lower bound.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleConcentration Six.CycleTrue Six.CycleSecond
  Six.CycleProof Six.CycleCostDraw Six.CycleCost Six.CycleJoint Six.CycleWrong
namespace Six.CycleDecay

variable {n m h j T N H q : ℕ} {w c d σ : A n} {B : Finset (A n)} {μ : Babai.Law B}

lemma atom_cost (hn : Room n) (hk : 2*q ≤ start n) (T K : ℕ) :
    (T:ℝ)^q * ((K:ℝ)^q * ((1+(n:ℝ)⁻¹) * (n.descFactorial (2*q):ℝ)⁻¹)) ≤
      2 * ((T:ℝ) * K / (99/100*(n:ℝ))^2)^q := by
  have np := hn.pos
  have den := denominator hn hk
  have dpos : 0 < (n.descFactorial (2*q):ℝ) := lt_of_lt_of_le (by positivity) den
  have e := inv_anti₀ (by positivity) den
  have u : 1+(n:ℝ)⁻¹ ≤ 2 := by linarith only [small_error hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul u e (by positivity) (by norm_num)) (by positivity)) (by positivity)).trans_eq ?_
  rw [div_pow,mul_pow]
  ring

def left (w : A n) (N m : ℕ) :=
  thresholdScore w N m - (4*count n m + 4)

lemma left_le (sc : Scale n m) (w : A n) (N : ℕ) :
    (window n m:ℝ) * density w N + CycleTrue.rate n m / 4 ≤ left w N m := by
  have a : thresholdScore w N m ≤ left w N m + (4*count n m+4) :=
    by unfold left; omega
  have b : (thresholdScore w N m:ℝ) ≤ left w N m + (4*(count n m:ℝ)+4) := by exact_mod_cast a
  have c : (window n m:ℝ) * density w N + CycleTrue.rate n m / 2 ≤ (thresholdScore w N m:ℝ) :=
    Nat.le_ceil _
  have d : (count n m:ℝ) ≤ CycleTrue.rate n m / 20 :=
    Nat.floor_le (by linarith only [large_rate sc])
  linarith only [b,c,d,large_rate sc]

lemma left_pos (sc : Scale n m) (w : A n) (N : ℕ) : 0 < (left w N m:ℝ) := by
  have e : 0 ≤ (window n m:ℝ)*density w N := by unfold density; positivity
  linarith only [large_rate sc,e,left_le sc w N]

lemma gap (sc : Scale n m) (w : A n) (N : ℕ) :
    left w N m + 4*count n m + 4 ≤ thresholdScore w N m := by
  have h : 0 < left w N m := Nat.cast_pos.mp (left_pos sc w N)
  unfold left at *
  omega

lemma saving (sc : Scale n m)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m) :
    let y := (window n m:ℝ) * (relation w N).card / (99/100*(n:ℝ))^2
    y ≤ 2*CycleTrue.rate n m ∧ y ≤ 9/10*(left w N m:ℝ) := by
  have np := sc.room.pos
  have hi : (window n m:ℝ) * density w N ≤ CycleTrue.rate n m := by
    change (window n m:ℝ) * ((relation w N).card / (n:ℝ)^2) ≤ (window n m:ℝ)*m/n
    have b : ((relation w N).card:ℝ) ≤ n*(m:ℝ) := by exact_mod_cast relation_le classes
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b (sq_nonneg _))
      (Nat.cast_nonneg (window n m))).trans_eq ?_
    field_simp
  have e : (window n m:ℝ) * (relation w N).card / (99/100*(n:ℝ))^2 =
      (100/99)^2 * ((window n m:ℝ) * density w N) := by
    change _ = (100/99)^2 * ((window n m:ℝ) * ((relation w N).card / (n:ℝ)^2))
    field_simp
  dsimp
  rw [e]
  constructor <;> linarith only [hi,left_le sc w N,large_rate sc]

lemma payment (sc : Scale n m) {y : ℝ} (yp : 0 ≤ y)
    (a : y ≤ 2*CycleTrue.rate n m) (b : y ≤ 9/10*(H:ℝ)) :
    2 * y^(quota n m*(count n m+1)) ≤ (H:ℝ)^(quota n m*count n m) * (1/(1000000000*(n:ℝ))) := by
  rw [mul_add,mul_one,add_comm (quota n m * count n m),pow_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ yp a _)
    (pow_le_pow_left₀ yp b _) (by positivity) (pow_nonneg (yp.trans a) _)) (by norm_num)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (decay sc) (by positivity))
  rw [mul_pow (9/10:ℝ)]
  ring

theorem joint_strong (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c d : A n) {x : Fin n} (hx : window n m ≤ period w x) :
    ∀ σ, μ.prob (Rows w c d N (window n m) (quota n m) (thresholdScore w N m) x σ) ≤
      1/(1000000000*(n:ℝ)) := by
  intro σ
  have hk := draws sc
  obtain ⟨a,b⟩ := saving sc classes
  apply le_of_mul_le_mul_left _ (pow_pos (left_pos sc w N) (quota n m*count n m))
  exact (moment law w c d σ N x hx (gap sc w N) hk).trans
    ((atom_cost sc.room hk _ _).trans (payment sc (by positivity) a b))

theorem joint (sc : Scale n m) (law : Opening μ)
    (classes : ∀ i, 0 < i → i ≤ N → (colour w i).card ≤ m)
    (c d : A n) {x : Fin n} (hx : window n m ≤ period w x) :
    Joint μ w c d N (window n m) (quota n m) (thresholdScore w N m) x := by
  intro σ
  exact (joint_strong sc law classes c d hx σ).trans
    (one_div_le_one_div_of_le (by have := sc.room.pos; positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))

theorem estimates (n : ℕ) : ScoreEstimates n := by
  apply CycleSingle.score_of_joint
  intro B μ law m N sc w _ classes c d _ _ x hx _ _
  exact joint sc law classes c d hx.le

end Six.CycleDecay
end
end

section
/- Six/CycleSharpWrong.lean -/
/-! The false first image at the accuracy for paper.tex, lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleList Six.CycleSecond Six.CycleTrue Six.CycleWrong
  Six.CycleProof
namespace Six.CycleSharpWrong
variable {n m N h score : ℕ} {B C : Finset (A n)} {μ : Babai.Law B}
  {u w a c : A n} {x : Fin n}

private noncomputable def eqFin (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

lemma arrows (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (u c d : A n) :
    μ.prob (fun W => CycleRead.fourArrows w.val (signal u W).val (window n m)
      x c.val d.val) ≤ 1/(1000000000*(n:ℝ)) := by
  have ht : (@CycleRead.segment _ (eqFin n) w.val (window n m) x).card = window n m := by
    rw [Subsingleton.elim (eqFin n) (instDecidableEqFin n)]
    simpa only [CycleRead.segment, Babai.Alt.segment, Subgroup.coe_pow] using segment_card hx
  refine le_trans (μ.prob_mono ?_) (CycleSharp.four sc law ht u 1 (c⁻¹*d).val)
  rintro W _ ⟨F,hF,hcard,hits,dis⟩
  have e (z) (hz : z ∈ F) : (signal u W).val z = (c⁻¹*d).val z :=
    c.val.eq_symm_apply.mpr (hits z hz).symm
  refine ⟨F,hF,hcard,?_,?_⟩
  · intro z hz y hy
    rw [← e y hy]
    exact dis z hz y hy
  exact fun z hz => signal_graph.mp (e z hz)

theorem false_bound (sc : Scale n m) (law : Opening μ) (hx : window n m ≤ period w x)
    (comm : ∀ v ∈ C, v*w = w*v) (ha : a ∈ C) (hc : c ∈ C)
    (joint : ∀ d ∈ C, d.val x ≠ c.val x → ∀ σ, μ.prob (Rows w c d N (window n m) h score x σ) ≤ 1/(1000000000*(n:ℝ)))
    (u : A n) :
    (μ.independent μ).prob (fun p => ∃ y, y ≠ c.val x ∧
      pass C w a c u N (window n m) h score x y p) ≤ 2/1000000000 := by
  let Q (y : Fin n) (p : A n × A n) :=
    y ≠ c.val x ∧ pass C w a c u N (window n m) h score x y p
  have per (y : Fin n) (_ : y ∈ univ) : (μ.independent μ).prob (Q y) ≤
      1/(1000000000*(n:ℝ)) + 1/(1000000000*(n:ℝ)) := by
    by_cases hy : ∃ d ∈ C, d.val x = y ∧ y ≠ c.val x
    · obtain ⟨d,hd,rfl,hne⟩ := hy
      refine μ.conditional μ (by positivity) (arrows sc law hx u c d) ?_
      intro W _ hW
      refine (μ.prob_mono ?_).trans (joint d hd hne (signal u W))
      intro V _ hV
      exact (wrong_witness comm ha hc hd rfl hV.1 hV.2).resolve_left hW
    apply (μ.independent μ).cap
    intro p _
    rw [bit_no (by
      rintro ⟨hne,d,hd,he,_⟩
      obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
      exact hy ⟨d',hd',he,hne⟩)]
    positivity
  refine ((μ.independent μ).union_bound univ Q (fun _ _ ⟨y,hy⟩ =>
    ⟨y,mem_univ y,hy⟩) per).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := sc.room.pos
  exact le_of_eq (by field_simp; ring)

end Six.CycleSharpWrong
end
end

section
/- Six/CycleSharpSecond.lean -/
/-! The second test at the accuracy required in paper.tex, lines 2199–2207. -/
noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250 Diameter250.Code
open Six.CycleInterval Six.CycleList Six.CycleSecond
namespace Six.CycleSharpSecond
variable {n m : ℕ} {B C : Finset (A n)} {μ : Babai.Law B} {u w a c : A n} {x : Fin n}

lemma union_images (hn : Room n) (P : Fin n → A n → Prop)
    (per : ∀ y, μ.prob (P y) ≤ 1/(1000000000*(n:ℝ))) :
    μ.prob (fun W => ∃ y, P y W) ≤ 1/1000000000 := by
  refine (μ.union_bound univ P (fun _ _ ⟨y,hy⟩ => ⟨y,mem_univ _,hy⟩)
    (fun y _ => per y)).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := hn.pos
  exact le_of_eq (by field_simp)

lemma false_second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c u V : A n) :
    μ.prob (fun W => ∃ y, a.val x ≠ y ∧ accept C w a c u m x y V W) ≤ 1/1000000000 := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  refine union_images sc.room (fun y W => a.val x ≠ y ∧ accept C w a c u m x y V W) ?_
  intro y
  by_cases hy : ∃ d ∈ C, d.val x = y ∧ a.val x ≠ y
  · obtain ⟨d,hd,rfl,hne⟩ := hy
    have wrong : ∀ z ∈ T, a.val z ≠ d.val z := by
      intro z hz he
      exact hne ((CycleRead.segment_agree_iff
        (congrArg Subtype.val (comm a ha)) (congrArg Subtype.val (comm d hd))
        (w := w.val) (x := x) (z := z) (T := window n m) hz).mp he)
    refine le_trans (μ.prob_mono ?_) (CycleSharp.graph_bound sc law hT u ((V*c)⁻¹).val
      ((V*c)⁻¹*(a⁻¹*d)).val)
    intro W _ h
    obtain ⟨_,d',hd',he,hs⟩ := h
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd'
    refine hs.trans ((card_le_card ?_).trans (card_le_card
      (left_false (b := c) (u := u) (W := W) (V := V) wrong)))
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans ((CycleRead.segment_agree_iff
      (congrArg Subtype.val (comm e he')) (congrArg Subtype.val (comm d hd))
      (w := w.val) (x := x) (z := z) (T := window n m) hz).mpr he)⟩
  apply μ.cap
  intro W _
  rw [bit_no (by
    rintro ⟨hne,d,hd,he,_⟩
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd
    exact hy ⟨e,he',he,hne⟩)]
  positivity

theorem second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c : A n) (hu : (fixed u).card = m) (V : A n) :
    μ.prob (fun W => ¬ ∀ y, accept C w a c u m x y V W ↔ y = a.val x) ≤ 11/1000000000 := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  let P (W : A n) := ∀ y, accept C w a c u m x y V W ↔ y = a.val x
  have h : μ.prob (fun W => ¬ P W) ≤ 1/100000000 + 1/1000000000 := by
    refine (μ.split_le ?_).trans (add_le_add (CycleSharp.fixed_count sc law hT hu ((V*c)⁻¹).val)
      (false_second sc law comm ha hx c u V))
    intro W _ fail
    by_contra! hf
    apply fail
    intro y
    constructor
    · exact fun h => by_contra fun he => hf.2 y (Ne.symm he) h
    rintro rfl
    refine ⟨a.val, mem_image_of_mem _ ha, rfl, ?_⟩
    have hit := hf.1
    have big : (12:ℝ) ≤ (hits T (fixed u) ((V*c)⁻¹).val W⁻¹).card := by
      linarith only [hit,CycleConcentration.large_rate sc]
    rw [← left_true T a c u W V] at big
    exact_mod_cast big
  exact h.trans (by norm_num)

end Six.CycleSharpSecond
end
end
