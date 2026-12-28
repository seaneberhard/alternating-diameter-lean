import Six.CycleConcentration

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
