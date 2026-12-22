import Reduction.ReadSurprise

/-! §7. Choose the most likely answers conditional on the observed
restriction, breaking ties towards the lower letter. Refining the
restriction can only increase the optimal probability of a hit. -/

noncomputable section
open Real Finset Classical
namespace Babai.Alt.Reading
open Vtlean.NonVN Nest Cube Finish

variable {n m : ℕ} {C : Finset (A n)} {I P : Finset (Fin n)} {x y : Fin n} {ε : ℝ}

/-- Maximise total probability, then minimise the sum of the labels.
Swapping one selected label for one omitted label proves both comparisons. -/
private theorem best_exists (p : Fin n → ℝ) (hm : m ≤ n) :
    ∃ D : Finset (Fin n), D.card = m ∧
      (∀ E : Finset (Fin n), E.card = m → ∑ z ∈ E, p z ≤ ∑ z ∈ D, p z) ∧
      ∀ w ∈ D, ∀ z ∉ D, p z ≤ p w ∧ (p z = p w → w < z) := by
  let U := powersetCard m (univ : Finset (Fin n))
  have mem (E : Finset (Fin n)) : E ∈ U ↔ E.card = m := by
    simp only [U,mem_powersetCard,subset_univ,true_and]
  have ready : U.Nonempty := powersetCard_nonempty.mpr (by simpa using hm)
  let score (E : Finset (Fin n)) := ∑ z ∈ E, p z
  let cost (E : Finset (Fin n)) := ∑ z ∈ E, z.val
  obtain ⟨M,hM,high⟩ := exists_max_image U score ready
  let W := U.filter (fun E => score E = score M)
  have someW : W.Nonempty := ⟨M,mem_filter.mpr ⟨hM,rfl⟩⟩
  obtain ⟨D,hD,low⟩ := exists_min_image W cost someW
  obtain ⟨hd,eq⟩ := mem_filter.mp hD
  have size := (mem D).mp hd
  have opt (E : Finset (Fin n)) (he : E.card = m) : score E ≤ score D :=
    (high E ((mem E).mpr he)).trans_eq eq.symm
  refine ⟨D,size,opt,?_⟩
  intro w hw z hz
  let E := insert z (D.erase w)
  have out : z ∉ D.erase w := fun h => hz (mem_of_mem_erase h)
  have len : E.card = m := by
    unfold E
    rw [card_insert_of_notMem out,card_erase_add_one hw,size]
  have left : score E = p z + ∑ b ∈ D.erase w, p b := by
    unfold score E
    rw [sum_insert out]
  have right : score D = p w + ∑ b ∈ D.erase w, p b := by
    unfold score
    rw [add_comm,sum_erase_add _ _ hw]
  have le := opt E len
  rw [left,right] at le
  refine ⟨le_of_add_le_add_right le,?_⟩
  intro tie
  have same : score E = score D := by rw [left,right,tie]
  have bound := low E (mem_filter.mpr ⟨(mem E).mpr len,same.trans eq⟩)
  have ca : cost D = w.val + ∑ b ∈ D.erase w, b.val := by
    unfold cost
    rw [add_comm,sum_erase_add _ _ hw]
  have cb : cost E = z.val + ∑ b ∈ D.erase w, b.val := by
    unfold cost E
    rw [sum_insert out]
  rw [ca,cb] at bound
  have wz : w ≤ z := Fin.le_def.mpr (Nat.le_of_add_le_add_right bound)
  exact lt_of_le_of_ne wz (fun e => hz (e ▸ hw))

/-- At an impossible restriction the posterior is identically zero, so the
same tie rule still defines the list. -/
def topList (h : C.Nonempty) (m : ℕ) (P : Finset (Fin n)) (y : Fin n) (a : ↥P → Fin n) :
    Finset (Fin n) :=
  (best_exists ((Law.uniform h).posterior (viewAt P) (atLabel y) a) (min_le_right m n)).choose

theorem topList_card (h : C.Nonempty) (hm : m ≤ n) (P : Finset (Fin n)) (y : Fin n)
    (a : ↥P → Fin n) : (topList h m P y a).card = m :=
  (best_exists ((Law.uniform h).posterior (viewAt P) (atLabel y) a)
    (min_le_right m n)).choose_spec.1.trans (min_eq_left hm)

theorem topList_rank (h : C.Nonempty) (m : ℕ) (P : Finset (Fin n)) (y : Fin n)
    (a : ↥P → Fin n) (w : Fin n) (hw : w ∈ topList h m P y a)
    (z : Fin n) (hz : z ∉ topList h m P y a) :
    let p := (Law.uniform h).posterior (viewAt P) (atLabel y) a
    p z ≤ p w ∧ (p z = p w → w < z) :=
  (best_exists ((Law.uniform h).posterior (viewAt P) (atLabel y) a)
    (min_le_right m n)).choose_spec.2.2 w hw z hz

/-- For the uniform distribution on C the posterior is the proportion of
the restriction fibre sending y to b. This also gives zero on empty fibres. -/
theorem topList_posterior (h : C.Nonempty) (P : Finset (Fin n)) (y : Fin n)
    (a : ↥P → Fin n) (b : Fin n) :
    (Law.uniform h).posterior (viewAt P) (atLabel y) a b =
      ((C.filter (fun g => viewAt P g = a ∧ g.val y = b)).card:ℝ) /
        ((C.filter (fun g => viewAt P g = a)).card:ℝ) := by
  have prob (E : A n → Prop) [DecidablePred E] :
      (Law.uniform h).prob E = (C.card:ℝ)⁻¹ * ((C.filter E).card:ℝ) := by
    change (C.card:ℝ)⁻¹ * ∑ g ∈ C, bit (E g) = _
    rw [bit_sum]
  have eq : (fun g => (viewAt P g,atLabel y g) = (a,b)) =
      (fun g => viewAt P g = a ∧ g.val y = b) := by
    funext g
    simp [atLabel]
  have pos : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  unfold Law.posterior Law.mass
  rw [eq,prob,prob,mul_div_mul_left _ _ (inv_ne_zero pos.ne')]

/-- Split the success probability over all observed restrictions. -/
private lemma hit_sum (μ : Law C) (P : Finset (Fin n)) (y : Fin n)
    (D : (↥P → Fin n) → Finset (Fin n)) :
    μ.prob (fun g => g.val y ∈ D (viewAt P g)) =
      ∑ a, μ.mass (viewAt P) a * ∑ z ∈ D a, μ.posterior (viewAt P) (atLabel y) a z := by
  let f (g : A n) := (viewAt P g,atLabel y g)
  have joint (a : ↥P → Fin n) (z : Fin n) :
      μ.mass (viewAt P) a * μ.posterior (viewAt P) (atLabel y) a z = μ.mass f (a,z) := by
    unfold Law.posterior
    rcases (μ.mass_nn (viewAt P) a).eq_or_lt with low|high
    · rw [← low,zero_mul]
      exact le_antisymm (μ.mass_nn _ _)
        ((μ.mass_join (viewAt P) (atLabel y) a z).trans_eq low.symm)
    exact mul_div_cancel₀ _ high.ne'
  have step (a : ↥P → Fin n) :
      μ.mass (viewAt P) a * ∑ z ∈ D a, μ.posterior (viewAt P) (atLabel y) a z =
        μ.mean (fun g => ∑ z ∈ D a, bit (f g = (a,z))) := by
    rw [mul_sum,μ.linear_sum (D a) (fun z g => bit (f g = (a,z)))]
    exact sum_congr rfl (fun z _ => joint a z)
  simp_rw [step]
  rw [← μ.linear_sum univ (fun a g => ∑ z ∈ D a, bit (f g = (a,z)))]
  apply μ.congr
  intro g _
  rw [sum_eq_single_of_mem (viewAt P g) (mem_univ _)]
  · by_cases h : g.val y ∈ D (viewAt P g) <;> simp [f,atLabel,bit,h]
  intro a _ ne
  exact sum_eq_zero (fun z _ => bit_no (fun e => ne (congrArg Prod.fst e).symm))

/-- The top list dominates every fixed-width predictor using the observed
restriction. This includes predictors that simply ignore some observations. -/
theorem topList_best (h : C.Nonempty) (hm : m ≤ n) (P : Finset (Fin n)) (y : Fin n)
    (D : (↥P → Fin n) → Finset (Fin n)) (hd : ∀ a, (D a).card = m) :
    (Law.uniform h).prob (fun g => g.val y ∈ D (viewAt P g)) ≤
      (Law.uniform h).prob (fun g => g.val y ∈ topList h m P y (viewAt P g)) := by
  rw [hit_sum _ P y D,hit_sum _ P y (topList h m P y)]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (Law.mass_nn _ _ _)
  exact (best_exists ((Law.uniform h).posterior (viewAt P) (atLabel y) a)
    (min_le_right m n)).choose_spec.2.1 (D a) ((hd a).trans (min_eq_left hm).symm)

theorem topList_mono (h : C.Nonempty) (hm : m ≤ n) (sub : I ⊆ P) (y : Fin n) :
    (Law.uniform h).prob (fun g => g.val y ∈ topList h m I y (viewAt I g)) ≤
      (Law.uniform h).prob (fun g => g.val y ∈ topList h m P y (viewAt P g)) := by
  let proj (a : ↥P → Fin n) (i : ↥I) := a ⟨i.val,sub i.property⟩
  exact topList_best h hm P y (fun a => topList h m I y (proj a))
    (fun a => topList_card h hm I y (proj a))

/-- With a uniformly relabelled training set and fresh test letter, the
probability of a hit is nondecreasing in the number of observations. -/
theorem topList_more (h : C.Nonempty) (hm : m ≤ n) (sub : I.card ≤ P.card)
    (hx : x ∉ I) (hy : y ∉ P) :
    (randomPerm n).mean (fun v => (Law.uniform h).prob
      (fun g => g.val (v x) ∈ topList h m (rename v I) (v x) (viewAt (rename v I) g))) ≤
    (randomPerm n).mean (fun v => (Law.uniform h).prob
      (fun g => g.val (v y) ∈ topList h m (rename v P) (v y) (viewAt (rename v P) g))) := by
  obtain ⟨Q,hQ,size⟩ := exists_subset_card_eq sub
  obtain ⟨v,rfl,rfl⟩ := together_to hx (show y ∉ Q from fun e => hy (hQ e)) size.symm
  let hit (u : Sym n) := (Law.uniform h).prob
    (fun g => g.val (u x) ∈ topList h m (rename u I) (u x) (viewAt (rename u I) g))
  refine le_trans (perm_right v hit).symm.le ?_
  apply Law.mono
  intro u _
  have inc : rename u (rename v I) ⊆ rename u P := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨i,hQ hi,rfl⟩
  have l := topList_mono h hm inc (u (v x))
  rw [← rename_mul] at l
  exact l

/-- The first inequality in §7 with the actual top-list miss probability.
Each earlier miss costs at least s on average, since extra observations
can only improve the optimal list. -/
theorem topList_surprise (h : C.Nonempty) (hi : I.card < n) (hx : x ∉ I)
    {s : ℝ} (hs : 0 ≤ s) (hm : ⌊exp s⌋₊ ≤ n) :
    let u := 1 - (randomPerm n).mean (fun v => (Law.uniform h).prob
      (fun g => g.val (v x) ∈ topList h ⌊exp s⌋₊ (rename v I) (v x)
        (viewAt (rename v I) g)))
    I.card * (s*u) ≤ (Law.uniform (layer_ready hi.le)).mean
      (fun P => (Law.uniform h).info (viewAt P)) := by
  intro u
  let μ := Law.uniform h
  have next_cost (P : Finset (Fin n)) (hp : P.card ≤ I.card) (y : Fin n) (hy : y ∉ P) :
      s*u ≤ (randomPerm n).mean
        (fun v => μ.given (viewAt (rename v P)) (atLabel (v y))) := by
    have miss : u ≤ 1 - ideal μ s P y y := by
      unfold u
      apply sub_le_sub_left
      refine le_trans ?_ (topList_more h hm hp hy hx)
      apply Law.mono
      intro v _
      apply Law.prob_mono
      intro g _ hit
      let Q := rename v P
      let a := viewAt Q g
      exact threshold_subset_top μ (viewAt Q) (atLabel (v y)) a
        (topList h ⌊exp s⌋₊ Q (v y) a) (topList_card h hm Q (v y) a)
        (fun b hb z hz => (topList_rank h _ Q (v y) a b hb z hz).1) hit
    refine (mul_le_mul_of_nonneg_left miss hs).trans ?_
    rw [ideal,← (randomPerm n).const 1,← Law.mean_sub,← Law.scale]
    exact Law.mono _ (fun v _ => true_cost μ s (rename v P) (v y))
  have partial_cost (P : Finset (Fin n)) (hp : P.card ≤ I.card) :
      P.card * (s*u) ≤ (randomPerm n).mean (fun v => μ.info (viewAt (rename v P))) := by
    induction P using Finset.induction_on with
    | empty => simp [viewAt,rename,Law.seen_empty,Law.const]
    | @insert y P hy ih =>
      rw [card_insert_of_notMem hy] at hp ⊢
      have step (v : Sym n) : μ.info (viewAt (rename v (insert y P))) =
          μ.info (viewAt (rename v P)) + μ.given (viewAt (rename v P)) (atLabel (v y)) := by
        rw [rename,map_insert]
        exact μ.info_insert atLabel _ _
      simp_rw [step]
      rw [Law.mean_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add (ih (by omega)) (next_cost P (by omega) y hy)
  have bound := partial_cost I le_rfl
  rw [rename_mean I (fun P => μ.info (viewAt P)),as_law (layer_ready hi.le)] at bound
  exact bound

/-- The concrete predictor in §7, with no assumed list or ranking oracle. -/
theorem topList_predictable (h : C.Nonempty) (hi : I.card < n) (hx : x ∉ I)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hn : 1 < n)
    (train : I.card = ⌊(1-ε)*log (C.card:ℝ)/log (n:ℝ)⌋₊)
    (large : log (n:ℝ) < ε^2 * log (C.card:ℝ))
    (few : 1/2 ≤ (Law.uniform (layer_ready hi.le)).prob (fun P =>
      ((C.image (viewAt P)).card : ℝ) ≤ exp ((1-6*ε)*log (C.card:ℝ)))) :
    ε < (randomPerm n).mean (fun v => (Law.uniform h).prob
      (fun g => g.val (v x) ∈ topList h ⌊(n:ℝ)^(1-ε)⌋₊ (rename v I) (v x)
        (viewAt (rename v I) g))) := by
  have size : ⌊(n:ℝ)^(1-ε)⌋₊ ≤ n := by
    have bound := Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn.le : 1 ≤ (n:ℝ))
      (show 1-ε ≤ 1 by linarith)
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (by positivity)).trans bound)
  exact top_predictable h hi hx he he' hn train large few
    (topList h ⌊(n:ℝ)^(1-ε)⌋₊) (topList_card h size)
    (fun P y a w hw z hz => (topList_rank h _ P y a w hw z hz).1)

end Babai.Alt.Reading
end
