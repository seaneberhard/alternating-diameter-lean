import Reduction.Compression

/-!
Section 8. Select disjoint triples of letters before separating the two
possible explanations for a false colour match. The signal in Sean's
'word' is the inverse of Y in the paper, so u is the inverse conjugate.
-/
noncomputable section
open Real Finset Equiv
namespace Babai.Alt.Reading
open Classical
variable {n q m : ℕ} {B : Finset (A n)} {μ : Law B}
  {T U : Finset (Fin n)} {L : ℝ} {w a b u d : A n}

/- These abbreviations unfold to the same sets and events as the piece
tests in ReadPieces. Only the two designated score events are used here. -/
private abbrev colourPairs (w : A n) :=
  (univ : Finset (Fin n × Fin n)).filter fun x => period w x.1 = period w x.2

private abbrev colourHits (T : Finset (Fin n)) (w Z V d : A n) :=
  T.filter fun z => period w (V.val (d.val z)) = period w (Z.val z)

private abbrev rightPass (T : Finset (Fin n)) (w : A n) (L : ℝ) (a b u d : A n)
    (p : A n × A n) : Prop :=
  60*L ≤ ((colourHits T w (word a b u p.1 p.2) p.2 d).card:ℝ)

private abbrev leftPass (T : Finset (Fin n)) (L : ℝ) (a b u d : A n)
    (p : A n × A n) : Prop :=
  60*L ≤ ((leftScore T (readLeft (word a b u p.1 p.2) (p.2*b)) d).card:ℝ)

def tripleAt (f g : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  {x, f x, g x}

/-- Images within a single triple need not be distinct. Each of its
three letters rules out at most three possible starting points. -/
theorem disjoint_triples (f g : Perm (Fin n)) (hc : 9*q ≤ T.card) :
    ∃ U ⊆ T, U.card = q ∧ (U : Set (Fin n)).PairwiseDisjoint (tripleAt f g) := by
  induction q generalizing T with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ q ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    let C := tripleAt f g x
    let D := C ∪ C.image f.symm ∪ C.image g.symm
    have hC : C.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
    have hD : D.card ≤ 9 := calc
      _ ≤ (C.card + C.card) + C.card := (card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
          card_image_le)
      _ ≤ 9 := by omega
    have hrest : T.card ≤ (T \ D).card + D.card := card_le_card_sdiff_add_card
    obtain ⟨V,hV,cv,sep⟩ := ih (T:=T \ D) (by omega)
    have out (y) (hy : y ∈ V) : y ∉ D := (mem_sdiff.mp (hV hy)).2
    have hx' : x ∉ V := fun h => out x h (mem_union_left _ (mem_union_left _
      (show x ∈ C from mem_insert_self _ _)))
    have fresh (y) (hy : y ∈ V) : Disjoint (tripleAt f g x) (tripleAt f g y) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      change z ∈ C at hz
      simp only [tripleAt, mem_insert, mem_singleton] at hz'
      apply out y hy
      rcases hz' with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hz)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hz,f.symm_apply_apply y⟩))
      exact mem_union_right _ (mem_image.mpr ⟨_,hz,g.symm_apply_apply y⟩)
    refine ⟨insert x V, insert_subset hx (hV.trans sdiff_subset),
      by rw [card_insert_of_notMem hx',cv], ?_⟩
    intro y hy z hz ne
    rcases mem_insert.mp hy with hyx | hyv
    · subst y
      rcases mem_insert.mp hz with hzx | hzv
      · exact (ne hzx.symm).elim
      exact fresh z hzv
    rcases mem_insert.mp hz with hzx | hzv
    · subst z
      exact (fresh y hyv).symm
    exact sep hyv hzv ne

private def passes (σ : A n → A n) (f g : Perm (Fin n))
    (R : Finset (Fin n × Fin n)) (U : Finset (Fin n)) (v : A n) : Prop :=
  Uncrossed f g U ∧ matched σ f g R U v

/-- Preserve the denominator for distinct images rather than paying
a factor of four for every pair. -/
private lemma passes_bound {σ : A n → A n} {f g : Perm (Fin n)}
    {R : Finset (Fin n × Fin n)} {c : ℝ}
    (hs : Spread μ σ (2*q) (n:ℝ)⁻¹) (hn : 4 ≤ n) (room : 20*q ≤ n)
    (hu : U.card ≤ q) (hc : 0 ≤ c)
    (hr : (R.card:ℝ) ≤ c * (9*(n:ℝ)/10)^2) :
    μ.prob (passes σ f g R U) ≤ 2*c^U.card := by
  by_cases h : Uncrossed f g U
  · have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
    have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have den : ((9*(n:ℝ)/10)^2)^U.card ≤ (n.descFactorial (2*U.card):ℝ) := by
      rw [← pow_mul]
      have low : 9*(n:ℝ)/10 ≤ ((n+1-2*U.card:ℕ):ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10)]
        exact_mod_cast (by omega : 9*n ≤ (n+1-2*U.card)*10)
      refine (pow_le_pow_left₀ (by positivity) low _).trans ?_
      exact_mod_cast Nat.pow_sub_le_descFactorial n (2*U.card)
    refine (μ.prob_mono (P:=passes σ f g R U) (Q:=matched σ f g R U) (fun _ _ e => e.2)).trans
      ((hs.matches (by positivity) (Nat.mul_le_mul_left 2 hu) rfl h R).trans ?_)
    have cnt : (R.card:ℝ)^U.card ≤ c^U.card * (n.descFactorial (2*U.card):ℝ) := by
      have h' := pow_le_pow_left₀ (by positivity) hr U.card
      rw [mul_pow] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left den (by positivity))
    have hden : 0 < (n.descFactorial (2*U.card):ℝ) :=
      lt_of_lt_of_le (by positivity) den
    have he : 1+(n:ℝ)⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hn']
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hden]
    exact (mul_le_mul cnt he (by positivity) (by positivity)).trans_eq (by ring)
  rw [μ.zero_prob (fun _ _ p => h p.1)]
  positivity

private lemma arrow_bound {f g : Perm (Fin n)}
    (hs : Spread μ (fun v => v) (2*q) (n:ℝ)⁻¹)
    (hn : 4 ≤ n) (room : 20*q ≤ n) (hu : U.card ≤ q) (u : A n) :
    μ.prob (passes (fun W => W⁻¹) f g (graph u) U) ≤ 2*(2/(n:ℝ))^U.card := by
  refine passes_bound hs.inverse hn room hu (by positivity) ?_
  refine (Nat.cast_le.mpr (graph_le u)).trans ?_
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  nlinarith only [sq_nonneg (n:ℝ), hn']

private lemma colour_bound {f g : Perm (Fin n)}
    (hs : Spread μ (fun v => v) (2*q) (n:ℝ)⁻¹)
    (hn : 4 ≤ n) (room : 20*q ≤ n) (hu : U.card ≤ q)
    (hc : ((colourPairs w).card:ℝ) ≤ 2/10^6*(n:ℝ)*m) :
    μ.prob (passes (fun V => V) f g (colourPairs w) U) ≤
      2*(3/10^6*(m:ℝ)/n)^U.card := by
  refine passes_bound hs hn room hu (by positivity) (hc.trans ?_)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m, hn']

/-- Expose W first. The remaining colour test may depend on its value. -/
private lemma successive {P : A n → Prop} {Q : A n → A n → Prop} {r s : ℝ}
    (hs : 0 ≤ s) (hP : μ.prob P ≤ r) (hQ : ∀ W, μ.prob (Q W) ≤ s) :
    (μ.independent μ).prob (fun p => P p.1 ∧ Q p.1 p.2) ≤ r*s := by
  rw [Law.independent_prob, mul_comm r s]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP hs)
  rw [show μ.prob P = μ.mean (fun x => bit (P x)) from rfl, ← μ.scale]
  apply μ.mono
  intro W _
  change μ.prob (fun V => P W ∧ Q W V) ≤ s * bit (P W)
  by_cases h : P W
  · rw [bit_yes h,mul_one]
    simpa only [h,true_and] using hQ W
  rw [μ.zero_prob (fun _ _ p => h p.1),bit_no h,mul_zero]

private def splitPass (w b u d : A n) (U D : Finset (Fin n)) (p : A n × A n) :=
  passes (fun W => W⁻¹) 1 (b⁻¹*d).val (graph u) D p.1 ∧
  passes (fun V => V) d.val (b*signal u p.1).val (colourPairs w) (U \ D) p.2

/-- Split into coincidences, which prescribe arrows of the signal,
and the remaining disjoint pairs of inputs for the colour test. -/
private lemma split_matches {W V : A n} (ha : a*w = w*a)
    (hd : ∀ z ∈ T, b.val z ≠ d.val z)
    (hu : U ⊆ colourHits T w (word a b u W V) V d)
    (sep : (U : Set (Fin n)).PairwiseDisjoint
      (tripleAt (b⁻¹*d).val (signal u W).val)) :
    ∃ D ∈ U.powerset, splitPass w b u d U D (W,V) := by
  let f := (b⁻¹*d).val
  let g := (signal u W).val
  let D := U.filter fun x => f x = g x
  have info (x) (hx : x ∈ U) :
      x ∈ T ∧ period w (V.val (d.val x)) = period w (V.val (b.val (g x))) := by
    obtain ⟨ht,he⟩ := mem_filter.mp (hu hx)
    change period w (V.val (d.val x)) = period w (a.val (V.val (b.val (g x)))) at he
    rw [period_commutes ha] at he
    exact ⟨ht,he⟩
  refine ⟨D,mem_powerset.mpr (filter_subset _ _),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x hx y hy e
    have hx' := (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).1
    change x = f y at e
    by_cases he : x = y
    · subst y
      exact hd _ (info x hx').1 (b.val.eq_symm_apply.mp e)
    exact disjoint_left.mp (sep hx' hy' he) (show x ∈ tripleAt f g x by simp [tripleAt])
      (show x ∈ tripleAt f g y by simp [tripleAt,e])
  · intro x hx
    exact signal_graph.mp (show (signal u W).val x = (b⁻¹*d).val x from
      (mem_filter.mp hx).2.symm)
  · intro x hx y hy e
    have hx' := (mem_sdiff.mp hx).1
    have hy' := (mem_sdiff.mp hy).1
    change d.val x = b.val (g y) at e
    have ex : f x = g y := (b.val.eq_symm_apply.mpr e.symm).symm
    by_cases he : x = y
    · subst y
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hx',ex⟩)
    exact disjoint_left.mp (sep hx' hy' he) (show f x ∈ tripleAt f g x by simp [tripleAt])
      (show f x ∈ tripleAt f g y by simp [tripleAt,ex])
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(info x (mem_sdiff.mp hx).1).2⟩

/-- Sum over the positions of the coincidences for a prescribed set U. -/
private lemma split_probability
    (hs : Spread μ (fun v => v) (2*q) (n:ℝ)⁻¹)
    (hn : 4 ≤ n) (room : 20*q ≤ n) (hu : U.card = q)
    (hc : ((colourPairs w).card:ℝ) ≤ 2/10^6*(n:ℝ)*m) (b u d : A n) :
    (μ.independent μ).prob (fun p => ∃ D ∈ U.powerset, splitPass w b u d U D p) ≤
      4*(2/(n:ℝ) + 3/10^6*(m:ℝ)/n)^q := by
  refine ((μ.independent μ).union U.powerset (splitPass w b u d U)
    (fun _ _ h => h)).trans ?_
  have bin := Finset.prod_add (fun _ : Fin n => 2/(n:ℝ))
    (fun _ => 3/10^6*(m:ℝ)/n) U
  simp only [prod_const,hu] at bin
  rw [bin, mul_sum]
  apply sum_le_sum
  intro D hD
  have ha : D.card ≤ q := (card_le_card (mem_powerset.mp hD)).trans_eq hu
  have hb : (U \ D).card ≤ q := (card_le_card sdiff_subset).trans_eq hu
  unfold splitPass
  refine (successive (by positivity : 0 ≤ 2*(3/10^6*(m:ℝ)/n)^(U \ D).card)
    (arrow_bound (f:=1) (g:=(b⁻¹*d).val) hs hn room ha u)
    (fun W => colour_bound (f:=d.val) (g:=(b*signal u W).val) hs hn room hb hc)).trans_eq ?_
  ring

/-- The false agreement bound for a single proposed restriction (equation
preceding the union over at most n restrictions in Section 8). -/
theorem wrong_right_explicit
    (hs : Spread μ (fun g => g) (2*q) (n:ℝ)⁻¹) (hn : 4 ≤ n) (room : 20*q ≤ n)
    (cut : 9*(q:ℝ) ≤ 60*L)
    (hc : ((colourPairs w).card:ℝ) ≤ 2/10^6*(n:ℝ)*m)
    (ha : a*w = w*a) (hd : ∀ z ∈ T, b.val z ≠ d.val z) (u : A n) :
    (μ.independent μ).prob (rightPass T w L a b u d) ≤
      (T.card.choose q : ℝ) * (4*(2/(n:ℝ)+3/10^6*(m:ℝ)/n)^q) := by
  rw [← card_powersetCard]
  refine (μ.independent μ).union_bound (T.powersetCard q)
    (fun U p => ∃ D ∈ U.powerset, splitPass w b u d U D p) ?_ ?_
  · rintro ⟨W,V⟩ _ h
    have size : 9*q ≤ (colourHits T w (word a b u W V) V d).card := by
      exact_mod_cast (cut.trans (show 60*L ≤
        ((colourHits T w (word a b u W V) V d).card:ℝ) from h))
    obtain ⟨U,hu,hsize,sep⟩ := disjoint_triples (b⁻¹*d).val (signal u W).val size
    exact ⟨U,mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _),hsize⟩,
      split_matches ha hd hu sep⟩
  intro U hU
  exact split_probability hs hn room (mem_powersetCard.mp hU).2 hc b u d

/-- Once b is known there are only nonloop arrows to check, for each
fixed V. The endpoints are those of Sean's exact left test. -/
theorem wrong_left_explicit
    (hs : Spread μ (fun g => g) (2*q) (n:ℝ)⁻¹) (hn : 4 ≤ n) (room : 20*q ≤ n)
    (cut : 9*(q:ℝ) ≤ 60*L) (hd : ∀ z ∈ T, a.val z ≠ d.val z) (b u : A n) :
    (μ.independent μ).prob (leftPass T L a b u d) ≤
      (T.card.choose q : ℝ) * (2*(2/(n:ℝ))^q) := by
  rw [Law.independent_swap,Law.independent_prob,← card_powersetCard]
  apply μ.cap
  intro V _
  let f := ((V*b)⁻¹).val
  let g := ((V*b)⁻¹*(a⁻¹*d)).val
  refine μ.union_bound (T.powersetCard q)
    (fun U => passes (fun W => W⁻¹) f g (graph u) U) ?_ ?_
  · intro W _ h
    have size : 9*q ≤ (leftScore T (readLeft (word a b u W V) (V*b)) d).card := by
      exact_mod_cast (cut.trans (show 60*L ≤
        ((leftScore T (readLeft (word a b u W V) (V*b)) d).card:ℝ) from h))
    have big : 3*q ≤ (matchesOn T (graph u) f g W⁻¹).card :=
      (show 3*q ≤ 9*q by omega).trans (size.trans (card_le_card (left_false hd)))
    obtain ⟨U,hU,hsep,hmatch⟩ := matches_subset big
    exact ⟨U,hU,hsep,hmatch⟩
  intro U hU
  have hc := (mem_powersetCard.mp hU).2
  simpa only [hc] using arrow_bound (f:=f) (g:=g) hs hn room hc.le u

/-- Explicit finite bound, uniform over all pieces between the two limits.
Only the upper length constraint is needed against false answers. -/
private lemma wrong_price (hn : 4 ≤ n) (hm : 1000000 ≤ m)
    (logq : log (n:ℝ) ≤ q) (ht : T.card*m ≤ 202*q*n) :
    (T.card.choose q : ℝ) * (4*(2/(n:ℝ)+3/10^6*(m:ℝ)/n)^q) ≤ 2/(n:ℝ)^2 := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have hm' : 1000000 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht' : (T.card:ℝ)*m ≤ 202*(q:ℝ)*n := by exact_mod_cast ht
  have h3 : (n:ℝ) ≤ 3^q := by
    rw [← Real.log_le_log_iff pn (by positivity), Real.log_pow]
    exact logq.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) log_three)
  have pq : 0 < q := by
    have lp : 0 < log (n:ℝ) := Real.log_pos (by linarith)
    exact Nat.cast_pos.mp (lp.trans_le logq)
  have h27 : 4*(n:ℝ)^2 ≤ 27^q := by
    refine (mul_le_mul (hn'.trans h3) (pow_le_pow_left₀ pn.le h3 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_succ', ← pow_mul, Nat.mul_comm q, pow_mul]
    norm_num
  let c := 2/(n:ℝ)+3/10^6*(m:ℝ)/n
  have pc : 0 ≤ c := by unfold c; positivity
  have base : 27*(3*(T.card:ℝ)*c) ≤ q := by
    have b : c ≤ 5/10^6*(m:ℝ)/n := by
      unfold c
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) pn.le
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 3*(T.card:ℝ)))
      (by norm_num : (0:ℝ) ≤ 27)).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ pn]
    linarith only [ht',mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) pn.le]
  rw [le_div_iff₀ (sq_pos_of_pos pn)]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^q by positivity)
  calc
    _ = (4*(n:ℝ)^2)*(((q:ℝ)^q*T.card.choose q)*c^q) := by unfold c; ring
    _ ≤ 27^q*((3*(T.card:ℝ))^q*c^q) := mul_le_mul h27
      (mul_le_mul_of_nonneg_right (q_choose _ _) (by positivity)) (by positivity) (by positivity)
    _ = (27*(3*(T.card:ℝ)*c))^q := by simp only [mul_pow]
    _ ≤ (q:ℝ)^q := pow_le_pow_left₀ (by positivity) base q
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by norm_num)

theorem wrongR
    (hs : Spread μ (fun g => g) (2*q) (n:ℝ)⁻¹) (hn : 4 ≤ n) (hm : 1000000 ≤ m)
    (room : 20*q ≤ n) (logq : log (n:ℝ) ≤ q) (cut : 9*(q:ℝ) ≤ 60*L)
    (ht : T.card*m ≤ 202*q*n) (hc : ((colourPairs w).card:ℝ) ≤ 2/10^6*(n:ℝ)*m)
    (ha : a*w = w*a) (hd : ∀ z ∈ T, b.val z ≠ d.val z) (u : A n) :
    (μ.independent μ).prob (rightPass T w L a b u d) ≤ 2/(n:ℝ)^2 :=
  (wrong_right_explicit hs hn room cut hc ha hd u).trans (wrong_price hn hm logq ht)

theorem wrongL
    (hs : Spread μ (fun g => g) (2*q) (n:ℝ)⁻¹) (hn : 4 ≤ n) (hm : 1000000 ≤ m)
    (room : 20*q ≤ n) (logq : log (n:ℝ) ≤ q) (cut : 9*(q:ℝ) ≤ 60*L)
    (ht : T.card*m ≤ 202*q*n) (hd : ∀ z ∈ T, a.val z ≠ d.val z) (b u : A n) :
    (μ.independent μ).prob (leftPass T L a b u d) ≤ 2/(n:ℝ)^2 := by
  refine (wrong_left_explicit hs hn room cut hd b u).trans
    (le_trans ?_ (wrong_price hn hm logq ht))
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
    (by positivity) (by norm_num)) (by positivity)

end Babai.Alt.Reading
end

