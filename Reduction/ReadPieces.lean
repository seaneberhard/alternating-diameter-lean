import Reduction.Compression

/-! Consecutive cycle pieces and the two true restriction tests of §8. -/
noncomputable section
open Finset Real Equiv
namespace Babai.Alt.Reading
variable {n t k m N : ℕ} {w : A n} {T D : Finset (Fin n)}

def sameColour (w : A n) :=
  (univ : Finset (Fin n × Fin n)).filter fun x => period w x.1 = period w x.2

def colourScore (T : Finset (Fin n)) (w Z V d : A n) :=
  T.filter fun z => period w (V.val (d.val z)) = period w (Z.val z)

def testR (T : Finset (Fin n)) (w : A n) (L : ℝ) (a b u d : A n) (p : A n × A n) : Prop :=
  60*L ≤ ((colourScore T w (word a b u p.1 p.2) p.2 d).card:ℝ)

def testL (T : Finset (Fin n)) (L : ℝ) (a b u d : A n) (p : A n × A n) : Prop :=
  60*L ≤ ((leftScore T (readLeft (word a b u p.1 p.2) (p.2*b)) d).card:ℝ)

/- Lemma 8.6. The product of at most a million lengths fixes the union of their
classes (Family.few_colours). Hence all classes larger than m/10^6
together have at most m letters (Family.few_heavy). Here both large
and small classes count as matches. -/
theorem sameColour_bound (h : Family w N m) (hn : 0 < n)
    (hcap : n^1000000 ≤ N) (hm : 1000000*m ≤ n) :
    ((sameColour w).card:ℝ) ≤ 2/10^6*(n:ℝ)*m := by
  let H := heavy w 1000000 m
  have sub : sameColour w ⊆ H ×ˢ H ∪ light w m := by
    rintro ⟨x,y⟩ hxy
    have e : period w x = period w y := (mem_filter.mp hxy).2
    by_cases hx : x ∈ H
    · have hy : y ∈ H := by simpa [H,heavy,← e] using hx
      exact mem_union_left _ (mem_product.mpr ⟨hx,hy⟩)
    exact mem_union_right _ (mem_light.mpr ⟨hx,e⟩)
  have hb : H.card ≤ m := h.few_heavy hn (by decide) hcap
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at a
  have b : 1000000 * (sameColour w).card ≤ n*m+n*m := by
    refine (Nat.mul_le_mul_left _ a).trans ?_
    rw [mul_add,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hb).trans hm) hb)
      (light_le w m)
  have c : 1000000 * ((sameColour w).card:ℝ) ≤ (n:ℝ)*m + (n:ℝ)*m := by exact_mod_cast b
  linarith only [c]

theorem colour_squares (h : Family w N m) (hn : 0 < n)
    (hcap : n^1000000 ≤ N) (hm : 1000000*m ≤ n) :
    ∑ d ∈ Icc 1 n, ((colour w d).card:ℝ)^2 ≤ 2/10^6*(n:ℝ)*m := by
  let C := fun d => colour w d ×ˢ colour w d
  have dis : (↑(Icc 1 n) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ ha hb =>
      ne ((mem_colour.mp (mem_product.mp ha).1).symm.trans
        (mem_colour.mp (mem_product.mp hb).1))
  have eq : (Icc 1 n).biUnion C = sameColour w := by
    ext ⟨x,y⟩
    simp only [C,mem_biUnion,mem_product,mem_colour,sameColour,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨d,_,a,b⟩
      exact a.trans b.symm
    intro e
    exact ⟨_,mem_Icc.mpr ⟨period_pos w x,period_le w x⟩,rfl,e.symm⟩
  have a := sameColour_bound h hn hcap hm
  rw [← eq,card_biUnion dis] at a
  simpa only [C,card_product,Nat.cast_sum,Nat.cast_mul,sq] using a

private def Packed (w : A n) (t : ℕ) (D : Finset (Fin n)) : Prop :=
  ∃ Q : Finset (Finset (Fin n)), (Q : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    Q.biUnion id = D ∧ ∀ P ∈ Q, t ≤ P.card ∧ P.card ≤ 2*t ∧
      ∃ x : Fin n, P = segment w x P.card

private theorem packed_union (h : Packed w t T) (e : Packed w t D) (dis : Disjoint T D) :
    Packed w t (T ∪ D) := by
  obtain ⟨Q,hQ,rfl,bQ⟩ := h
  obtain ⟨R,hR,rfl,bR⟩ := e
  have cross {P P' : Finset (Fin n)} (hp : P ∈ Q) (hp' : P' ∈ R) : Disjoint P P' :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp dis
      (mem_biUnion.mpr ⟨P,hp,hx⟩) (mem_biUnion.mpr ⟨P',hp',hy⟩)
  refine ⟨Q ∪ R, ?_,by rw [union_biUnion],fun P hp => (mem_union.mp hp).elim (bQ P) (bR P)⟩
  intro P hp P' hp' ne
  rcases mem_union.mp hp with hP|hP <;> rcases mem_union.mp hp' with hP'|hP'
  · exact hQ hP hP' ne
  · exact cross hP hP'
  · exact (cross hP' hP).symm
  · exact hR hP hP' ne

private theorem shift_add (x : Fin n) (i j : ℕ) :
    (w^(i+j)).val x = (w^j).val ((w^i).val x) := by
  rw [add_comm,pow_add]; rfl

private theorem pack_segment (ht : 0 < t) (x : Fin n) (s : ℕ) (lo : t ≤ s)
    (hi : s ≤ period w x) : Packed w t (segment w x s) := by
  induction s using Nat.strong_induction_on generalizing x with
  | h s ih =>
    by_cases small : s ≤ 2*t
    · refine ⟨{segment w x s},by simp,by simp,?_⟩
      intro P hp
      rw [mem_singleton.mp hp,segment_card hi]
      exact ⟨lo,small,x,rfl⟩
    let y := (w^t).val x
    have split : segment w x s = segment w x t ∪ segment w y (s-t) := by
      ext z
      simp only [mem_union,mem_segment]
      constructor
      · rintro ⟨i,hi',rfl⟩
        by_cases i0 : i < t
        · exact .inl ⟨_,i0,rfl⟩
        exact .inr ⟨i-t,by omega,(shift_add (w:=w) x t (i-t)).symm.trans
          (by rw [Nat.add_sub_of_le (by omega : t ≤ i)])⟩
      rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
      · exact ⟨i,by omega,rfl⟩
      exact ⟨t+i,by omega,shift_add x t i⟩
    have left := lo.trans hi
    have right : s-t ≤ period w y := by unfold y; rw [period_shift]; omega
    rw [split]
    refine packed_union (ih t (by omega) x le_rfl left)
      (ih (s-t) (by omega) y (by omega) right) ?_
    apply card_union_eq_card_add_card.mp
    rw [← split,segment_card hi,segment_card left,segment_card right]
    omega

private theorem pack_cycles (ht : 0 < t) (D : Finset (Fin n))
    (long : ∀ x ∈ D, t ≤ period w x)
    (closed : ∀ x ∈ D, ∀ i : ℕ, (w^i).val x ∈ D) : Packed w t D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,by simp,by simp,by simp⟩
    let C := segment w x (period w x)
    have sub : C ⊆ D := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_segment.mp hz
      exact closed x hx a
    have back (y : Fin n) (i : ℕ) (hy : (w^i).val y ∈ C) : y ∈ C := by
      obtain ⟨a,_,e⟩ := mem_segment.mp hy
      let b := period w y - i % period w y
      have ret : (w^(i+b)).val y = y := by
        have r : (w^(i % period w y)).val y = (w^i).val y :=
          period_congr (by unfold Nat.ModEq; rw [Nat.mod_mod])
        rw [shift_add,← r,← shift_add,show i % period w y + b = period w y from
          Nat.add_sub_of_le (Nat.mod_lt _ (period_pos w y)).le]
        exact period_dvd.mpr dvd_rfl
      refine mem_segment.mpr ⟨(a+b) % period w x,Nat.mod_lt _ (period_pos w x),?_⟩
      have mod : (w^((a+b) % period w x)).val x = (w^(a+b)).val x :=
        period_congr (by unfold Nat.ModEq; rw [Nat.mod_mod])
      rw [mod,shift_add,e,← shift_add,ret]
    have ne : C.Nonempty := ⟨x,mem_segment.mpr ⟨0,period_pos w x,by simp⟩⟩
    have rest := ih (D \ C) (sdiff_ssubset sub ne)
      (fun y hy => long y (mem_sdiff.mp hy).1) (fun y hy i =>
        mem_sdiff.mpr ⟨closed y (mem_sdiff.mp hy).1 i,fun h' => (mem_sdiff.mp hy).2 (back y i h')⟩)
    have union := packed_union rest (pack_segment ht x _ (long x hx) le_rfl)
      (disjoint_left.mpr fun _ h' => (mem_sdiff.mp h').2)
    rwa [sdiff_union_of_subset sub] at union

theorem split_pieces (w : A n) (ht : 0 < t) :
    ∃ Q : Finset (Finset (Fin n)), (Q : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      Q.biUnion id = (shortCycles w t)ᶜ ∧ ∀ P ∈ Q, t ≤ P.card ∧ P.card ≤ 2*t ∧
        ∃ x : Fin n, P = segment w x P.card := by
  apply pack_cycles ht
  · simp [shortCycles]
  intro x hx i
  simp only [mem_compl,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx ⊢
  rw [period_shift]
  exact hx

theorem piece_restrictions (U : Finset (A n)) (hc : ∀ a ∈ U, a*w = w*a)
    (ht : T.Nonempty) (hs : ∃ x : Fin n, T = segment w x T.card) :
    (U.image (fun a => fun z : T => a.val z)).card ≤ n ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ T, ∀ y ∈ T, a.val x = b.val x ↔ a.val y = b.val y := by
  obtain ⟨z,hz⟩ := hs
  have same {a b : A n} (ha : a ∈ U) (hb : b ∈ U) {x : Fin n} (hx : x ∈ T) :
      a.val x = b.val x ↔ a.val z = b.val z :=
    segment_agree (hc a ha) (hc b hb) (show x ∈ segment w z T.card by rwa [← hz])
  refine ⟨?_,fun a ha b hb x hx y hy => (same ha hb hx).trans (same ha hb hy).symm⟩
  obtain ⟨x,hx⟩ := ht
  refine le_trans (b := (univ : Finset (Fin n)).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun f : T → Fin n => f ⟨x,hx⟩) (fun _ _ => mem_univ _)
  intro f hf g hg hfg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
  exact funext fun y => (same ha hb y.property).mpr ((same ha hb hx).mp hfg)

variable {L ε : ℝ} {B : Finset (A n)} {μ : Law B} {a b u : A n}

private theorem hit_price (hn : 2 ≤ n) (he' : ε ≤ (n:ℝ)⁻¹) (x : ℝ) :
    x^2*((1+ε)*(n.descFactorial 2:ℝ)⁻¹) ≤ (1+4/(n:ℝ))*(x/n)^2 := by
  have one : 1 ≤ n := by omega
  have nr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have he : ε * n ≤ 1 := by rwa [← le_div_iff₀ np,one_div]
  rw [show (n.descFactorial 2:ℝ) = ((n:ℝ)-1)*n by
        rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub one]
        simp,div_pow,div_eq_mul_inv (x^2),mul_left_comm (1+4/(n:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by nlinarith) (by positivity)]
  have eq : (1+4/(n:ℝ))*((n-1)*n) = ((n:ℝ)+4)*(n-1) := by field_simp
  rw [eq]
  nlinarith only [nr,mul_le_mul_of_nonneg_right he np.le]

theorem true_hits (hn : 2 ≤ n) (hk : 2 ≤ k) (h : Spread μ (fun g => g) k ε)
    (he : 0 ≤ ε) (he' : ε ≤ (n:ℝ)⁻¹) (hl : 0 < L)
    (many : 100*L ≤ T.card*D.card/(n:ℝ)) (f : Perm (Fin n)) :
    μ.prob (fun W => ((hits T D f W⁻¹).card:ℝ) < 60*L) ≤ 1/L := by
  let z := T.card*D.card/(n:ℝ)
  let X := fun W : A n => ((hits T D f W⁻¹).card:ℝ)
  have nr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have zp : 0 < z := lt_of_lt_of_le (by positivity) many
  have zn : z ≤ n := by
    have le (P : Finset (Fin n)) : (P.card:ℝ) ≤ n := by
      exact_mod_cast (show P.card ≤ n by simpa using card_le_univ P)
    exact (div_le_iff₀ np).mpr (mul_le_mul (le T) (le D) (by positivity) np.le)
  have e1 : ε ≤ 1 := he'.trans (inv_le_one_of_one_le₀ (by linarith))
  have ez : ε*z ≤ 1 :=
    (mul_le_mul he' zn zp.le (by positivity)).trans_eq (inv_mul_cancel₀ np.ne')
  have c4 : 4/(n:ℝ)*z ≤ 4 :=
    (mul_le_mul_of_nonneg_left zn (by positivity)).trans_eq (div_mul_cancel₀ _ np.ne')
  have low : (1-ε)*z ≤ μ.mean X := h.inverse.first_lower (by omega) T D f
  have hi : μ.mean (fun W => X W ^ 2) ≤ (1+ε)*z + (1+4/(n:ℝ))*z^2 :=
    (h.inverse.second_upper hk he T D f).trans (add_le_add le_rfl (hit_price hn he' _))
  have point (W : A n) : (2*z/5)^2 * bit (X W < 60*L) ≤ X W ^2 - 2*z*X W + z^2 := by
    by_cases hw : X W < 60*L
    · rw [bit_yes hw,mul_one]
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*z/5)
        (show 2*z/5 ≤ z-X W by change 100*L ≤ z at many; linarith only [hw,many]) 2]
    rw [bit_no hw,mul_zero]
    nlinarith only [sq_nonneg (X W-z)]
  have charge := μ.mono (fun W _ => point W)
  rw [μ.scale,μ.mean_add (fun W => X W ^2 - 2*z*X W) (fun _ => z^2),
    μ.mean_sub (fun W => X W ^2) (fun W => 2*z*X W),μ.scale,μ.const] at charge
  refine le_of_mul_le_mul_left (charge.trans ?_) (by positivity : 0 < (2*z/5)^2)
  refine le_trans (b := 8*z) ?_ ?_
  · linarith only [hi,mul_le_mul_of_nonneg_left low zp.le,
      mul_le_mul_of_nonneg_right e1 zp.le,mul_le_mul_of_nonneg_right ez zp.le,
      mul_le_mul_of_nonneg_right c4 zp.le]
  rw [show (2*z/5)^2 * (1/L) = (2*z/5)^2 / L by ring,le_div_iff₀ hl]
  change 100*L ≤ z at many
  nlinarith only [mul_le_mul_of_nonneg_left many zp.le,sq_nonneg z]

theorem true_testR (hn : 2 ≤ n) (hk : 2 ≤ k) (h : Spread μ (fun g => g) k ε)
    (he : 0 ≤ ε) (he' : ε ≤ (n:ℝ)⁻¹) (hl : 0 < L)
    (many : 100*L ≤ T.card*(fixed u).card/(n:ℝ)) (ha : a*w = w*a) :
    (μ.independent μ).prob (fun p => ¬ testR T w L a b u b p) ≤ 1/L := by
  rw [Law.independent_swap,Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) (true_hits hn hk h he he' hl many 1)
  intro W _ hw
  change ¬ 60*L ≤ ((colourScore T w (word a b u W V) V b).card:ℝ) at hw
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (lt_of_not_ge hw)
  intro x hx
  have fix : (signal u W).val x = x := signal_fixed.mpr (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp hx).1,?_⟩
  change period w (V.val (b.val x)) = period w (a.val (V.val (b.val ((signal u W).val x))))
  rw [fix,period_commutes ha]

theorem true_testL (hn : 2 ≤ n) (hk : 2 ≤ k) (h : Spread μ (fun g => g) k ε)
    (he : 0 ≤ ε) (he' : ε ≤ (n:ℝ)⁻¹) (hl : 0 < L)
    (many : 100*L ≤ T.card*(fixed u).card/(n:ℝ)) :
    (μ.independent μ).prob (fun p => ¬ testL T L a b u a p) ≤ 1/L := by
  rw [Law.independent_swap,Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) (true_hits hn hk h he he' hl many ((V*b)⁻¹).val)
  intro W _ hw
  change ¬ 60*L ≤ ((leftScore T (readLeft (word a b u W V) (V*b)) a).card:ℝ) at hw
  rw [left_true] at hw
  exact lt_of_not_ge hw

end Babai.Alt.Reading
end

