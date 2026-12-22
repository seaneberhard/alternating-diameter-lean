import Reduction.Pairs

/-! Section 4. The one-sided test on two distinct rows. We expose the columns
first, so the argument also covers the case of equal columns. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Row
open Classical Slot Slot.Pair

variable {n a : ℕ} {x y z w : Fin n} {W T : Finset (Fin n)} {P : Listing n a}
    {G H : Rel n (a+2)} {p : ℝ}

/-- The column is known after exposing the prefix and its label. -/
private theorem knowsColumn (H : Rel n (a+2)) (sub : univ.image P ⊆ T) (hz : z ∈ T) :
    Reads T (fun σ => col H (move σ P) (σ z)) := by
  intro σ τ agree
  have h : move σ P = move τ P := funext fun i =>
    agree (P i) (sub (mem_image_of_mem P (mem_univ i)))
  exact congrArg₂ (col H) h (agree _ hz)

private theorem exposed {F : Sym n → ℝ} (size : 2*T.card ≤ n)
    (sub : univ.image P ⊆ T) (hz : z ∈ T) (hx : x ∉ T)
    (q : Queries T F) (pos : ∀ v, 0 ≤ F v)
    (cap : ∀ Q z, ((col G Q z).card : ℝ) ≤ 30*p*n) :
    (randomPerm n).mean (fun σ => F σ * flag G P x z σ) ≤
      60*p*(randomPerm n).mean F := by
  have h := Slot.Pair.extra (p:=15*p) size hx q pos (knowsColumn G sub hz)
    (fun σ => (cap (move σ P) (σ z)).trans_eq (by ring))
  simpa only [mem_col,flag,show 4*(15*p) = 60*p by ring] using h

lemma one_upper (room : 2*(a+3) ≤ n)
    (cap : ∀ Q z, ((col G Q z).card : ℝ) ≤ 30*p*n)
    (fresh : x ∉ univ.image P) (d : x ≠ z) :
    (randomPerm n).mean (flag G P x z) ≤ 60*p := by
  let T := insert z (univ.image P)
  have size : 2*T.card ≤ n := by
    have h : (univ.image P).card ≤ a := card_image_le.trans_eq (by simp)
    have e := card_insert_le z (univ.image P)
    unfold T
    omega
  have e := exposed (P:=P) (F:=fun _ => 1) size (subset_insert _ _)
    (mem_insert_self _ _) (show x ∉ T by simp [T,d,fresh])
    (fun _ _ _ => rfl) (fun _ => zero_le_one) cap
  simpa only [one_mul,Law.const,mul_one] using e

/-- Neither a separation of the two columns nor their disjointness from
the prefix is required. Each exposed set has at most a+3 letters. -/
theorem two_upper (room : 2*(a+3) ≤ n) (hp : 0 ≤ p)
    (capG : ∀ Q z, ((col G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((col H Q z).card : ℝ) ≤ 30*p*n)
    (fresh : Slot.Good P x y W) (hx : x ∉ W) (hy : y ∉ W) (d : x ≠ y)
    (hz : z ∈ W) (hw : w ∈ W) :
    (randomPerm n).mean (fun σ => flag G P x z σ * flag H P y w σ) ≤ (60*p)^2 := by
  let T := insert w (Slot.Pair.pins P x z)
  have size : 2*T.card ≤ n := by
    have h := pin_card P x z
    have e := card_insert_le w (Slot.Pair.pins P x z)
    unfold T
    omega
  have xz : x ≠ z := fun e => hx (e.symm ▸ hz)
  have yz : y ≠ z := fun e => hy (e.symm ▸ hz)
  have yw : y ≠ w := fun e => hy (e.symm ▸ hw)
  have free : y ∉ T := by simp [T,Slot.Pair.pins,yz,yw,d.symm,fresh.right]
  have sub : univ.image P ⊆ T := fun _ h =>
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))
  have uses : Queries T (flag G P x z) := fun σ τ e =>
    flag_query G P x z σ τ (fun _ h => e _ (mem_insert_of_mem h))
  rw [sq]
  exact (exposed size sub (mem_insert_self w _) free uses (flag_pos G P x z) capH).trans
    (mul_le_mul_of_nonneg_left (one_upper room capG fresh.left xz) (by positivity))

theorem pair_upper (room : 2*(a+3) ≤ n) (hp : 0 ≤ p)
    (capG : ∀ Q z, ((col G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((col H Q z).card : ℝ) ≤ 30*p*n)
    (good : Slot.Good P x y W) (hx : x ∉ W) (hy : y ∉ W) (d : x ≠ y) :
    (randomPerm n).mean (fun σ => Slot.Pair.hits G W x P σ * Slot.Pair.hits H W y P σ) ≤
      3600*(W.card*p)^2 := by
  let μ := randomPerm n
  simp only [Slot.Pair.hits,sum_mul]
  simp only [mul_sum]
  rw [μ.linear_sum W (fun z σ => ∑ w ∈ W, flag G P x z σ * flag H P y w σ)]
  have upper (z : Fin n) (hz : z ∈ W) :
      μ.mean (fun σ => ∑ w ∈ W, flag G P x z σ * flag H P y w σ) ≤
        W.card • ((60*p)^2) := by
    rw [μ.linear_sum W (fun w σ => flag G P x z σ * flag H P y w σ)]
    exact sum_le_card_nsmul W _ _ fun w hw => two_upper room hp capG capH good hx hy d hz hw
  refine (sum_le_card_nsmul W _ _ upper).trans_eq ?_
  rw [nsmul_eq_mul,nsmul_eq_mul]
  ring

variable [NeZero n]

lemma one_lower (valid : ∀ Q, G Q → Function.Injective Q)
    (mass : p ≤ (lists n (a+2)).prob G)
    (fresh : Function.Injective (put z (put x P))) :
    p ≤ (randomPerm n).mean (flag G P x z) := by
  have e : (randomPerm n).mean (flag G P x z) * (lists n (a+2)).prob Function.Injective =
      (lists n (a+2)).prob G := by
    have h := orbit_identity fresh (bits G)
    simp only [put_move] at h
    refine h.trans ?_
    apply Law.congr
    intro Q _
    by_cases b : G Q
    · rw [bit_yes (valid _ b),one_mul]
      rfl
    rw [bits,bit_no b,mul_zero]
  rw [←e] at mass
  exact mass.trans (mul_le_of_le_one_right
    ((randomPerm n).lower _ _ (fun σ _ => flag_pos G P x z σ))
    (Law.prob_le_one _ _))

lemma single_lower (valid : ∀ Q, G Q → Function.Injective Q)
    (mass : p ≤ (lists n (a+2)).prob G)
    (good : Slot.Good P x y W) (hx : x ∉ W) :
    (live P W).card*p ≤ (randomPerm n).mean (Slot.Pair.hits G W x P) := by

  unfold Slot.Pair.hits
  rw [(randomPerm n).linear_sum W (fun z σ => flag G P x z σ)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show live P W ⊆ W from sdiff_subset)
    (fun z _ _ => (randomPerm n).lower (flag G P x z) 0 (fun σ _ => flag_pos _ _ _ _ _)))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun z hz => one_lower valid mass (fresh_live good.inj good.left hx hz)

lemma signal (room : 2*(a+3) ≤ n) (hp : 0 ≤ p)
    (valid : ∀ Q, G Q → Function.Injective Q) (mass : p ≤ (lists n (a+2)).prob G)
    (capG : ∀ Q z, ((col G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((col H Q z).card : ℝ) ≤ 30*p*n)
    (good : Slot.Good P x y W) (hx : x ∉ W) (hy : y ∉ W) (d : x ≠ y) :
    (live P W).card*p - 3600*(W.card*p)^2 ≤
      (randomPerm n).mean (fun σ => Slot.Pair.hits G W x P σ * (1 - Slot.Pair.hits H W y P σ)) := by
  simp only [mul_sub,mul_one,Law.mean_sub]
  exact sub_le_sub (single_lower valid mass good hx) (pair_upper room hp capG capH good hx hy d)

/-- Direct interface with the older Slot.Good predicate, which allows up to
half the columns to be lost. -/
theorem good_signal (room : 2*(a+3) ≤ n) (hp : 0 ≤ p)
    (valid : ∀ Q, G Q → Function.Injective Q) (mass : p ≤ (lists n (a+2)).prob G)
    (capG : ∀ Q z, ((col G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((col H Q z).card : ℝ) ≤ 30*p*n)
    (small : W.card*p ≤ 1/10^10) (good : Slot.Good P x y W)
    (hx : x ∉ W) (hy : y ∉ W) (d : x ≠ y) :
    1/10 * (W.card*p) ≤
      (randomPerm n).mean (fun σ => Slot.Pair.hits G W x P σ * (1 - Slot.Pair.hits H W y P σ)) := by
  have b : (W.card:ℝ) ≤ 2*(live P W).card := by exact_mod_cast live_low good
  have c : 0 ≤ (W.card:ℝ)*p := by positivity
  refine le_trans ?_ (signal room hp valid mass capG capH good hx hy d)
  linarith only [mul_le_mul_of_nonneg_right b hp,mul_le_mul_of_nonneg_right small c,c]

def entries4 (Q : Grid (Fin n) a 4) (i : Fin a × Fin 4) : Fin n := Q i.1 i.2

def GoodPool (Q : Grid (Fin n) a 4) (x y : Fin n) (W : Finset (Fin n)) : Prop :=
  Slot.Good (entries4 Q) x y W ∧ 10*(W ∩ univ.image (entries4 Q)).card ≤ W.card

/-- The sharper threshold of the reading version. For every selection,
at least nine tenths of the columns still contribute. -/
theorem pool_signal (room : 2*(a+3) ≤ n) (hp : 0 ≤ p)
    (valid : ∀ Q, G Q → Function.Injective Q) (mass : p ≤ (lists n (a+2)).prob G)
    (capG : ∀ Q z, ((col G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((col H Q z).card : ℝ) ≤ 30*p*n)
    (small : W.card*p ≤ 1/10^10) {Q : Grid (Fin n) a 4} (good : GoodPool Q x y W)
    (hx : x ∉ W) (hy : y ∉ W) (d : x ≠ y) :
    8/10 * (W.card*p) ≤ (flat (Pick a 4)).mean (fun I =>
      (randomPerm n).mean (fun σ => Slot.Pair.hits G W x (view I Q) σ * (1-Slot.Pair.hits H W y (view I Q) σ))) := by
  apply Law.lower
  intro I _
  have hg : Slot.Good (view I Q) x y W :=
    good.1.pull (fun i => (i,I i)) (fun _ _ e => congrArg Prod.fst e)
  have sub : univ.image (view I Q) ⊆ univ.image (entries4 Q) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ (i,I i))
  have few := card_le_card (inter_subset_inter_left sub (s:=W))
  have b : 9*(W.card:ℝ) ≤ 10*(live (view I Q) W).card := by
    have h := card_sdiff_add_card_inter W (univ.image (view I Q))
    have f := good.2
    exact_mod_cast (show 9*W.card ≤ 10*(live (view I Q) W).card by unfold live; omega)
  have c : 0 ≤ (W.card:ℝ)*p := by positivity
  refine le_trans ?_ (signal room hp valid mass capG capH hg hx hy d)
  linarith only [mul_le_mul_of_nonneg_right b hp,mul_le_mul_of_nonneg_right small c,c]

private lemma pool_loss (I : Type) [Fintype I] [DecidableEq I] (W : Finset (Fin n)) :
    (flat (I → Fin n)).prob (fun P => W.card < 10*(W ∩ univ.image P).card) ≤
      10*(Fintype.card I:ℝ)*(n:ℝ)⁻¹ := by
  let ν := flat (I → Fin n)
  rcases W.eq_empty_or_nonempty with e|ne
  · rw [e]
    simp only [card_empty,empty_inter,mul_zero,lt_self_iff_false,Law.prob,bit_no
      (show ¬ False from id),Law.const]
    positivity
  have p : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  have h := ν.markov (f:=fun P => 10*((W.filter fun x => x ∈ univ.image P).card:ℝ))
    (P:=fun P => W.card < 10*(W ∩ univ.image P).card) (r:=W.card)
    (fun _ _ => by positivity) (fun P _ c => by
      rw [show W.filter (fun x => x ∈ univ.image P) = W ∩ univ.image P by ext;simp]
      exact_mod_cast c.le)
  rw [ν.scale,ν.mean_count W (fun x P => x ∈ univ.image P)] at h
  have b := sum_le_card_nsmul W _ _ (fun x _ => hit_label I x)
  rw [nsmul_eq_mul] at b
  apply le_of_mul_le_mul_left _ p
  exact h.trans ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by ring))

theorem pool_exception (hn : Large n) (ha : a ≤ Boot.first n) (x y : Fin n)
    (W : Finset (Fin n)) :
    (flat (Grid (Fin n) a 4)).prob (fun Q => ¬GoodPool Q x y W) ≤
    exp (-log (n:ℝ)/2) := by
  let I := Fin a × Fin 4
  let bad (P : I → Fin n) := ¬(Slot.Good P x y W ∧ 10*(W ∩ univ.image P).card ≤ W.card)
  have e : (flat (Grid (Fin n) a 4)).prob (fun Q => ¬GoodPool Q x y W) =
      (flat (I → Fin n)).prob bad :=
    flat_change (Equiv.curry _ _ _).symm (fun P => bit (bad P))
  rw [e]
  refine (Law.split_le _ (P:=fun P => ¬Slot.Good P x y W) (Q:=fun P => W.card < 10*(W ∩ univ.image P).card)
    (T:=bad) ?_).trans ?_
  · intro P _ h
    exact or_iff_not_imp_left.mpr (fun hg => lt_of_not_ge (fun hf => h ⟨not_not.mp hg,hf⟩))
  refine (add_le_add (good_bound I x y W) (pool_loss I W)).trans ?_
  have l := hn.plus
  have pn := hn.pos
  have m : (Fintype.card I:ℝ) ≤ log (n:ℝ)^6 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    have u := (Nat.cast_le.mpr (ha.trans (Boot.first_stage hn).top)).trans hn.start_le
    linarith only [u,mul_le_mul_of_nonneg_right hn.log (show 0 ≤ log (n:ℝ)^5 by positivity)]
  have y1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  rw [←add_mul]
  have z1 : (Fintype.card I:ℝ)^2 + 4*(Fintype.card I:ℝ) + 10*Fintype.card I ≤ log (n:ℝ)^13 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) m 2,m,
      pow_le_pow_right₀ y1 (show 6 ≤ (12:ℕ) by decide),mul_le_mul_of_nonneg_right hn.L
        (show 0 ≤ log (n:ℝ)^12 by positivity)]
  refine (mul_le_mul_of_nonneg_right z1 (inv_nonneg.mpr pn.le)).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity)
    (by positivity),log_pow,log_inv,log_exp]
  push_cast
  linarith only [hn.small,hn.ll]

end Babai.Alt.Reading.Row
end


