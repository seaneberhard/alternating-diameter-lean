import Faster.Train

/-! Sample shifts in [0,N) and count tickets using exactly this interval.
The period estimate only needs one whole orbit for each ordered pair.
Adapted from Reduction.Prediction, Quantitative.Periods, Improved.Packets,
Thirteen.Success and Faster.Train. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Diameter250.Faster.Independent.TrimForecast
open Classical Babai.Alt.Decoder.Two

variable {n N u m d : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t H s : ℝ} {g X V : A n} {x : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

abbrev drawsN (B : Finset (A n)) (F : Finset (Fin n)) (u N : ℕ) :=
  (B ×ˢ pool F u) ×ˢ range N

lemma canDraw (hb : B.Nonempty) (hf : F.Nonempty) (u : ℕ) (pos : 0 < N) :
    (drawsN B F u N).Nonempty :=
  (hb.product (pool_ready hf u)).product (nonempty_range_iff.mpr pos.ne')

abbrev runN (hb : B.Nonempty) (hf : F.Nonempty) (u m : ℕ) (pos : 0 < N) :=
  Law.uniform (pool_ready (canDraw hb hf u pos) m)

lemma independentTests (hb : B.Nonempty) (hf : (colour g d).Nonempty) (l : Look n u)
    (m : ℕ) (pos : 0 < N) (x z : Fin n) :
    (runN hb hf u m pos).prob (fun v => agrees g l v x z) =
      (Law.uniform (canDraw hb hf u pos)).prob (fun v => allows g l v x z) ^ m := by
  simpa only [agrees,prod_const,card_univ,Fintype.card_fin] using
    Law.uniform_iid (canDraw hb hf u pos) (fun _ : Fin m => fun v => allows g l v x z)

lemma missesN (h : Trained hb hf l W t) (pos : 0 < N) :
    ∑ x ∈ colour g d, (Law.uniform (canDraw hb hf u pos)).prob
      (fun v => ¬allows g l v x x) ≤ (colour g d).card * t := by
  have hn : (range N).Nonempty := nonempty_range_iff.mpr pos.ne'
  have hp : 0 < ((colour g d).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hf)
  have e (v : Sample n u) (b : ℕ) :
      ∑ x ∈ colour g d, bit (¬allows g l (v,b) x x) =
        (colour g d).card * (Law.uniform hf).prob (fun x => ¬hit l v x) := by
    have a := Law.reindex_uniform hf (g^b).val (fun x hx => mem_colour.mpr
      ((period_shift _ _ _).trans (mem_colour.mp hx))) (g^b).val.injective.injOn
        (fun x => bit (¬hit l v x))
    rw [Law.prob,← a]
    change _ = ((colour g d).card:ℝ) * (((colour g d).card:ℝ)⁻¹ *
      (∑ x ∈ colour g d, bit (¬allows g l (v,b) x x)))
    rw [mul_inv_cancel_left₀ hp.ne']
  simp only [Law.prob]
  rw [← Law.linear_sum _ _ (fun x v => bit (¬allows g l v x x)),
    Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  simp_rw [e,Law.const]
  rw [Law.scale]
  exact mul_le_mul_of_nonneg_left h.2 hp.le

lemma orbitWeight (hn : (range N).Nonempty)
    (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W)
    (T : Fin n → Finset (Fin n)) (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (Law.uniform hn).prob (success g x z T) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have pd : 0 < d := (mem_colour.mp hx) ▸ period_pos g x
  have ip : 0 < (index g d z:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp (index_info pd g z).1).1
  let l := (period g x).lcm (period g z)
  have h : l ≤ N := covers x z
  have a : ((↑(N/l):ℝ)+1)*l ≤ ↑(N:ℕ)*2 := by
    rw [add_mul,one_mul,← Nat.cast_mul]
    have t : N/l*l ≤ N := Nat.div_mul_le_self _ _
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr t,Nat.cast_le (α:=ℝ) |>.mpr h]
  change ((range N).card:ℝ)⁻¹ * (∑ b ∈ range N, bit (success g x z T b)) ≤ _
  rw [bit_sum _ (success g x z T),inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn)),
    card_range,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ ip]
  refine (mul_le_mul_of_nonneg_right (block_count g x z N T hT) ip.le).trans ?_
  have s := mul_le_mul_of_nonneg_right a hw.le
  rw [show (l:ℝ) = period g z * (index g d z:ℝ) by rw [← Nat.cast_mul,index_eq hx]] at s
  linarith only [s]

section Training
variable (h : Trained hb hf l W t) (pos : 0 < N)
  (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
include h pos covers

lemma allowanceN (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W) :
    (Law.uniform (canDraw hb hf u pos)).prob (fun v => allows g l v x z) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have hn : (range N).Nonempty := nonempty_range_iff.mpr pos.ne'
  rw [Law.prob,Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  exact (Law.uniform _).cap _ _ fun v _ => orbitWeight hn covers hx z hw
    (fun y => l v.2 (outcome v) (v.1.val y)) (fun _ => h.1 _ _ _)

lemma fixedOutput (hw : 0 < W) (z : Fin n) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => agrees g l v x z) ≤
      (2*W*(index g d z:ℝ)⁻¹) * W := by
  let μ := Law.uniform (canDraw hb hf u pos)
  let R := 2*W*(index g d z:ℝ)⁻¹
  have mass : ∑ x ∈ colour g d, μ.prob (fun v => allows g l v x z) ≤ W := by
    simp only [Law.prob]
    rw [← Law.linear_sum _ _ (fun x v => bit (allows g l v x z))]
    exact μ.cap _ _ fun v _ => h.width v z
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (show 0 ≤ R by unfold R;positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [independentTests,sq]
  exact mul_le_mul_of_nonneg_right
    (allowanceN h pos covers hx z hw) (Law.prob_nonneg _ _)

lemma pairsN (p : Peak g d) (hw : 0 < W) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).mean (fun v => ((options g l v x).card:ℝ)) ≤
      (colour g d).card * (2*W^2*(1+log (n:ℝ))*Factors.count d) := by
  have e (x : Fin n) :
      (runN hb hf u 2 pos).mean (fun v => ((options g l v x).card:ℝ)) =
      ∑ z, (runN hb hf u 2 pos).prob (fun v => agrees g l v x z) :=
    Law.mean_count _ _ (fun z v => agrees g l v x z)
  simp_rw [e]
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => fixedOutput h pos covers hw z)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (index_sum p)
    (by positivity : 0 ≤ 2*W)) hw.le).trans_eq (by ring)

end Training

def labelsN (N : ℕ) (S : Finset (A n)) (r : ℝ) (u : ℕ) : Finset (Label n u) :=
  range N ×ˢ ball S (4*r) ×ˢ pool (univ : Finset (Fin n)) u

def ticketsN (N : ℕ) (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (u : ℕ) :
    Finset (Ticket n u) :=
  (labelsN N S r u).biUnion fun j =>
    (trainingLists S r F j).image fun D => ((D,j.1),j.2)

lemma actual_ticket (hr : 0 ≤ r) (powers : ShortPowers S r g N)
    (hv : V ∈ ball S r) (hx : X ∈ ball S r) {v : Trial n u}
    (h : v ∈ drawsN (ball S r) F u N) :
    make g (X⁻¹*V) v ∈ ticketsN N S r F u := by
  let a := make g (X⁻¹*V) v
  let j : Label n u := (a.1.2,a.2)
  have la : j ∈ labelsN N S r u := by
    obtain ⟨h,he⟩ := mem_product.mp h
    obtain ⟨hy,_⟩ := mem_product.mp h
    have p : g^v.2 ∈ ball S r := by
      rcases (Nat.zero_le v.2).eq_or_lt with e|p
      · rw [← e,pow_zero]
        exact one_ball _ _
      exact powers _ p (mem_range.mp he).le
    refine mem_product.mpr ⟨he,mem_product.mpr ⟨?_,pool_mem.mpr (fun _ => mem_univ _)⟩⟩
    have left := mem_ball_mul hr hr hy p
    have right := mem_ball_inv (mem_ball_mul hr hr (mem_ball_inv hx) hv)
    exact ball_mono (by linarith : r+r+(r+r) ≤ 4*r)
      (mem_ball_mul (by positivity) (by positivity) left right)
  refine mem_biUnion.mpr ⟨j,la,mem_image.mpr ⟨v.1.2,?_,rfl⟩⟩
  obtain ⟨hy,hd⟩ := mem_product.mp (mem_product.mp h).1
  refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1.1⁻¹,(mem_ball_inv hy),?_⟩,pool_mem.mp hd⟩
  have eq : j.2.1 * ((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1 := by
    change (v.1.1*g^v.2*(X⁻¹*V)⁻¹)*((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1
    group
  funext i
  change v.1.1.val.symm ((j.2.1*((X⁻¹*V)*(g^v.2)⁻¹)).val (v.1.2 i)) = v.1.2 i
  rw [eq]
  exact v.1.1.val.symm_apply_apply _

lemma count_ticketsN (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J) :
    ((ticketsN N S r F u).card:ℝ) ≤ (N:ℝ) * (((ball S (4*r)).card:ℝ) * n^u) * J := by
  let b (j : Label n u) := (trainingLists S r F j).image fun D => ((D,j.1),j.2)
  have k (j : Label n u) : ((b j).card:ℝ) ≤ J :=
    (Nat.cast_le.mpr card_image_le).trans (hJ _)
  refine (Nat.cast_le.mpr (show (ticketsN N S r F u).card ≤
    ∑ j ∈ labelsN N S r u, (b j).card from card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  apply (sum_le_sum (s:=labelsN N S r u) (fun j _ => k j)).trans
  simp only [labelsN,sum_const,card_product,card_range,pool_card,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  exact le_rfl

lemma price_ticketsN (hr : 0 ≤ r) (powers : ShortPowers S r g N)
    (hv : V ∈ ball S r) (hp : 0 ≤ H)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J)
    (h : (((ball S (4*r)).card:ℝ) * (n:ℝ)^u * J)^m * H ≤
        (ball S r).card * (((ball S r).card:ℝ) * (F.card:ℝ)^u)^m * s) :
    ((((ball S r ×ˢ pool (drawsN (ball S r) F u N) m).image (encode g V)).card:ℝ) * H ≤
      (ball S r ×ˢ pool (drawsN (ball S r) F u N) m).card * s) := by
  have sub : (ball S r ×ˢ pool (drawsN (ball S r) F u N) m).image (encode g V) ⊆
      pool (ticketsN N S r F u) m := by
    intro z hz
    obtain ⟨⟨X,v⟩,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hv'⟩ := mem_product.mp ha
    exact pool_mem.mpr fun i => actual_ticket hr powers hv hx (pool_mem.mp hv' i)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hp).trans ?_
  simp only [pool_card,drawsN,card_product,card_range,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (count_ticketsN (N:=N) hJ) m) hp).trans ?_
  have a := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((N:ℝ))^m)
  simp only [mul_pow] at a ⊢
  linarith only [a]

private lemma some_labels13 {G I : Type*} {C : Finset G} (ν : Babai.Law C) (f : Finset I)
    (hf : f.Nonempty) (P : I → G → Prop)
    [∀ v, DecidablePred (fun i => P i v)]
    (h : ∑ x ∈ f, ν.prob (fun v => ¬P x v) ≤ 12489/12500 * (f.card:ℝ)) :
    1/4096 ≤ ν.prob (fun v => f.card ≤ 4096*(f.filter fun x => P x v).card) := by
  let Q (v : G) := f.card ≤ 4096*(f.filter fun x => P x v).card
  have bound : 4095/4096 * (f.card:ℝ) * ν.prob (fun v => ¬Q v) ≤ 12489/12500 * (f.card:ℝ) := by
    have c := ν.mean_count f (fun x v => ¬P x v)
    refine le_trans (ν.markov (fun _ _ => by positivity) ?_) (c.le.trans h)
    intro v _ hv
    have count := card_filter_add_card_filter_not (s:=f) (p:=fun x => P x v)
    unfold Q at hv
    have u : 4095*f.card ≤ (f.filter fun x => ¬P x v).card * 4096 := by omega
    have w : 4095*(f.card:ℝ) ≤ ((f.filter fun x => ¬P x v).card:ℝ)*4096 := by exact_mod_cast u
    linarith only [w]
  rw [ν.complement] at bound
  have fp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hf)
  change 1/4096 ≤ ν.prob Q
  apply le_of_mul_le_mul_right _ fp
  linarith only [bound,fp]

variable (h : Trained hb hf l W t)
include h in
private lemma two_attempts13 (pos : 0 < N) (c : t ≤ 97/100) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => ¬agrees g l v x x) ≤
      9991/10000 * ((colour g d).card:ℝ) := by
  let ν := Law.uniform (canDraw hb hf u pos)
  let e (x : Fin n) := ν.prob (fun v => ¬allows g l v x x)
  have ps (x : Fin n) (_ : x ∈ colour g d) :
      (runN hb hf u 2 pos).prob (fun v => ¬agrees g l v x x) ≤ 9409/10000 + 6/100*e x := by
    unfold e ν
    rw [Law.complement,independentTests,Law.complement]
    nlinarith only [sq_nonneg ((Law.uniform (canDraw hb hf u pos)).prob (fun v =>
      allows g l v x x) - 3/100)]
  refine (sum_le_sum ps).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have z : ∑ x ∈ colour g d, e x ≤ (colour g d).card * t := missesN h pos
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private lemma deleted13 (pos : 0 < N) (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (p : Peak g d) (hw : 300 ≤ W) (hp : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U) :
    ∑ x ∈ colour g d, (runN hb hf u 2 pos).prob (fun v => U < (options g l v x).card) ≤
      (colour g d).card / 50000 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (runN hb hf u 2 pos).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((pairsN h pos covers p wp).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
private theorem partial_often13 (pos : 0 < N) (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 97/100) :
    1/4096 ≤ (runN hb hf u 2 pos).prob
      (fun v => (colour g d).card ≤ 4096*(Two.certified g (colour g d) l U v).card) := by
  apply some_labels13 _ _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := runN hb hf u 2 pos
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (two_attempts13 h pos c) (deleted13 h pos covers p hw hU room)).trans (by linarith)


theorem makeN (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g N) (pos : 0 < N)
    (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 100000*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (hJnext : ∀ D : Block n (u+1), ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t)
    (miss : t ≤ 97/100)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log (colour g d).card)) ≤
      4855/10000*volume S r) :
    Nonempty (Forecast13 (ball S r) (colour g d) (exp (4855/10000*volume S r))
      ((ball S r).card:ℝ) U) := by
  obtain ⟨l,h⟩ := Babai.Alt.Reading.Insert.learn_insertion hb p.positive (by linarith : 1 < W) hJnext cost
  have hcost := log_tickets (S:=S) (r:=r) (F:=colour g d) (m:=2) (u:=u)
    (θ:=4855/10000) (η:=0) (q:=0) (p.pos.trans_le p.top)
    (Nat.cast_pos.mpr (card_pos.mpr p.positive)) hp
    (by simpa only [zero_mul, mul_zero, add_zero] using pay)
  simp only [zero_mul, mul_zero, Real.rpow_zero, mul_one] at hcost
  have scaled := mul_le_mul_of_nonneg_right hcost (exp_pos (4855/10000*volume S r)).le
  have scale : exp ((1-4855/10000)*volume S r) * exp (4855/10000*volume S r) =
      ((ball S r).card:ℝ) := by
    rw [← exp_add, show (1-4855/10000)*volume S r + 4855/10000*volume S r =
      volume S r by ring, volume, exp_log (Nat.cast_pos.mpr (card_pos.mpr hb))]
  rw [mul_assoc _ (exp ((1-4855/10000)*volume S r)),scale] at scaled
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (canDraw hb p.positive u pos) 2,
    Two.certified g (colour g d) l U, encode g, fun _ => Two.truncate g l U,
    fun _ _ => filter_subset _ _, partial_often13 h pos covers p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price_ticketsN hr powers hv
      (Nat.cast_nonneg _) hJ scaled,
    fun _ _ a _ => Two.truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => Two.correct _ _ _ _ _ hx⟩⟩

private lemma train_room (hn : Room n) (divs : Factors.count d ≤ (n:ℝ)^(1/10000:ℝ)) :
    100000*((n:ℝ)^(1335/100000:ℝ))^2*(1+log (n:ℝ))*Factors.count d ≤
      (n:ℝ)^(2685/100000:ℝ) := by
  have lp := hn.plus
  have one : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have big : 200000 ≤ log (n:ℝ)^9 :=
    (show 200000 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ one (by decide))
  have h : 100000*(1+log (n:ℝ)) ≤ log (n:ℝ)^10 := by
    linarith only [one,mul_le_mul_of_nonneg_right big lp.le]
  apply (mul_le_mul_of_nonneg_left divs (by positivity :
    0 ≤ 100000*((n:ℝ)^(1335/100000:ℝ))^2*(1+log (n:ℝ)))).trans
  calc
    _ = 100000*(1+log (n:ℝ))*((n:ℝ)^(1335/100000+1335/100000+1/10000:ℝ)) := by
      rw [rpow_add hn.pos,rpow_add hn.pos]
      ring
    _ ≤ log (n:ℝ)^10 * ((n:ℝ)^(1335/100000+1335/100000+1/10000:ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := hn.power (by norm_num)

/-- Each record uses two tests. Insert the proposed answer among the
training coordinates and read the completed list from the left. -/
theorem forecast_fast (hn : Room n) (hr : 0 ≤ r) (low : (start n:ℝ) ≤ volume S r)
    (slow : volume S (4*r) - volume S r ≤ (527/100000:ℝ)*volume S r)
    (peak : Peak g d) (many : (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card)
    (powers : ShortPowers S r g N) (pos : 0 < N)
    (covers : ∀ x z, (period g x).lcm (period g z) ≤ N)
    (images : ∀ {l : ℕ} (D : Fin l → Fin n), ((listImages S r D (colour g d)).card:ℝ) ≤
      exp (598/100000 * volume S r))
    (divs : Factors.count d ≤ (n:ℝ)^(1/10000:ℝ)) :
    Nonempty (Forecast13 (ball S r) (colour g d) (exp (4855/10000 * volume S r))
      ((ball S r).card:ℝ) ((n:ℝ)^(2685/100000:ℝ))) := by
  have np := hn.pos
  have lp := hn.plus
  have ep := volume_nonneg S r
  have hw : 300 ≤ (n:ℝ)^(1335/100000:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (by positivity),log_rpow np]
    linarith only [hn.long,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 300)]
  let u := ⌊462/1000*volume S r/log (n:ℝ)⌋₊
  have lower : 462/1000 * volume S r ≤ ((u:ℝ)+1)*log (n:ℝ) := by
    apply (div_le_iff₀ lp).mp
    exact (Nat.lt_floor_add_one _).le
  have upper : (u:ℝ)*log (n:ℝ) ≤ 462/1000 * volume S r + log (n:ℝ) := by
    have f := (le_div_iff₀ lp).mp (Nat.floor_le
      (by positivity : 0 ≤ 462/1000*volume S r/log (n:ℝ)))
    unfold u
    linarith only [f,lp]
  refine makeN (u:=u) (t:=97/100) (J:=exp (598/100000 * volume S r))
    ⟨1,one_ball S r⟩ peak hr powers pos covers hw
    (rpow_pos_of_pos np _) (train_room hn divs)
    (by positivity) (fun D => images D) (fun D => images D) ?_ le_rfl ?_
  · rw [log_exp,log_rpow np]
    linarith only [lower,ep]
  have hf := log_le_log (rpow_pos_of_pos np _) many
  rw [log_rpow np] at hf
  have sq : (1000*log (n:ℝ))^2 ≤ volume S r := (Nat.le_ceil _).trans low
  have one : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have spare : 1000000*log (n:ℝ) ≤ volume S r := by
    linarith only [sq,mul_le_mul_of_nonneg_right one lp.le]
  rw [log_exp]
  push_cast
  linarith only [slow,upper,spare,ep,
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) u)]

end Diameter250.Faster.Independent.TrimForecast
end
