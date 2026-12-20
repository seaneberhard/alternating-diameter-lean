import Quantitative.Divisors

/-!
# Two samples suffice for prediction

Let d be the selected period. A label of period a has index i = d/gcd(a,d).
At most i times the class size times the harmonic sum have this index.
The chance per trial is at most 2W/i. For the other trial, sum the
probabilities over the input labels first. The number of possible
indices is bounded by the divisor count of d.
-/

open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Decoder.Two
open Classical
variable {n u m d K k q i : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

def index (g : A n) (d : ℕ) (z : Fin n) := d / (d.gcd (period g z))

lemma index_info (hd : 0 < d) (g : A n) (z : Fin n) :
    index g d z ∈ Ioc 0 d ∧ index g d z ∣ d ∧ d/index g d z ∣ period g z := by
  have a := Nat.gcd_dvd_left d (period g z)
  have b := Nat.gcd_pos_of_pos_left (period g z) hd
  refine ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd a) b,Nat.div_le_self _ _⟩,
    Nat.div_dvd_of_dvd a,?_⟩
  unfold index
  rw [Nat.div_div_self a hd.ne']
  exact Nat.gcd_dvd_right _ _

lemma index_count (p : Peak g d) (hi : i ∈ Ioc 0 d) :
    ((univ.filter fun z => index g d z = i).card:ℝ) ≤
      (i:ℝ)*((colour g d).card:ℝ)*(1+log n) := by
  have nn := p.pos.trans_le p.top
  have nnL := log_nonneg (Nat.one_le_cast.mpr nn)
  by_cases div : i ∣ d
  · have hp := Nat.div_pos (Nat.le_of_dvd p.pos div) (mem_Ioc.mp hi).1
    have sub : (univ.filter fun z => index g d z = i) ⊆
        (univ.filter fun z => d/i ∣ period g z) := by
      intro z hz
      rw [← (mem_filter.mp hz).2]
      exact mem_filter.mpr ⟨mem_univ _,(index_info p.pos g z).2.2⟩
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp)
    refine (p.multiples hp).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,← Nat.cast_mul (d/i) i,Nat.div_mul_cancel div]
  have eq : (univ.filter fun z => index g d z = i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact div ((mem_filter.mp hz).2 ▸ (index_info p.pos g z).2.1)
  rw [eq,card_empty,Nat.cast_zero]
  positivity

lemma index_sum (p : Peak g d) :
    ∑ z, (index g d z:ℝ)⁻¹ ≤ (colour g d).card * (1+log (n:ℝ)) * Factors.count d := by
  have eq (z : Fin n) : (index g d z:ℝ)⁻¹ =
      ∑ i ∈ Factors.divisors d, bit (index g d z = i)*(i:ℝ)⁻¹ := by
    rw [sum_eq_single_of_mem _ ((Factors.mem p.pos).mpr (index_info p.pos g z).2.1)]
    · rw [bit_yes rfl,one_mul]
    intro i _ hi
    rw [bit_no (Ne.symm hi),zero_mul]
  simp_rw [eq]
  rw [sum_comm]
  refine (sum_le_sum (g:=fun _ : ℕ => ((colour g d).card * (1+log (n:ℝ)))) ?_).trans_eq ?_
  · intro i hi
    have u := (mem_filter.mp hi).1
    have a := Nat.cast_pos (α:=ℝ) |>.mpr (mem_Ioc.mp u).1
    rw [← sum_mul,bit_sum univ (fun z => index g d z = i)]
    refine (mul_le_mul_of_nonneg_right (index_count p u) (by positivity : 0 ≤ (i:ℝ)⁻¹)).trans_eq ?_
    field_simp
  rw [sum_const,nsmul_eq_mul,mul_comm]
  rfl

lemma index_eq (hx : x ∈ colour g d) (z : Fin n) :
    period g z * index g d z = (period g x).lcm (period g z) := by
  have pd : 0 < d := (mem_colour.mp hx) ▸ period_pos g x
  rw [mem_colour.mp hx]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (period g z) pd)
  rw [Nat.gcd_mul_lcm,index,mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm]

lemma orbit_weight (hn : (range (n^2)).Nonempty)
    (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W)
    (T : Fin n → Finset (Fin n)) (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (Law.uniform hn).prob (success g x z T) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have pd : 0 < d := (mem_colour.mp hx) ▸ period_pos g x
  have ip : 0 < (index g d z:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp (index_info pd g z).1).1
  let l := (period g x).lcm (period g z)
  have h : l ≤ n^2 := (Nat.lcm_le_mul (period_pos g x) (period_pos g z)).trans
    (by rw [sq];exact Nat.mul_le_mul (period_le _ _) (period_le _ _))
  have a : ((↑(n^2/l):ℝ)+1)*l ≤ ↑(n^2:ℕ)*2 := by
    rw [add_mul,one_mul,← Nat.cast_mul]
    have t : n^2/l*l ≤ n^2 := Nat.div_mul_le_self _ _
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr t,Nat.cast_le (α:=ℝ) |>.mpr h]
  change ((range (n^2)).card:ℝ)⁻¹ * (∑ b ∈ range (n^2), bit (success g x z T b)) ≤ _
  rw [bit_sum _ (success g x z T),inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn)),
    card_range,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ ip]
  refine (mul_le_mul_of_nonneg_right (block_count g x z (n^2) T hT) ip.le).trans ?_
  have s := mul_le_mul_of_nonneg_right a hw.le
  rw [show (l:ℝ) = period g z * (index g d z:ℝ) by rw [← Nat.cast_mul,index_eq hx]] at s
  linarith only [s]

section Training
variable (h : Trained hb hf l W t)
include h

lemma allowance (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W) :
    (Law.uniform (can_draw hb hf u)).prob (fun v => allows g l v x z) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have hn : (range (n^2)).Nonempty := by
    obtain ⟨v,hv⟩ := can_draw hb hf u
    exact ⟨_,(mem_product.mp hv).2⟩
  rw [Law.prob,Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  exact (Law.uniform _).cap _ _ fun v _ => orbit_weight hn hx z hw
    (fun y => l v.2 (outcome v) (v.1.val y)) (fun _ => h.1 _ _ _)


lemma fixed_output (hw : 0 < W) (z : Fin n) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => agrees g l v x z) ≤
      (2*W*(index g d z:ℝ)⁻¹) * W := by
  let μ := Law.uniform (can_draw hb hf u)
  let R := 2*W*(index g d z:ℝ)⁻¹
  have mass : ∑ x ∈ colour g d, μ.prob (fun v => allows g l v x z) ≤ W := by
    simp only [Law.prob]
    rw [← Law.linear_sum _ _ (fun x v => bit (allows g l v x z))]
    exact μ.cap _ _ fun v _ => h.width v z
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (show 0 ≤ R by unfold R;positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [probability,sq]
  exact mul_le_mul_of_nonneg_right
    (allowance h hx z hw) (Law.prob_nonneg _ _)

lemma pairs (p : Peak g d) (hw : 0 < W) :
    ∑ x ∈ colour g d, (run hb hf u 2).mean (fun v => ((options g l v x).card:ℝ)) ≤
      (colour g d).card * (2*W^2*(1+log (n:ℝ))*Factors.count d) := by
  have e (x : Fin n) :
      (run hb hf u 2).mean (fun v => ((options g l v x).card:ℝ)) =
      ∑ z, (run hb hf u 2).prob (fun v => agrees g l v x z) :=
    Law.mean_count _ _ (fun z v => agrees g l v x z)
  simp_rw [e]
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => fixed_output h hw z)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (index_sum p)
    (by positivity : 0 ≤ 2*W)) hw.le).trans_eq (by ring)

lemma deleted (p : Peak g d) (hw : 300 ≤ W) (hp : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => U < (options g l v x).card) ≤
      (colour g d).card / 100 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (run hb hf u 2).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((pairs h p wp).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

omit h in
def certified (g : A n) (F : Finset (Fin n)) (l : Look n u) (U : ℝ)
    (v : Panel n u m) := F.filter fun x => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U

theorem often (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 3/25) :
    1/2 ≤ (run hb hf u 2).prob
      (fun v => (colour g d).card ≤ 2*(certified g (colour g d) l U v).card) := by
  apply many_good _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := run hb hf u 2
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h.missed 2) (deleted h p hw hU room)).trans (by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)])

end Training

def raw (g : A n) (l : Look n u) (a : Packet n u m) (x : Fin n) :=
  univ.filter fun y => ∀ i, reads g l (a i) x y

def truncate (g : A n) (l : Look n u) (U : ℝ) (a : Packet n u m) (x : Fin n) :=
  if ((raw g l a x).card:ℝ) ≤ U then raw g l a x else ∅

lemma truncated_width (g : A n) (l : Look n u) (U : ℝ) (a : Packet n u m) (hw : 0 ≤ U) (x : Fin n) :
    ((truncate g l U a x).card:ℝ) ≤ U := by
  unfold truncate
  split
  · assumption
  rw [card_empty,Nat.cast_zero]
  positivity

lemma translated (g V X : A n) (l : Look n u) (v : Panel n u m) (x : Fin n) :
    raw g l (encode g V (X,v)) x = movedSet (X⁻¹*V) (options g l v x) := by
  let T := X⁻¹ * V
  ext y
  rw [movedSet,mem_map_equiv,raw,options,mem_filter,mem_filter]
  refine and_congr (by simp) ?_
  have e (i) : reads g l (make g T (v i)) x y ↔ allows g l (v i) x (T.val.symm y) := by
    simpa only [Equiv.apply_symm_apply] using reads_make g T l (v i) x (T.val.symm y)
  simp only [agrees,encode,← show T = X⁻¹*V from rfl,e]

lemma correct (g V X : A n) (l : Look n u) (v : Panel n u m)
    (hx : x ∈ certified g F l U v) :
    (X⁻¹).val (V.val x) ∈ truncate g l U (encode g V (X,v)) x := by
  obtain ⟨_,ht,hs⟩ := mem_filter.mp hx
  rw [truncate,translated,moved_card,ite_eq_left hs,movedSet]
  exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

theorem make_forecast (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g (n^2))
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hu : 1 ≤ u) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S (2*r) D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t)
    (miss : t ≤ 3/25)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + u*log n) + 40*(η*q)*log n ≤ θ*volume S r) :
    Nonempty (Forecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) (U)) := by
  obtain ⟨l,h⟩ := learn hb p.positive hr hu (by linarith : 1 < W) hp hJ cost
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (can_draw hb p.positive u) 2,
    certified g (colour g d) l U, encode g, fun _ => truncate g l U,
    fun _ _ => filter_subset _ _, often h p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price hr powers hv (exp_pos _).le _
      (log_price (p.pos.trans_le p.top) pay),
    fun _ _ a _ => truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => correct _ _ _ _ _ hx⟩⟩

end Babai.Alt.Decoder.Two
