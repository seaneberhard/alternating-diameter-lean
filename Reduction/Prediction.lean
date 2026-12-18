import Mathlib.Tactic.Positivity.Finset
import Reduction.Routes

noncomputable section -- Babai.Training
/-! A low-cost coordinate exists by leave-one-out entropy.
Repeated labels in the training words are permitted. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

abbrev Block (n u : ℕ) := Fin u → Fin n
abbrev Sample (n u : ℕ) := A n × Block n u

def coord (i : Fin u) (v : Sample n u) := v.2 i
def outcome (v : Sample n u) : Block n u := fun i => v.1.val (v.2 i)

def side (x : Fin n) (i : Fin u) (v : Sample n u) :=
  (outcome v, Function.update v.2 i x)

lemma training (μ : Law (ball S r ×ˢ pool F u)) (hr : 0 ≤ r) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S (2*r) D F).card:ℝ) ≤ J) :
    μ.given outcome Prod.snd ≤ log J := by
  apply μ.given_size _ _ (fun D => listImages S (2*r) D F) _ hp (fun _ _ => hJ _)
  intro v hv
  obtain ⟨hb,hp⟩ := mem_product.mp hv
  refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1⁻¹,ball_mono (show r ≤ 2*r by linarith)
    (mem_ball_inv hb),?_⟩,pool_mem.mp hp⟩
  exact funext fun i => v.1.val.symm_apply_apply (v.2 i)

lemma cheap (μ : Law (B ×ˢ pool F u)) (x : Fin n) (hu : 1 ≤ u) :
    ∃ i : Fin u, u * μ.given (side x i) (coord i) ≤ μ.given outcome Prod.snd := by
  have h : (univ : Finset (Fin u)).Nonempty := ⟨⟨0, hu⟩,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => μ.given (side x j) (coord j)) h
  refine ⟨i,?_⟩
  have a := sum_le_sum hi
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  refine a.trans ((μ.leave_out outcome coord univ (side x) ?_).trans_eq ?_)
  · intro j _ v _ w _ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact ⟨e₁,fun l _ hlj => by simpa [coord,hlj] using congrFun e₂ l⟩
  apply μ.given_eq (fun _ _ _ _ => Iff.rfl)
  intro v _ w _
  rw [Law.seen_eq]
  simp only [mem_univ,forall_true_left,coord,funext_iff]

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Lookup
/-! A single decoder can be queried with an arbitrary output.
At the true output its chance of missing the input is small. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

abbrev Look (n u : ℕ) :=
  Block n u → Block n u → Fin n → Finset (Fin n)

def lookup (μ : Law (B ×ˢ pool F u)) (x : Fin n) (i : Fin u) (W : ℝ) : Look n u :=
  fun D U y => μ.likely (side x i) (coord i) F W
    (Function.update U i y, Function.update D i x)

def hit (l : Look n u) (v : Sample n u) (x : Fin n) :=
  x ∈ l v.2 (outcome v) (v.1.val x)

lemma actual (μ : Law (B ×ˢ pool F u)) (x : Fin n) (i : Fin u) (W : ℝ)
    (v : Sample n u) (y : Fin n) :
    hit (lookup μ x i W) v y ↔
      let z : Sample n u := (v.1,Function.update v.2 i y)
      coord i z ∈ μ.likely (side x i) (coord i) F W (side x i z) := by
  have e : outcome (v.1,Function.update v.2 i y) =
      Function.update (outcome v) i (v.1.val y) := by
    funext j
    by_cases h : j = i <;> simp [outcome,h]
  simp [hit,lookup,coord,side,e]

def Trained (hb : B.Nonempty) (hf : F.Nonempty) (l : Look n u) (W t : ℝ) : Prop :=
  (∀ D U y, ((l D U y).card:ℝ) ≤ W) ∧
  (Law.uniform (hb.product (pool_ready hf u))).mean
    (fun v => (Law.uniform hf).prob fun y => ¬hit l v y) ≤ t

theorem learn (hb : (ball S r).Nonempty) (hf : F.Nonempty) (hr : 0 ≤ r)
    (hu : 1 ≤ u) (hw : 1 < W) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S (2*r) D F).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t) :
    ∃ l : Look n u, Trained hb hf l W t := by
  let μ := Law.uniform (hb.product (pool_ready hf u))
  obtain ⟨x,_⟩ := id hf
  obtain ⟨i,hi⟩ := cheap μ x hu
  have hF : ∀ v ∈ ball S r ×ˢ pool F u, coord i v ∈ F :=
    fun _ hv => pool_mem.mp (mem_product.mp hv).2 i
  refine ⟨lookup μ x i W,fun _ _ _ => μ.likely_size _ _ hF (zero_lt_one.trans hw) _,?_⟩
  let miss (z : Sample n u) := coord i z ∉ μ.likely (side x i) (coord i) F W (side x i z)
  refine le_trans (b:=μ.prob miss) (le_of_eq ?_) ?_
  · rw [Law.prob,← Law.fresh hb hf i (fun v => bit (miss v))]
    refine μ.congr fun v _ => (Law.uniform hf).congr fun y _ => ?_
    exact congrArg bit (propext (not_congr (actual μ x i W v y)))
  have a := (mul_le_mul_of_nonneg_left (μ.likely_loss (side x i) _ hF (W:=W))
    (Nat.cast_nonneg (α:=ℝ) u)).trans (hi.trans ((training μ hr hp hJ).trans cost))
  rw [← mul_assoc] at a
  exact le_of_mul_le_mul_left a (mul_pos (Nat.cast_pos.mpr hu) (log_pos hw))

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Peak
/-! Maximise length times multiplicity. The only loss is the harmonic sum,
which is smaller than the available width parameter at the initial level. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

lemma reciprocal_sum (hn : 1 ≤ n) :
    ∑ i ∈ Ioc 0 n, (i:ℝ)⁻¹ ≤ 1 + log (n:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (by omega)]
    push_cast
    have hn' : 0 < (n:ℝ) := by positivity
    have a := one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hn'.ne',inv_div] at a
    have e : 1 - (n:ℝ)/(n+1) = ((n:ℝ)+1)⁻¹ := by field_simp;ring
    linarith

structure Peak (g : A n) (d : ℕ) : Prop where
  pos : 0 < d
  top : d ≤ n
  best : ∀ i ∈ Ioc 0 n, (i:ℝ)*(colour g i).card ≤ (d:ℝ)*(colour g d).card

lemma peak_exists (g : A n) (hn : 1 ≤ n) : ∃ d, Peak g d := by
  obtain ⟨d,hd,h⟩ := exists_max_image (Ioc 0 n) (fun i => (i:ℝ)*(colour g i).card)
    (nonempty_Ioc.mpr hn)
  exact ⟨d,(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2,h⟩

namespace Peak
variable (p : Peak g d)
include p

lemma positive : (colour g d).Nonempty := by
  have n1 := p.pos.trans_le p.top
  let x : Fin n := ⟨0,n1⟩
  have h := p.best _ (mem_Ioc.mpr ⟨period_pos g x,period_le g x⟩)
  have ht := mul_pos (Nat.cast_pos (α:=ℝ) |>.mpr (period_pos g x))
    (Nat.cast_pos.mpr ((period_pos g x).trans_le (period_le_colour g x)))
  exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    (pos_of_mul_pos_right (ht.trans_le h) (Nat.cast_nonneg _)))

lemma length : d ≤ (colour g d).card := by
  obtain ⟨x,hx⟩ := p.positive
  rw [← mem_colour.mp hx]
  exact period_le_colour _ _

lemma bound (i : ℕ) : (i:ℝ)*(colour g i).card ≤ (d:ℝ)*(colour g d).card := by
  by_cases h : (colour g i).Nonempty
  · obtain ⟨x,hx⟩ := h
    rw [← mem_colour.mp hx]
    exact p.best _ (mem_Ioc.mpr ⟨period_pos g x,period_le g x⟩)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
  positivity

lemma multiples {a : ℕ} (ha : 0 < a) :
    (a:ℝ) * ((univ.filter (fun z => a ∣ period g z)).card:ℝ) ≤
      (d:ℝ) * (colour g d).card * (1+log n) := by
  have sub : (univ.filter (fun z => a ∣ period g z)) ⊆
      (Ioc 0 n).biUnion (fun i => colour g (a*i)) := by
    intro z hz
    have hd := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨period g z / a,mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (period_pos g z) hd) ha,
        (Nat.div_le_self _ _).trans (period_le g z)⟩,mem_colour.mpr (Nat.mul_div_cancel' hd).symm⟩
  have c := (card_le_card sub).trans card_biUnion_le
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) (Nat.cast_nonneg a)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sum (p.pos.trans_le p.top))
    (by positivity : (0:ℝ) ≤ d*(colour g d).card))
  rw [Nat.cast_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr (mem_Ioc.mp hi).1)]
  simpa only [Nat.cast_mul,mul_right_comm] using p.bound (a*i)

end Peak
end Decoder
end Babai.Alt
end

noncomputable section -- Babai.ClosePeriods
/-! Control the labels whose periods share a large common divisor with d. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

def close (g : A n) (d : ℕ) (W : ℝ) :=
  univ.filter fun z => (d:ℝ) ≤ W^2 * d.gcd (period g z)

namespace Peak
variable (p : Peak g d)
include p

lemma many (h : 1 + log (n:ℝ) ≤ W) (hs : W ≤ (n:ℝ)^(6/100:ℝ)) :
    (n:ℝ)^(47/100:ℝ) ≤ (colour g d).card := by
  have a := p.multiples (a:=1) Nat.zero_lt_one
  simp only [one_dvd,filter_true,card_univ,Fintype.card_fin,Nat.cast_one,one_mul] at a
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (p.pos.trans_le p.top)
  have hc : (n:ℝ) ≤ (colour g d).card^(2:ℕ) * (n:ℝ)^(6/100:ℝ) := by
    rw [sq]
    exact a.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.length) (Nat.cast_nonneg _))
      (h.trans hs) (by linarith [log_nonneg (Nat.one_le_cast.mpr
        (show 1 ≤ n from p.pos.trans_le p.top))]) (by positivity))
  have b : ((n:ℝ)^(47/100:ℝ))^2 ≤ ((colour g d).card:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hn (6/100))
    rw [← rpow_mul_natCast hn.le,← rpow_add hn]
    norm_num at hc ⊢
    exact hc
  exact le_of_sq_le_sq b (Nat.cast_nonneg _)

lemma few (h : 1 + log (n:ℝ) ≤ W) :
    ((close g d W).card:ℝ) ≤ (colour g d).card * W^5 := by
  let U := (Ioc 0 ⌊W^2⌋₊).filter fun i => i ∣ d
  let Z (i : ℕ) := univ.filter fun z => d/i ∣ period g z
  have pd := p.pos
  have sub : close g d W ⊆ U.biUnion Z := by
    intro z hz
    let a := d.gcd (period g z)
    have ha : a ∣ d := Nat.gcd_dvd_left _ _
    have hp : 0 < a := Nat.gcd_pos_of_pos_left _ pd
    have le : ((d/a:ℕ):ℝ) ≤ W^2 := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hp)
      rw [← Nat.cast_mul,Nat.div_mul_cancel ha]
      exact (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨d/a,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd pd ha) hp,Nat.le_floor le⟩,Nat.div_dvd_of_dvd ha⟩,
      mem_filter.mpr ⟨mem_univ _,by rw [Nat.div_div_self ha pd.ne'];exact Nat.gcd_dvd_right _ _⟩⟩
  have hc : (U.card:ℝ) ≤ W^2 := by
    refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
    rw [Nat.card_Ioc,Nat.sub_zero]
    exact Nat.floor_le (sq_nonneg W)
  have hw : 0 ≤ W := le_trans (by linarith [log_nonneg (Nat.one_le_cast.mpr
    (show 1 ≤ n from pd.trans_le p.top))]) h
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ U, W^2 * (colour g d).card * W := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
      have hp := Nat.div_pos (Nat.le_of_dvd pd hd) hi
      have h₁ : (i:ℝ) ≤ W^2 := (Nat.cast_le.mpr hi').trans (Nat.floor_le (sq_nonneg _))
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp)
      refine (p.multiples hp).trans ?_
      have e : (d:ℝ) = ((d/i:ℕ):ℝ)*i := by rw [← Nat.cast_mul,Nat.div_mul_cancel hd]
      rw [e,mul_assoc _ (i:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h
          (by linarith [log_nonneg (Nat.one_le_cast.mpr (show 1 ≤ n from pd.trans_le p.top))])
          (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ W^2 *
        (colour g d).card * W)).trans_eq (by ring)

end Peak
end Decoder
end Babai.Alt
end

noncomputable section -- Babai.OrbitTest
/-! Two orbit coordinates, and the quotient by the lcm of their periods,
determine the sampled exponent exactly. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

variable {a b N : ℕ}

lemma residue (h : (g^a).val x = (g^b).val x) : a ≡ b [MOD period g x] := by
  have e (j : ℕ) : (g^(j % period g x)).val x = (g^j).val x :=
    period_congr (Nat.mod_mod j _)
  exact (period_inj (Nat.mod_lt a (period_pos g x)) (Nat.mod_lt b (period_pos g x))).mp
    ((e a).trans (h.trans (e b).symm))

lemma same_block (hx : (g^a).val x = (g^b).val x) (hz : (g^a).val z = (g^b).val z)
    (he : a / (period g x).lcm (period g z) = b / (period g x).lcm (period g z)) :
    a = b := by
  have r : a ≡ b [MOD (period g x).lcm (period g z)] := by
    rcases le_total a b with h|h
    · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
        ((Nat.modEq_iff_dvd' h).mp (residue hx)) ((Nat.modEq_iff_dvd' h).mp (residue hz)))
    exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' h).mp (residue hx.symm))
      ((Nat.modEq_iff_dvd' h).mp (residue hz.symm)))).symm
  let l := (period g x).lcm (period g z)
  exact (Nat.mod_add_div a l).symm.trans ((congrArg₂ (·+·) r
    (congrArg (l * ·) he)).trans (Nat.mod_add_div b l))

def success (g : A n) (x z : Fin n) (T : Fin n → Finset (Fin n)) (b : ℕ) :=
  (g^b).val x ∈ T ((g^b).val z)

lemma block_count (g : A n) (x z : Fin n) (N : ℕ) (T : Fin n → Finset (Fin n))
    (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (((range N).filter (success g x z T)).card:ℝ) ≤
      (↑(N / (period g x).lcm (period g z)) + 1:ℝ) * (period g z * W) := by
  let l := (period g x).lcm (period g z)
  let L := segment g z (period g z)
  let key (b : ℕ) : ℕ × (Σ _y : Fin n, Fin n) :=
    (b/l,⟨(g^b).val z,(g^b).val x⟩)
  have a : ((range N).filter (success g x z T)).card ≤
      (range (N/l+1) ×ˢ L.sigma (fun y => T y)).card := by
    apply card_le_card_of_injOn key
    · intro b hb
      obtain ⟨hb,h⟩ := mem_filter.mp hb
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (le_of_lt (mem_range.mp hb)))),mem_sigma.mpr
        ⟨mem_segment.mpr ⟨b % period g z,Nat.mod_lt _ (period_pos g z),
          period_congr (Nat.mod_mod b _)⟩,h⟩⟩
    intro a _ b _ he
    exact same_block (g:=g) (x:=x) (z:=z)
      (congrArg (fun t => t.2.2) he) (congrArg (fun t => t.2.1) he) (congrArg Prod.fst he)
  rw [card_product,card_range,card_sigma] at a
  apply le_trans (Nat.cast_le.mpr a)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ ↑(N/l)+1)
  simpa only [nsmul_eq_mul,show L.card = period g z from segment_card le_rfl] using
    sum_le_card_nsmul L (fun y => ((T y).card:ℝ)) W (fun y _ => hT y)

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.OrbitCost
/-! An unconditional probability bound for a false proposal. No regularity
of the distribution of the other records is required here. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

lemma lcm_margin (hx : x ∈ colour g d) (hz : z ∉ close g d W) :
    (period g z:ℝ)*W^2 ≤ (↑((period g x).lcm (period g z)):ℝ) := by
  rw [mem_colour.mp hx]
  have a : W^2 * d.gcd (period g z) < d := lt_of_not_ge fun h =>
    hz (mem_filter.mpr ⟨mem_univ _,h⟩)
  have b := period_pos g x
  rw [mem_colour.mp hx] at b
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left (period g z) b))
  rw [mul_assoc,mul_comm (↑(d.lcm _):ℝ),← Nat.cast_mul,Nat.gcd_mul_lcm,Nat.cast_mul,
    mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left a.le (by positivity)

lemma orbit_miss (hn : (range (n^2)).Nonempty)
    (hx : x ∈ colour g d) (hz : z ∉ close g d W) (hw : 0 < W)
    (T : Fin n → Finset (Fin n)) (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (Law.uniform hn).prob (success g x z T) ≤ 2/W := by
  let l := (period g x).lcm (period g z)
  have h : l ≤ n^2 := (Nat.lcm_le_mul (period_pos g x) (period_pos g z)).trans
    (by rw [sq];exact Nat.mul_le_mul (period_le _ _) (period_le _ _))
  have a : ((↑(n^2/l):ℝ)+1)*l ≤ ↑(n^2:ℕ)*2 := by
    rw [add_mul,one_mul,← Nat.cast_mul]
    have t : n^2/l*l ≤ n^2 := Nat.div_mul_le_self _ _
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr t,Nat.cast_le (α:=ℝ) |>.mpr h]
  change ((range (n^2)).card:ℝ)⁻¹ * (∑ b ∈ range (n^2), bit (success g x z T b)) ≤ _
  rw [bit_sum _ (success g x z T),inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn)),
    card_range,← mul_div_assoc,le_div_iff₀ hw]
  refine (mul_le_mul_of_nonneg_right (block_count g x z (n^2) T hT) hw.le).trans ?_
  rw [mul_assoc,mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left (lcm_margin hx hz) (by positivity)).trans a

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Trial
/-! A single test on intrinsic labels x,z. The parameter b is uniform on
[0,n²), independent of the training data. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

abbrev Trial (n u : ℕ) := Sample n u × ℕ

abbrev draws (B : Finset (A n)) (F : Finset (Fin n)) (u : ℕ) :=
  (B ×ˢ pool F u) ×ˢ range (n^2)

lemma can_draw (hb : B.Nonempty) (hf : F.Nonempty) (u : ℕ) :
    (draws B F u).Nonempty := by
  have hn : 0 < n := by
    obtain ⟨z,_⟩ := id hf
    exact (Nat.zero_le _).trans_lt z.isLt
  exact (hb.product (pool_ready hf u)).product (nonempty_range_iff.mpr (by positivity))

def allows (g : A n) (l : Look n u) (v : Trial n u) (x z : Fin n) :=
  (g^v.2).val x ∈ l v.1.2 (outcome v.1) (v.1.1.val ((g^v.2).val z))

variable {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}
  (h : Trained hb hf l W t)
include h

lemma Trained.width (v : Trial n u) (z : Fin n) :
    ∑ x ∈ colour g d, bit (allows g l v x z) ≤ W := by
  rw [bit_sum _ (fun x => allows g l v x z)]
  exact le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (g^v.2).val
    (fun _ hx => (mem_filter.mp hx).2) (g^v.2).val.injective.injOn)) (h.1 _ _ _)

lemma Trained.false_alarm (hx : x ∈ colour g d) (hz : z ∉ close g d W) (hw : 0 < W) :
    (Law.uniform (can_draw hb hf u)).prob (fun v => allows g l v x z) ≤ 2/W := by
  have hn : (range (n^2)).Nonempty := by
    obtain ⟨v,hv⟩ := can_draw hb hf u
    exact ⟨_,(mem_product.mp hv).2⟩
  rw [Law.prob,Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  exact (Law.uniform _).cap _ _ fun v _ => orbit_miss hn hx hz hw
    (fun y => l v.2 (outcome v) (v.1.val y)) (fun _ => h.1 _ _ _)

lemma Trained.misses :
    ∑ x ∈ colour g d, (Law.uniform (can_draw hb hf u)).prob
      (fun v => ¬allows g l v x x) ≤ (colour g d).card * t := by
  have hn : (range (n^2)).Nonempty := by
    obtain ⟨v,hv⟩ := can_draw hb hf u
    exact ⟨_,(mem_product.mp hv).2⟩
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

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Panel
/-! Amplification by independent repetitions. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

variable {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

abbrev Panel (n u m : ℕ) := Fin m → Trial n u

def agrees (g : A n) (l : Look n u) (v : Panel n u m) (x z : Fin n) :=
  ∀ i, allows g l (v i) x z

abbrev run (hb : B.Nonempty) (hf : F.Nonempty) (u m : ℕ) :=
  Law.uniform (pool_ready (can_draw hb hf u) m)

lemma probability (hb : B.Nonempty) (hf : (colour g d).Nonempty) (l : Look n u)
    (m : ℕ) (x z : Fin n) :
    (run hb hf u m).prob (fun v => agrees g l v x z) =
      (Law.uniform (can_draw hb hf u)).prob (fun v => allows g l v x z) ^ m := by
  simpa only [agrees,prod_const,card_univ,Fintype.card_fin] using
    Law.uniform_iid (can_draw hb hf u) (fun _ : Fin m => fun v => allows g l v x z)

lemma missed_label (hb : B.Nonempty) (hf : (colour g d).Nonempty)
    (l : Look n u) (m : ℕ) (x : Fin n) :
    (run hb hf u m).prob (fun v => ¬ agrees g l v x x) ≤
      m * (Law.uniform (can_draw hb hf u)).prob (fun v => ¬allows g l v x x) := by
  rw [Law.complement,probability,Law.complement]
  let a := (Law.uniform (can_draw hb hf u)).prob (fun v => allows g l v x x)
  have p : 0 ≤ a := Law.prob_nonneg _ _
  have e := one_add_mul_le_pow (show -2 ≤ a-1 by linarith) m
  rw [add_sub_cancel] at e
  change 1-a^m ≤ m*(1-a)
  linarith

namespace Trained
variable (h : Trained hb hf l W t)
include h

lemma missed (m : ℕ) :
    ∑ x ∈ colour g d, (run hb hf u m).prob (fun v => ¬agrees g l v x x) ≤
      m * ((colour g d).card * t) := by
  refine (sum_le_sum (fun x _ => missed_label hb hf l m x)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h.misses (Nat.cast_nonneg _)

lemma few_hits (hm : 0 < m) (z : Fin n) :
    ∑ x ∈ colour g d, (run hb hf u m).prob (fun v => agrees g l v x z) ≤ W := by
  simp only [Law.prob]
  rw [← Law.linear_sum _ _ (fun x v => bit (agrees g l v x z))]
  exact (run hb hf u m).cap _ _ fun v _ =>
    (sum_le_sum fun _ _ => bit_mono fun a => a ⟨0,hm⟩).trans (h.width (v ⟨0,hm⟩) z)

lemma far_hits (hw : 0 < W) (hz : z ∉ close g d W) (m : ℕ) :
    ∑ x ∈ colour g d, (run hb hf u m).prob (fun v => agrees g l v x z) ≤
      (colour g d).card * (2/W)^m := by
  refine (sum_le_sum (g:=fun _ => (2/W)^m) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro x hx
  rw [probability]
  exact pow_le_pow_left₀ (Law.prob_nonneg _ _) (h.false_alarm hx hz hw) m

end Trained
end Decoder
end Babai.Alt
end

noncomputable section -- Babai.PairBudget
/-! Bound the expected number of accepted pairs directly. This permits
truncation of the lists without a simultaneous exclusion of all far pairs. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

variable {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

def options (g : A n) (l : Look n u) (v : Panel n u m) (x : Fin n) :=
  univ.filter fun z => agrees g l v x z

namespace Trained
variable (h : Trained hb hf l W t)
include h

lemma pairs (hm : 0 < m) (hw : 0 < W) (a : ((close g d W).card:ℝ) ≤ (colour g d).card * W^5)
    (b : (n:ℝ)*(2/W)^m ≤ 1) :
    ∑ x ∈ colour g d, (run hb hf u m).mean (fun v => ((options g l v x).card:ℝ)) ≤
      (colour g d).card * (W^6+1) := by
  let f (z : Fin n) := ∑ x ∈ colour g d, (run hb hf u m).prob (fun v => agrees g l v x z)
  have e (x : Fin n) :
      (run hb hf u m).mean (fun v => ((options g l v x).card:ℝ)) =
      ∑ z, (run hb hf u m).prob (fun v => agrees g l v x z) :=
    Law.mean_count _ _ (fun z v => agrees g l v x z)
  simp_rw [e]
  rw [sum_comm]
  have k (z : Fin n) (_hz : z ∈ univ) :
      f z ≤ bit (z ∈ close g d W) * W + (colour g d).card * (2/W)^m := by
    by_cases hz : z ∈ close g d W
    · rw [bit_yes hz,one_mul]
      exact (h.few_hits hm z).trans (le_add_of_nonneg_right (by positivity))
    rw [bit_no hz,zero_mul,zero_add]
    exact h.far_hits hw hz m
  apply le_trans (sum_le_sum k)
  rw [sum_add_distrib,← sum_mul,bit_sum _ (fun z => z ∈ close g d W),
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_right a hw.le,
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

lemma deleted (hm : 0 < m) (hw : 4 ≤ W) (a : ((close g d W).card:ℝ) ≤ (colour g d).card * W^5)
    (b : (n:ℝ)*(2/W)^m ≤ 1) :
    ∑ x ∈ colour g d, (run hb hf u m).prob (fun v => W^8 < (options g l v x).card) ≤
      (colour g d).card / 8 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos wp 8)
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (run hb hf u m).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((h.pairs hm wp a b).trans ?_)
  have h6 : 1 ≤ W^6 := one_le_pow₀ (by linarith)
  have h2 : 16 ≤ W^2 := by nlinarith
  have e : W^6 + 1 ≤ W^8 / 8 := by
    linarith only [h6,mul_le_mul_of_nonneg_left h2 (pow_nonneg wp.le 6)]
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (colour g d).card)).trans_eq (by ring)

end Trained
end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Certified
/-! With probability at least one half, half the class survives truncation
and is correctly predicted. This event depends only on the auxiliary panel. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

variable {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

lemma many_good {T : Type*} {U : Finset T} (μ : Law U) (hf : F.Nonempty) (G : Fin n → T → Prop)
    [∀ v, DecidablePred (fun x => G x v)]
    (h : ∑ x ∈ F, μ.prob (fun v => ¬G x v) ≤ (F.card:ℝ)/4) :
    1/2 ≤ μ.prob (fun v => F.card ≤ 2*(F.filter (fun x => G x v)).card) := by
  let loss (v : T) := ((F.filter (fun x => ¬G x v)).card:ℝ)
  let ok (v : T) := F.card ≤ 2*(F.filter (fun x => G x v)).card
  have e : μ.mean loss ≤ (F.card:ℝ)/4 := (μ.mean_count F (fun x v => ¬G x v)).trans_le h
  have a : (F.card:ℝ)/2 * μ.prob (fun v => ¬ok v) ≤ μ.mean loss := by
    apply μ.markov (fun _ _ => Nat.cast_nonneg _)
    intro v _ he
    unfold ok at he
    have hc := card_filter_add_card_filter_not (s:=F) (fun x => G x v)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (by omega : F.card ≤ (F.filter (fun x => ¬G x v)).card * 2)
  rw [μ.complement] at a
  change 1/2 ≤ μ.prob ok
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hf))
  linarith only [a,e]

def certified (g : A n) (F : Finset (Fin n)) (l : Look n u) (W : ℝ)
    (v : Panel n u m) := F.filter fun x => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ W^8

theorem Trained.often (h : Trained hb hf l W t) (hm : 0 < m) (hw : 4 ≤ W)
    (a : ((close g d W).card:ℝ) ≤ (colour g d).card * W^5)
    (b : (n:ℝ)*(2/W)^m ≤ 1) (c : (m:ℝ)*t ≤ 1/8) :
    1/2 ≤ (run hb hf u m).prob
      (fun v => (colour g d).card ≤ 2*(certified g (colour g d) l W v).card) := by
  apply many_good _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ W^8)
  let μ := run hb hf u m
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => W^8 < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ W^8))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h.missed m) (h.deleted hm hw a b)).trans (by
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)])

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.PinnedMean
/-! Signed averaging with some inverse images required to lie in F.
The cost is unnormalised. There is no conditioning on a null event. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P T : Tuples n p} {z y : Tuples n b} {f : Tuples n b → ℝ}

lemma joint_test (P T : Tuples n p) (z : Tuples n b) (μ : Law B) (f : Tuples n b → ℝ) :
    μ.mean (fun v => bit (v • T = P) * f (v • z)) =
      ∑ y, f y * μ.prob (fun v => v • T = P ∧ v • z = y) := by
  simp_rw [Law.prob,← μ.scale]
  rw [← μ.linear_sum univ (fun y v => f y * bit (v • T = P ∧ v • z = y))]
  apply μ.congr
  intro v _
  rw [sum_eq_single_of_mem (v • z) (mem_univ _) (fun _ _ ne => by
    rw [bit_no (fun h => ne h.2.symm),mul_zero]),bit_and,bit_yes rfl,mul_one,mul_comm]

lemma joint_bound (hm : μ.Mixes (Tuples n (p+b)) ε)
    (hf : Avoids P f) (ht : Apart T z) :
    |μ.mean (fun v => bit (v • T = P) * f (v • z))| ≤
      (|∑ y, f y| + ε*(∑ y, |f y|)) * (slots n (p+b))⁻¹ := by
  let w := (slots n (p+b))⁻¹
  have hw : 0 ≤ w := by unfold w slots;positivity
  let prob (y : Tuples n b) := μ.prob (fun v => v • T = P ∧ v • z = y)
  have e : |∑ y, f y * (prob y - w)| ≤ (∑ y, |f y|) * (ε*w) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro y _
    by_cases h : f y = 0
    · simp [h]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (prescriptions P T y z hm (hf y h) ht) (abs_nonneg _)
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul] at e
  rw [joint_test]
  change |∑ y, f y * prob y| ≤ _ * w
  have add_abs (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa using abs_add_le (x-y) y
  refine (add_abs _ ((∑ y, f y)*w)).trans ?_
  rw [abs_mul,abs_of_nonneg hw]
  exact (add_le_add_left e _).trans_eq (by ring)

lemma one_pin (hm : μ.Mixes (Tuples n (p+b)) ε) (he : 0 ≤ ε)
    (P T : Tuples n p) (z : Tuples n b) (hf : Avoids P f) :
    |μ.mean (fun v => bit (v • T = P) * f (v • z))| ≤
      (|∑ y, f y| + ε*(∑ y, |f y|)) * (slots n (p+b))⁻¹ := by
  by_cases ht : Apart T z
  · exact joint_bound hm hf ht
  have e (v : A n) : bit (v • T = P) * f (v • z) = 0 := by
    by_cases h : v • T = P
    · have g : f (v • z) = 0 := by
        by_contra ne
        apply ht
        apply Apart.of_smul v
        rw [h]
        exact hf _ ne
      rw [g,mul_zero]
    rw [bit_no h,zero_mul]
  rw [μ.congr (fun v _ => e v),μ.const,abs_zero]
  unfold slots
  positivity

theorem pin_forward (hm : μ.Mixes (Tuples n (p+b)) ε) (he : 0 ≤ ε)
    (F : Finset (Fin n)) (z : Tuples n b) (hf : Avoids P f) :
    |μ.mean (fun v => bit (pin P F v) * f (v • z))| ≤
      slots F.card p * ((|∑ y, f y| + ε*(∑ y, |f y|)) * (slots n (p+b))⁻¹) := by
  simp_rw [bit_pin,sum_mul]
  rw [μ.linear_sum _ (fun T v => bit (v • T = P)*f (v • z)),← trays_card,
    ← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => one_pin hm he P _ z hf)

theorem pin_inversepoint (hm : μ.Mixes (Tuples n (p+b)) ε) (he : 0 ≤ ε)
    (F : Finset (Fin n)) (z : Tuples n b) (hy : Apart P y) :
    μ.prob (fun v => pin P F v ∧ v⁻¹ • y = z) ≤
      slots F.card p * ((1+ε) * (slots n (p+b))⁻¹) := by
  let f (w : Tuples n b) : ℝ := if w = y then 1 else 0
  have hf : Avoids P f := by
    intro w hw
    have eq : w = y := by by_contra h;simp [f,h] at hw
    rw [eq]
    exact hy
  have q := pin_forward hm he F z hf
  have e (v : A n) : bit (pin P F v ∧ v⁻¹ • y = z) = bit (pin P F v)*f (v • z) := by
    rw [bit_and,show (v⁻¹ • y = z) = (v • z = y) by
      exact propext (eq_comm.trans eq_inv_smul_iff)]
    by_cases h : v • z = y <;> simp [f,h]
  rw [Law.prob,μ.congr (fun v _ => e v)]
  refine (le_abs_self _).trans (q.trans_eq ?_)
  simp [f,apply_ite abs]

end Babai.Alt
end

noncomputable section -- Babai.PinCost
/-! Coarse slot bounds. Constants to the power k are harmless here.
They avoid all implicit uniform estimates on falling factorials. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

def chargePins (n f p : ℕ) := (2*(f:ℝ)/n)^p

lemma chargePins_nn (n f p : ℕ) : 0 ≤ chargePins n f p := by
  unfold chargePins
  positivity

lemma slot_split (n p b : ℕ) :
    slots n (p+b) = slots (n-b) p * slots n b := by
  have e := Nat.descFactorial_mul_descFactorial (n:=n) (k:=b) (m:=p+b) (by omega)
  rw [Nat.add_sub_cancel] at e
  unfold slots
  exact_mod_cast e.symm

lemma slot_ratio (hn : 0 < n) (hp : 2*(p+b) ≤ n) (f : ℕ) :
    slots f p * (slots n (p+b))⁻¹ ≤ chargePins n f p * (slots n b)⁻¹ := by
  have low : ((n:ℝ)/2)^p ≤ slots (n-b) p := by
    have l : (n:ℝ)/2 ≤ ((n-b+1-p:ℕ):ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      exact_mod_cast (show n ≤ (n-b+1-p)*2 by omega)
    refine (pow_le_pow_left₀ (by positivity) l _).trans ?_
    unfold slots
    exact_mod_cast Nat.pow_sub_le_descFactorial (n-b) p
  rw [slot_split,mul_inv,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (slots_pos (by omega)).le)
  refine (mul_le_mul (slots_le f p) (inv_anti₀ (by positivity) low)
    (inv_nonneg.mpr (slots_pos (by omega)).le) (by positivity)).trans_eq ?_
  rw [← div_eq_mul_inv,← div_pow,chargePins,div_div_eq_mul_div,mul_comm]

lemma pay_slots (hn : 0 < n) (hp : 2*(p+b) ≤ n) (f : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    slots f p * (x*(slots n (p+b))⁻¹) ≤
      chargePins n f p * y * (slots n b)⁻¹ := by
  rw [mul_left_comm,mul_comm (chargePins n f p),mul_assoc]
  exact mul_le_mul hxy (slot_ratio hn hp f)
    (by unfold slots;positivity) (hx.trans hxy)

lemma pin_upper (hn : 0 < n) (hp : 2*p ≤ n) (P : Tuples n p) (F : Finset (Fin n))
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1) :
    μ.prob (pin P F) ≤ 2 * chargePins n F.card p := by
  have e := slot_ratio (p:=p) (b:=0) hn (by omega) F.card
  simp only [Nat.add_zero,show slots n 0 = 1 by simp [slots],inv_one,mul_one] at e
  refine (pin_cost P F hm).2.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (by linarith) e (by unfold slots;positivity) (by norm_num)

lemma pin_lower (hn : 0 < n) (P : Tuples n p) (F : Finset (Fin n)) (hf : 2*p ≤ F.card)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) :
    (1/2:ℝ)*((F.card:ℝ)/(2*n))^p ≤ μ.prob (pin P F) := by
  have cop : F.card ≤ n := by simpa using card_le_univ F
  refine le_trans ?_ (pin_cost P F hm).1
  have t : ((F.card:ℝ)/(2*n))^p ≤ slots F.card p * (slots n p)⁻¹ := by
    rw [← div_div,div_pow,div_eq_mul_inv]
    exact mul_le_mul (slots_pow hf)
      (inv_anti₀ (slots_pos (by omega)) (slots_le n p))
      (by positivity) (by unfold slots;positivity)
  rw [mul_left_comm (slots _ _)]
  exact mul_le_mul (by linarith) t (by positivity) (by linarith)

end Babai.Alt
end
