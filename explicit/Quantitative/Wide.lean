import Quantitative.Multiscale
import Quantitative.Residual

/-!
# A wider range of admissible tuple levels

In the dense test the contribution of the slots and the tail is at most
n^((1-δ/2)h). Keeping the two factors together, the worst value occurs
at h = 2q. We can then afford twice the parameter δ/2 in the regime.
The coefficient 0.245 is just below the limit imposed by the cost of
discarding pins at that endpoint.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

lemma sharp_ratio (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f) :
    chargePins n f d ≤ cost n (chargePins n f p) ((501/1000:ℝ)*((p:ℝ)-d)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have base : 1 ≤ (2*(f:ℝ)/n) * (n:ℝ)^(501/1000:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    calc
      (n:ℝ) = (n:ℝ)^(499/1000:ℝ)*(n:ℝ)^(501/1000:ℝ) := by
        rw [← rpow_add hp];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) f]) (by positivity)
  have e := one_le_pow₀ (n:=p-d) base
  rw [mul_pow,← rpow_mul_natCast hp.le,Nat.cast_sub hd] at e
  have b := le_mul_of_one_le_right (chargePins_nn n f d) e
  unfold cost chargePins at *
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le hd] at b

lemma sharp_drop (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (h : (501/1000:ℝ)*((p:ℝ)-d) + z ≤ x) :
    chargePins n f d * (n:ℝ)^z ≤ cost n (chargePins n f p) x := by
  rw [mul_comm]
  exact pay hn (chargePins_nn _ _ _) (le_refl _) (by linarith only [h])
    (by positivity) (sharp_ratio hn hd hf)


lemma tight_retained (hp : (p:ℝ)+q ≤ k+x)
    (hq : q ≤ h) (hh : h ≤ 2*q) (hk : 2*h ≤ k)
    (small : 2201*x ≤ (4/1000:ℝ)*q) :
    (501/1000:ℝ)*((p:ℝ)-(min p (k-2*h):ℕ)) + (-(755/1000:ℝ)*h) ≤ -2200*x := by
  have y : (q:ℝ) ≤ h := by exact_mod_cast hq
  have z : (h:ℝ) ≤ 2*q := by exact_mod_cast hh
  rw [Nat.cast_min,Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  rcases le_total (p:ℝ) ((k:ℝ)-2*h) with l|l
  · rw [min_eq_left l]
    linarith only [y,small,Nat.cast_nonneg (α:=ℝ) q]
  rw [min_eq_right l]
  linarith only [hp,z,small]

lemma tight_signed (hn : 1 ≤ n) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (hp : (p:ℝ)+q ≤ k+x) (hq : q ≤ h) (hh : h ≤ 2*q) (hk : 2*h ≤ k)
    (small : 2201*x ≤ (4/1000:ℝ)*q) :
    chargePins n f (min p (k-2*h)) * threshold n h (245/1000) ≤
      cost n (chargePins n f p) (-2200*x) := by
  rw [threshold,show (1-245/1000:ℝ) = 755/1000 by norm_num]
  exact sharp_drop hn (min_le_left _ _) hf (tight_retained hp hq hh hk small)

lemma tight_dense (hn : 1 ≤ n) (hh : h ≤ 2*q)
    (hd : δ ≤ 12/1000) (small : 600*x ≤ (δ-41*γ/20)*q) :
    slots n h * decay n h (δ/2) * (splitAt n q (41*γ/80))⁻¹ ^ 4 ≤ (n:ℝ)^(-600*x) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h2 : (h:ℝ) ≤ 2*q := by exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slots_le n h) (decay_nn n h (δ/2))) (by positivity)).trans ?_
  rw [splitAt,decay,← rpow_natCast,← rpow_add hp,← rpow_neg hp.le,
    ← rpow_mul_natCast hp.le,← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  push_cast
  linarith only [small,mul_le_mul_of_nonneg_left h2 (by linarith only [hd] : 0 ≤ 1-δ/2)]


lemma tight_spread (hn : 1 ≤ n) (small : 4000*x ≤ γ*q) :
    splitAt n q (41*γ/80) * (threshold n q γ * splitAt n q (41*γ/80)) ≤ (n:ℝ)^(-100*x) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [splitAt,threshold,← rpow_add hp,← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith only [small])

structure WideRegime (n k p q : ℕ) (x γ δ σ : ℝ) : Prop where
  size : 1 ≤ n
  side : 4*q ≤ k
  above : (p:ℝ)+q ≤ k+x
  pos : 0 ≤ x
  room : 64 ≤ (n:ℝ)^x
  base : 100*x ≤ (1/10:ℝ)*q
  spike : 4000*x ≤ γ*q
  dense : 600*x ≤ (δ-41*γ/20)*q
  sparse : 100*x ≤ σ*q
  delta : 0 ≤ δ
  shapes : countShapes q ≤ (n:ℝ)^(365*x)
  patterns : ∀ h, q ≤ h → h ≤ 2*q → patternLoss h ≤ (n:ℝ)^(1450*x)

variable (r : WideRegime n k p q x γ δ σ)

include r

lemma WideRegime.spike_cost (hf : (n:ℝ)^(499/1000:ℝ) ≤ f) :
    spikeLoss n f p (min p (k-q)) (splitAt n q (41*γ/80)) (threshold n q γ) (decay n q σ) ≤
      cost n (chargePins n f p) (-95*x) := by
  have w := chargePins_nn n f p
  have t := mul_le_mul_of_nonneg_left (tight_spread r.size r.spike) w
  have u := Rates.sparse r.size ((rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr r.size) (by norm_num : (47/100:ℝ) ≤ 499/1000)).trans hf) r.above r.pos (by linarith only [r.side]) r.sparse
  have b := (mono r.size w (show -100*x ≤ -99*x by linarith only [r.pos]))
  have e := shift r.size w r.room (show x+-99*x ≤ -95*x by linarith only [r.pos])
  have g := nn n w (-99*x)
  change _ ≤ cost n (chargePins n f p) (-100*x) at t
  unfold spikeLoss
  linarith only [t,u,b,e,g]

lemma WideRegime.tight_piece (hd : δ ≤ 12/1000) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f) (lq : q ≤ h) (hq : h ≤ 2*q) :
    pieceLoss n f p h (min p (k-2*h)) (threshold n h (245/1000)) (decay n h (δ/2))
      (splitAt n q (41*γ/80)) 0 ≤
        cost n (chargePins n f p) (-590*x) := by
  have w := chargePins_nn n f p
  have t := mul_le_mul_of_nonneg_left (tight_dense r.size hq hd r.dense) w
  have hb : 2201*x ≤ (4/1000:ℝ)*q := by
    linarith only [r.dense,r.spike,r.pos,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q)]
  have u := tight_signed r.size hf r.above lq hq (by linarith only [r.side,hq]) hb
  have e := pay r.size w (r.patterns h lq hq)
    (show 1450*x+-2200*x ≤ -595*x by linarith only [r.pos]) (patternLoss_nn h) u
  have b := mono r.size w (show -600*x ≤ -595*x by linarith only [r.pos])
  have j := shift r.size w r.room (show x+-595*x ≤ -590*x by linarith only [r.pos])
  have g := nn n w (-595*x)
  change _ ≤ cost n (chargePins n f p) (-600*x) at t
  unfold pieceLoss
  linarith only [t,b,e,j,g]

lemma WideRegime.square_cost (f : ℕ) :
    2*chargePins n f p * (4*(countShapes q * cost n (chargePins n f p) (-590*x)
      + 2*cost n (chargePins n f p) (-95*x))) ≤
      cost n (chargePins n f p) (-46*x)^2 := by
  have hn := r.size
  have w := chargePins_nn n f p
  have b := shift hn w r.shapes (show 365*x+-590*x ≤ -95*x by linarith only [r.pos])
  have e := shift hn w r.room (show x+-95*x ≤ -92*x by linarith only [r.pos])
  have j := nn n w (-95*x)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have eq : cost n (chargePins n f p) (-46*x)^2 =
      chargePins n f p * cost n (chargePins n f p) (-92*x) := by
    rw [cost,cost,mul_pow,← rpow_mul_natCast hp.le,
      show (-46*x)*(↑(2:ℕ)) = -92*x by push_cast;ring]
    ring
  rw [eq,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [e,b,j]) w

theorem WideRegime.tight_tests (hd : δ ≤ 12/1000) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (tail₁ : ν.Tail (Tuples n q) (threshold n q γ) (decay n q σ))
    (tail₂ : ∀ h, q ≤ h → h ≤ 2*q → ν.Tail (Tuples n h)
      (threshold n h (245/1000)) (decay n h (δ/2))) :
    SplitTests ν k p q f (cost n (chargePins n f p) (-46*x)) := by
  have hk := r.side
  refine ⟨min p (k-q),_,_,splitAt n q (41*γ/80),_,_,
    min_le_left _ _,by omega,threshold_nn _ _ _,decay_nn _ _ _,split_pos r.size _ _,
    nn _ (chargePins_nn _ _ _) _,tail₁,r.spike_cost hf,?_,r.square_cost f⟩
  intro h hq hi
  exact ⟨min p (k-2*h),_,_,min_le_left _ _,by omega,threshold_nn _ _ _,
    tail₂ h hq hi,r.tight_piece hd hf hq hi⟩

omit r
structure JointTails (ν : Law C) (q : ℕ) (γ δ σ : ℝ) : Prop where
  limit : δ ≤ 12/1000
  sparse : ν.Tail (Tuples n q) (threshold n q γ) (decay n q σ)
  dense : ∀ h, q ≤ h → h ≤ 2*q →
    ν.Tail (Tuples n h) (threshold n h (245/1000)) (decay n h (δ/2))



/-- With a wide level range the pattern count and the prediction list
must be charged separately. Each still fits within the covariance saving. -/
def widthRate (η : ℝ) := 44*η/10

def listRate (η : ℝ) := 92*η/10

structure WideSetup (n k q : ℕ) (η γ δ σ : ℝ) : Prop where
  hk : k+2 ≤ n
  large : 2*k ≤ n
  pos : 1 ≤ k
  bottom : 32768 ≤ k
  lo : 4*q ≤ k
  hi : k ≤ 4*q+3
  ep : 0 < η
  room : 8*(k:ℝ) ≤ (n:ℝ)^(180*η)
  high : (8:ℝ)^6 ≤ (n:ℝ)^η
  enough : 300 + log (n:ℝ) ≤ (n:ℝ)^(η/10)
  divisors : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ η/10*(j:ℝ)
  base : 100*η ≤ 1/10
  spike : 4000*η ≤ γ
  dense : 600*η ≤ δ-41*γ/20
  sparse : 100*η ≤ σ

variable (cfg : WideSetup n k q η γ δ σ) {P : Tuples n p}

include cfg

lemma WideSetup.one : 1 ≤ n := by linarith [cfg.hk]


lemma WideSetup.base_size : 8 ≤ 8*(k:ℝ) := by
  linarith only [show (1:ℝ) ≤ k from Nat.one_le_cast.mpr cfg.pos]

lemma WideSetup.power (j : ℕ) (c : ℝ) (bound : (180:ℝ)*j ≤ c*q) :
    (8*(k:ℝ))^j ≤ (n:ℝ)^(c*(η*q)) := by
  have p := (Nat.cast_pos (α:=ℝ) |>.mpr cfg.one)
  refine (pow_le_pow_left₀ (by positivity) cfg.room _).trans ?_
  rw [← rpow_mul_natCast p.le]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  linarith only [mul_le_mul_of_nonneg_right bound cfg.ep.le]

lemma WideSetup.excess (pk : p ≤ k) : 4*8^p ≤ (n:ℝ)^(η*q) := by
  have b := cfg.high
  have pq : p+1 ≤ 6*q := by have := cfg.hi; have := cfg.bottom; omega
  have y : ((n:ℝ)^η)^q ≤ (n:ℝ)^(η*q) := (rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm.le
  apply le_trans _ ((pow_le_pow_left₀ (by norm_num) b _).trans y)
  rw [← pow_mul]
  exact le_trans (by rw [pow_succ']; gcongr; norm_num : 4*(8:ℝ)^p ≤ 8^(p+1))
    (pow_le_pow_right₀ (by norm_num) pq)

lemma WideSetup.local (hp : (p:ℝ)+q ≤ k+η*q) : WideRegime n k p q (η*q) γ δ σ := by
  have q0 : 0 ≤ (q:ℝ) := by positivity
  have kp := cfg.pos
  have hi := cfg.hi
  have lo := cfg.lo
  have q0' : (100:ℝ) ≤ q := by exact_mod_cast (show 100 ≤ q by have := cfg.bottom; omega)
  have hr := cfg.base_size
  have b : 8*(q:ℝ) ≤ 8*k := by exact_mod_cast (show 8*q ≤ 8*k by omega)
  have e := cfg.ep
  refine ⟨cfg.one,lo,hp,by positivity,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have u := cfg.excess (show 2 ≤ k by have := cfg.bottom; omega)
    norm_num at u
    exact le_trans (by norm_num) u
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right cfg.base q0
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right cfg.spike q0
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right cfg.dense q0
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right cfg.sparse q0
  · linarith only [cfg.dense,cfg.spike,cfg.ep]
  · exact (count_price (le_refl q) b hr).trans (cfg.power _ _ (by
      push_cast
      linarith only [q0']))
  intro h _ hh
  have lh : 8*(h:ℝ) ≤ 8*k := by exact_mod_cast (show 8*h ≤ 8*k by omega)
  exact (pattern_price (le_refl h) lh hr).trans (cfg.power _ _ (by
    push_cast
    linarith only [q0',show (h:ℝ) ≤ 2*q by exact_mod_cast hh]))

theorem tight_covariance (pk : p ≤ k) (hp : (p:ℝ)+q ≤ k+η*q)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (off : Avoids P u) (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hc : C.Nonempty) (tails : JointTails (Law.uniform hc) q γ δ σ) :
    Cost μ (pin P F) C (shifted u)
      (cost n (chargePins n F.card p) (-46*(η*q)) * energy u) :=
  split_covariance cfg.hk cfg.large pk cfg.pos hm hu off F hc
    (nn _ (chargePins_nn _ _ _) _) ((cfg.local hp).tight_tests tails.limit hf tails.sparse tails.dense)


lemma wide_layer_price (pk : p ≤ k) (f : ℕ) {s l : ℝ}
    (hs : s ≤ (n:ℝ)^(-40*(η*q))) (hl : l ≤ (n:ℝ)^(38*(η*q))) :
    s * (2*chargePins n f p) + l*cost n (chargePins n f p) (-46*(η*q)) ≤
      cost n (chargePins n f p) (-(η*q)) * rate n k η := by
  have hn : 1 ≤ n := cfg.one
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have high : 2 ≤ (n:ℝ)^(η*q) := by
    have b := cfg.excess pk
    linarith only [b,one_le_pow₀ (show (1:ℝ) ≤ 8 by norm_num) (n:=p)]
  have w := chargePins_nn n f p
  have e := shift hn w high (show η*q+-40*(η*q) ≤ -8*(η*q) by linarith only [mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have y := shift hn w hl (show 38*(η*q)+-46*(η*q) ≤ -8*(η*q) by linarith only [mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have z := shift hn w high (show η*q+-8*(η*q) ≤ -(η*q) + -(η*k) by
    have t : (k:ℝ) ≤ 5*q := by exact_mod_cast (show k ≤ 5*q by have := cfg.hi; have := cfg.bottom; omega)
    linarith only [mul_le_mul_of_nonneg_left t cfg.ep.le,
      mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have first : s * (2*chargePins n f p) ≤ cost n (chargePins n f p) (-8*(η*q)) := by
    refine le_trans ?_ e
    rw [mul_comm s,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs w) (by norm_num)
  have b := (add_le_add first y).trans (show _ ≤ cost n _ _ by
    rw [← two_mul];exact z)
  refine b.trans_eq ?_
  rw [cost,cost,rate,Real.rpow_add hp,← mul_assoc,Real.rpow_neg hp.le (η*k)]

end Rates

variable {s w H : ℝ} {η γ δ σ r : ℝ} {S : Finset (A n)} {t : ℕ}
open Rates

def TightFamily (B : Finset (A n)) (q : ℕ) (H γ δ σ : ℝ) :=
  ∀ C ⊆ B, H ≤ (C.card:ℝ) → ∀ hc : C.Nonempty, JointTails (Law.uniform hc) q γ δ σ

theorem tight_layer (cfg : WideSetup n k q η γ δ σ) (pk : p ≤ k)
    (hp : (p:ℝ)+q ≤ k+η*q) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (lf : 4*k ≤ F.card)
    (hh : 0 < H) (hw : 0 ≤ w) (l : w^p ≤ (n:ℝ)^(38*(η*q)))
    (price : s ≤ (n:ℝ)^(-40*(η*q))) (rpt : Forecast B F s H w)
    (tails : TightFamily B q H γ δ σ) :
    LayerData μ p q (rate n k η) := by
  intro P
  have hn := cfg.one
  have hf' : 0 < (F.card:ℝ) := (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).trans_le hf
  have cost_pos : 0 < Rates.cost n (chargePins n F.card p) (-(η*q)) := by
    unfold Rates.cost chargePins
    positivity
  have pred := rpt.predicts P hn (cfg.excess pk) (by omega) (by linarith only [cfg.large,pk])
    (marginal hm cfg.hk pk) (half_precision cfg.hk cfg.pos)
  refine ⟨_,_,_,_,_,_,_,cost_pos,nn n (chargePins_nn n F.card p) _,pow_nonneg hw _,hh.le,
    wide_layer_price cfg pk F.card price l,pred,?_⟩
  intro u hu off V _ C sub big
  have hc : C.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  have g : (n:ℝ)^(499/1000:ℝ) ≤ (movedSet V F).card := by rw [moved_card];exact hf
  have out := tight_covariance cfg pk hp hm hu off g hc (tails C sub big hc)
  rwa [moved_card] at out

theorem tight_jump (cfg : WideSetup n k q η γ δ σ)
    (hr : 0 ≤ r) (kt : k ≤ t) (top : (t:ℝ) ≤ k + η*q)
    (level : Level S r k) (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (lf : 4*k ≤ F.card)
    (hh : 0 < H) (hw : 1 ≤ w) (l : w^k ≤ (n:ℝ)^(38*(η*q)))
    (price : s ≤ (n:ℝ)^(-40*(η*q))) (rpt : Forecast (ball S r) F s H w)
    (tails : TightFamily (ball S r) q H γ δ σ) :
    Level S (2*(⌈44/η⌉₊:ℝ)*r) t := by
  have le : η ≤ 1 := by linarith only [cfg.base]
  have tq : t ≤ k+q := by
    have e := top.trans (add_le_add_right
      (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) q) le) _)
    exact_mod_cast e
  have lq := cfg.lo
  have hq : k ≤ 5*q := by have := cfg.hi; have := cfg.bottom; omega
  have lg := cfg.large
  have kp := cfg.pos
  obtain ⟨_,μ,hm⟩ := level
  refine promotion hr kt (by omega) (by omega) cfg.ep (by linarith) μ hm ?_
  intro j hj tj
  let p := j-q
  have eq : j = p+q := by unfold p;omega
  have pk : p ≤ k := by omega
  have hi : (p:ℝ)+q ≤ k+η*q := by
    rw [← Nat.cast_add,← eq]
    exact (Nat.cast_le.mpr tj).trans top
  exact ⟨p,q,eq,tight_layer cfg pk hi hm hf lf hh (zero_le_one.trans hw)
    ((pow_le_pow_right₀ hw pk).trans l) price rpt tails⟩

end Babai.Alt
