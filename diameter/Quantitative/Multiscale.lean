import Improved.AtomCollision

/-!
# Combining the list estimates at many scales

For a one-letter probability p truncate the factor p^b at a threshold t^b.
The cost of lowering the threshold from u to t is at most u^b times
the mass of the atoms above t. Summing these costs allows one fixed
positive b in both tuple tails.
-/

open Finset Real Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Tails
open Classical Rates

variable {n h m j : ℕ} {J B S : Finset (A n)} {H b t u X r θ a ρ σ : ℝ}

def clipped (J : Finset (A n)) (b t : ℝ) :=
  ∑ i, ∑ j, ((branch J i j).card:ℝ) *
    min (((branch J i j).card:ℝ)^b) (((J.card:ℝ)*t)^b)

lemma first_clip (H : ℝ) (hb : 0 ≤ b) (hu : 1 ≤ u) (J : Finset (A n)) :
    ∑ i, ∑ j, potential H b (branch J i j) ≤ clipped J b u := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have sub := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (branch_sub J i j))).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg J.card) hu)
  rw [min_eq_left (rpow_le_rpow (by positivity) sub hb)]
  exact mul_le_of_le_one_left (by positivity) (bit_le _)

lemma last_clip (J : Finset (A n)) (ht : 0 ≤ t) (b : ℝ) :
    clipped J b t ≤ n * t^b * ((J.card:ℝ)*(J.card:ℝ)^b) := by
  unfold clipped
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg (α:=ℝ) (branch J i j).card)).trans_eq ?_
  simp only [← sum_mul,branch_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) ht]
  ring

lemma clamp_ineq {p v w : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (hb : 0 ≤ b) :
    p*min (p^b) (w^b) ≤ p*min (p^b) (v^b) + p*bit (v < p)*w^b := by
  by_cases e : v < p
  · rw [bit_yes e,mul_one]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp).trans
      (le_add_of_nonneg_left (mul_nonneg hp (le_min (by positivity) (by positivity))))
  rw [bit_no e,mul_zero,zero_mul,add_zero,min_eq_left (rpow_le_rpow hp (not_lt.mp e) hb)]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hp

lemma clipped_add (J : Finset (A n)) (ht : 0 < t) (hb : 0 ≤ b) :
    clipped J b u ≤ clipped J b t + hits J (popular J t) * ((J.card:ℝ)*u)^b := by
  have e (i : Fin n) :
      ∑ j, ((branch J i j).card:ℝ)*bit ((J.card:ℝ)*t < (branch J i j).card) =
      ∑ x ∈ J, bit (x.val i ∈ popular J t i) := by
    rw [← branch_cost]
    unfold popular
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    split <;> rename_i h
    · rw [bit_yes h,mul_one]
    rw [bit_no h,mul_zero]
  unfold clipped hits
  simp_rw [← e]
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun j _ => clamp_ineq (by positivity) (by positivity) hb

lemma clipped_step (hu : 0 ≤ u) (ht : 0 < t) (hb : 0 ≤ b)
    (h : AvoidLists B H t⁻¹ X) (big : H ≤ (J.card:ℝ)) (sub : J ⊆ B) (hH : 0 < H)
    (saving : X * u^b ≤ (n:ℝ)^(-b)) :
    clipped J b u ≤ clipped J b t + n * (n:ℝ)^(-b) * ((J.card:ℝ)*(J.card:ℝ)^b) := by
  have hit := h J sub big (popular J t) (width (hH.trans_le big) ht)
  refine (clipped_add J ht hb).trans (add_le_add_right ?_ _)
  refine (mul_le_mul_of_nonneg_right hit (by positivity : 0 ≤ ((J.card:ℝ)*u)^b)).trans ?_
  rw [mul_rpow (Nat.cast_nonneg _) hu]
  have q := mul_le_mul_of_nonneg_left saving
    (show 0 ≤ (n:ℝ) * ((J.card:ℝ)*(J.card:ℝ)^b) by positivity)
  linarith only [q]

def momentPower : ℝ := 567/10000
def edge (j : ℕ) : ℝ := if j = 0 then 861/1000 else (1099/1000)/((j:ℝ)+1)
def weight (j : ℕ) : ℝ := (979/10^4)/((j:ℝ)+1)
def cutoffAtom (n j : ℕ) := atomCap n (edge j)

lemma edge_pos (j : ℕ) : 0 < edge j := by unfold edge;split <;> positivity
lemma weight_pos (j : ℕ) : 0 < weight j := by unfold weight;positivity

lemma saving_step (hn : 1 ≤ n) (j : ℕ) :
    listLoss n (weight (j+1)) * cutoffAtom n j ^ momentPower ≤ (n:ℝ)^(-momentPower) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [listLoss,cutoffAtom,atomCap,← rpow_mul np.le,← rpow_add np]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  unfold weight edge momentPower
  by_cases u : j = 0
  · subst j; norm_num
  simp only [ite_eq_right u]
  push_cast
  field_simp
  linarith only [Nat.one_le_cast (α:=ℝ) |>.mpr (show 1 ≤ j by omega)]

lemma clipped_chain (hn : 1 ≤ n) (hH : 0 < H)
    (high : ∀ J ⊆ B, H ≤ (J.card:ℝ) → hits J (popular J ((n:ℝ)^(-139/1000:ℝ))) ≤
      (n:ℝ)*J.card*(n:ℝ)^(-momentPower))
    (hitsBound : ∀ j, j < m →
      AvoidLists B H (cutoffAtom n (j+1))⁻¹ (listLoss n (weight (j+1)))) (sub : J ⊆ B)
    (big : H ≤ (J.card:ℝ)) :
    ∑ i, ∑ j, potential H momentPower (branch J i j) ≤
      clipped J momentPower (cutoffAtom n m) +
        (m+1:ℝ) * (n * (n:ℝ)^(-momentPower) * ((J.card:ℝ)*(J.card:ℝ)^momentPower)) := by
  have hb : 0 ≤ momentPower := by norm_num [momentPower]
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  induction m with
  | zero =>
    have a : cutoffAtom n 0 = (n:ℝ)^(-139/1000:ℝ) := by
      unfold cutoffAtom atomCap edge
      norm_num
    rw [Nat.cast_zero,zero_add,one_mul,a]
    apply (first_clip H hb (le_refl 1) J).trans
    apply (clipped_add J (rpow_pos_of_pos np _) hb).trans
    apply add_le_add le_rfl
    rw [mul_one]
    apply (mul_le_mul_of_nonneg_right (high J sub big) (by positivity : 0 ≤ (J.card:ℝ)^momentPower)).trans
    exact le_of_eq (by ring)
  | succ m ih =>
    have u : 0 ≤ cutoffAtom n m := by unfold cutoffAtom atomCap;positivity
    have t : 0 < cutoffAtom n (m+1) := by unfold cutoffAtom atomCap;positivity
    have e := clipped_step u t hb (hitsBound m (by omega)) big sub hH (saving_step hn m)
    rw [Nat.cast_succ]
    linarith only [e,ih (fun j hj => hitsBound j (by omega))]

def clipCost (n m : ℕ) :=
  (n:ℝ) * (cutoffAtom n m ^ momentPower + (m+1:ℝ)*(n:ℝ)^(-momentPower))

theorem multiscale (hn : 1 ≤ n) (hH : 0 < H)
    (high : ∀ J ⊆ B, H ≤ (J.card:ℝ) → hits J (popular J ((n:ℝ)^(-139/1000:ℝ))) ≤
      (n:ℝ)*J.card*(n:ℝ)^(-momentPower))
    (hitsBound : ∀ j, j < m →
      AvoidLists B H (cutoffAtom n (j+1))⁻¹ (listLoss n (weight (j+1)))) :
    OneStep B H momentPower (clipCost n m) := by
  intro J sub big
  have t : 0 ≤ cutoffAtom n m := by unfold cutoffAtom atomCap;positivity
  unfold clipCost
  linarith only [clipped_chain hn hH high hitsBound sub big,last_clip J t momentPower]

/-- One packing experiment for each successive atom threshold. -/
lemma pack_scale {μ : Law (ball S r)} (hn : Large n) (ht : 0 ≤ θ) (mc : (m:ℝ)+1 ≤ 10^6) (cost : θ*((m:ℝ)+1) ≤ 9/10)
    (hR : 0 ≤ r) (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (g : volume S (4*r) ≤ (1+θ/100)*volume S r)
    (l : log (n:ℝ) ≤ θ*volume S r/100) (hj : j < m) :
    AvoidLists (ball S r) (closeCut θ (volume S r)) (cutoffAtom n (j+1))⁻¹
      (listLoss n (weight (j+1))) := by
  have k : (↑(j+1:ℕ):ℝ)+1 ≤ (m:ℝ)+1 := add_le_add_left (Nat.cast_le.mpr hj) _
  have pre := (mul_le_mul_of_nonneg_left k ht).trans cost
  have x : weight (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 979/10^4 := div_mul_cancel₀ _ (by positivity)
  have y : edge (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 1099/1000 := by
    rw [edge,ite_eq_right (Nat.succ_ne_zero _)]
    exact div_mul_cancel₀ _ (by positivity)
  have z : Test (j+1) (edge (j+1)) (weight (j+1)) :=
    ⟨k.trans mc,by linarith only [x],by linarith only [y]⟩
  have sz : 4 ≤ n := by have := hn.size;omega
  exact tight_lists_of_budget sz hR sep mix (exp_pos _) (by unfold listLoss;positivity)
    (tight_record_budget (by omega) ht pre l g) (z.tally_cost hn)

structure Ladder (m : ℕ) (θ ρ σ : ℝ) : Prop where
  count : (m:ℝ)+1 ≤ 10^6
  price : θ*(m+1:ℝ) ≤ 9/10
  rho : 0 ≤ ρ
  profit : σ+1/10^12 ≤ momentPower*(ρ-edge m)

namespace Ladder
variable (z : Ladder m θ ρ σ)
include z

lemma fraction (hn : Large n) :
    clipCost n m ≤ (n:ℝ)/2 * (n:ℝ)^(-σ) * ((n:ℝ)^(-(1-ρ)))^momentPower := by
  have np := hn.pos
  have e : (n:ℝ)^(-momentPower) ≤ cutoffAtom n m ^ momentPower := by
    rw [cutoffAtom,atomCap,← rpow_mul np.le]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    unfold momentPower
    linarith only [edge_pos m]
  have room : 2*((m:ℝ)+2) ≤ (n:ℝ)^(1/10^12:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn.log,z.count]) (add_one_le_exp _)
  have g : 2*((m:ℝ)+2) * cutoffAtom n m ^ momentPower ≤
      (n:ℝ)^(-σ) * ((n:ℝ)^(-(1-ρ)))^momentPower := by
    unfold cutoffAtom atomCap
    rw [← rpow_mul np.le,← rpow_mul np.le,← rpow_add np]
    refine (mul_le_mul_of_nonneg_right room (by positivity)).trans ?_
    rw [← rpow_add np]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [z.profit])
  unfold clipCost
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (show 0 ≤ (m+1:ℝ) by positivity)) np.le,
    mul_le_mul_of_nonneg_left g np.le]

lemma fraction_cost (hn : Large n) (hh : 2*h ≤ n) :
    clipCost n m ^ h ≤ slots n h * decay n h σ * (threshold n h ρ)^momentPower := by
  have p := hn.pos
  refine (pow_le_pow_left₀ (by unfold clipCost cutoffAtom atomCap;positivity)
    (z.fraction hn) h).trans ?_
  rw [mul_pow,mul_pow,← rpow_mul_natCast p.le,decay,threshold,
    ← rpow_mul_natCast (show 0 ≤ (n:ℝ)^(-(1-ρ)) by positivity),
    mul_comm momentPower (h:ℝ),rpow_natCast_mul (by positivity),← rpow_mul_natCast p.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slots_pow hh) (by positivity)) (by positivity)

theorem tail {μ : Law (ball S r)}
    (hn : Large n) (hR : 0 ≤ r)
    (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (ht : 0 ≤ θ) (g : volume S (4*r) ≤ (1+θ/100)*volume S r)
    (ph : 1 ≤ h) (hh : 2*h ≤ n) (l : (h:ℝ)*log n ≤ θ*volume S r/100)
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (big : exp ((1-θ)*volume S r) ≤ J.card) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h σ) := by
  have h1 : 1 ≤ n := by have := hn.size;omega
  have sz := (le_mul_of_one_le_left hn.plus.le (Nat.one_le_cast.mpr ph)).trans l
  have enough : (n:ℝ) ≤ closeCut θ (volume S r) := by
    rw [closeCut,←Real.log_le_iff_le_exp hn.pos]
    have small : θ ≤ 9/10 := (le_mul_of_one_le_right ht (by
      linarith only [Nat.cast_nonneg (α:=ℝ) m] : 1 ≤ (m+1:ℝ))).trans z.price
    linarith only [sz,volume_nonneg S r,mul_le_mul_of_nonneg_right small (volume_nonneg S r)]
  have a : ∀ W ⊆ ball S r, closeCut θ (volume S r) ≤ (W.card:ℝ) →
      hits W (popular W ((n:ℝ)^(-139/1000:ℝ))) ≤ (n:ℝ)*W.card*(n:ℝ)^(-momentPower) := by
    intro W set b
    unfold momentPower
    exact first_scale hn hR sep set (enough.trans b)
  have t := multiscale (n:=n) (m:=m) (B:=ball S r) (H:=closeCut θ (volume S r))
    h1 (exp_pos _) a (fun j hj => pack_scale hn ht z.count z.price hR sep mix g sz hj)
  exact t.tail (by unfold clipCost cutoffAtom atomCap;positivity) sub hj
    (by norm_num [momentPower]) (by unfold threshold;positivity)
    (close_terminal h1 z.rho l big) (z.fraction_cost hn hh)

end Ladder
end Babai.Alt.Tails
