import Faster.Main

/-!
An unconditional small-support case and a sufficient condition for exponent five. The hypothesis is a single
collision test after m symmetrized steps. The last step uses the same
short words for the whole walk, so the exponent of m is halved.
Based on Improved.Factor and Improved.FastEnd at c477f55.
-/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent
open Diameter250.Fast
variable {n t : ℕ} {a : ℝ}

lemma starting_power {m : ℕ} (past : PastThreshold n t) (ha : 0 < a)
    (hl : a * log (n:ℝ) ≤ log (t:ℝ)) {q : ℕ}
    (steps : log ((q:ℝ)+65536) ≤ log ((m:ℝ)+65536) +
        20073/10000 * log (n:ℝ) * (log (log n) - log (log t))) :
    (q:ℝ) ≤ ((m:ℝ)+65536)*(n:ℝ)^(20073/10000 * log (1/a)) := by
  have l := past.log_n_pos
  have diff : log (log n) - log (log t) ≤ log (1/a) := by
    rw [one_div, log_inv]
    have b := log_le_log (mul_pos ha l) hl
    rw [log_mul ha.ne' l.ne'] at b
    linarith only [b]
  apply le_trans (show (q:ℝ) ≤ (q:ℝ)+65536 by linarith)
  rw [← log_le_log_iff (by positivity) (by have := past.n_pos;positivity),
      log_mul (by positivity) (rpow_pos_of_pos past.n_pos _).ne',log_rpow past.n_pos]
  linarith only [steps,mul_le_mul_of_nonneg_left diff l.le]


def StartFive (S : Finset (A n)) : Prop :=
  ∃ (t m : ℕ) (a c d : ℝ) (μ : Law (Perm (Fin n))),
    PastThreshold n t ∧ 1/10^11 ≤ a ∧ a*log (n:ℝ) ≤ log (t:ℝ) ∧
    c ≤ 399/100 ∧ 0 ≤ d ∧ (m:ℝ) ≤ (n:ℝ)^d ∧
    2*c + d + 20073/10000 * log (1/a) ≤ 89995/10000 ∧
    (∀ g ∈ μ.support, ∃ v ∈ ball S ((n:ℝ)^c), v.val = g) ∧
    collisions t (symmetrize μ ^ m) ≤ 2

theorem finish_five : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → StartFive S → diam S ≤ (n:ℝ)^(5:ℝ) := by
  obtain ⟨l,_,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb (65537*(l:ℝ)) (by norm_num : (0:ℝ)<1/10000),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro S gen h
  obtain ⟨t,m,a,c,d,μ,past,ha,hl,hc,hd,hm,pay,supp,coll⟩ := h
  have ready : Ready n t := by
    unfold Ready
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := climb hn past ready m
  let η := symmetrize μ ^ q
  have m1 : Mixes η (n/3) := all _ (positiveDefinite_symmetrize _) ⟨past.le,coll⟩
  have u := whole n (by have := hn.size;omega) (List.replicate l η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  unfold η at u
  rw [←pow_mul] at u
  rw [show (5:ℝ) = (5-c)+c by ring,rpow_add hn.pos]
  apply Walk.cover (b:=89996/10000-2*c) hn gen (rpow_pos_of_pos hn.pos c).le supp u
    ((div_lt_one hn.pos).mpr big) _ (by linarith only [hc]) (by linarith)
  have num := starting_power past (lt_of_lt_of_le (by norm_num) ha) hl hq
  have first : (m:ℝ)+65536 ≤ 65537*(n:ℝ)^d := by
    linarith only [hm,one_le_rpow hn.one.le hd]
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg l)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right first
    (rpow_pos_of_pos hn.pos _).le) (Nat.cast_nonneg l)).trans
  rw [show 65537*(n:ℝ)^d*(n:ℝ)^(20073/10000*log (1/a))*(l:ℝ) =
      65537*(l:ℝ)*((n:ℝ)^d*(n:ℝ)^(20073/10000*log (1/a))) by ring]
  apply (mul_le_mul_of_nonneg_right small (by positivity)).trans
  rw [← rpow_add hn.pos,← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [pay])

theorem five_of_collision (h : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → StartFive S) : RealBound 5 := by
  apply uniform_real (by norm_num)
  filter_upwards [finish_five,h] with n finish law
  intro S gen
  exact finish gen (law gen)

theorem eighth_budget :
    2*(232/100:ℝ)+17/100+20073/10000*log (1/(1/8)) ≤ 89995/10000 := by
  rw [show (1/(1/8):ℝ) = 2^3 by norm_num, log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9]

end Diameter250.Faster.Independent

end

/-!
A short small-support exit using pairs only. Compare Reduction.Queries,
Reduction.Fixing and Thirteen.Quadratic. We sum the second target over
the whole complement instead of prescribing its value.
-/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm Finset
namespace Diameter250.Faster.Independent
variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w : A n} {x y : Fin n}

private lemma pair_above {B : Finset (A n)} {μ : Babai.Law B} {ε : ℝ} (h : μ.Mixes (Tuples n 2) ε) {a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b) :
    μ.mean (event₂ x y a b) ≤ (1+ε) * (n.descFactorial 2 : ℝ)⁻¹ := by
  have ht := (abs_le.mp (Babai.Law.mixes_iff.mp h (pair x y hxy) (pair a b hab))).2
  have he : (fun u : A n => if u • pair x y hxy = pair a b hab then (1:ℝ) else 0) =
      event₂ x y a b := by
    ext u
    simp only [pair_eq,event₂]
  erw [he,tuple_card] at ht
  linarith only [ht]

private lemma pair_match {F : Finset (Fin n)} (hn : 10000 ≤ n)
    (law : Level S r 2) (small : 5*F.card ≤ n) (hx : x ∈ F) (hxy : x ≠ y) :
    ∃ u ∈ ball S r, u.val x = x ∧ u.val y ∉ F ∧
      extra ((F.erase x).erase y) (F.erase x) x y (u.val y) u <
      (4/3:ℝ)*(F.card:ℝ)^2/n := by
  let U := F.erase x
  let T := U.erase y
  let P := (n.descFactorial 2:ℝ)
  let good := ∑ z ∈ Fᶜ, event₂ x y x z
  let hits := ∑ t ∈ T, ∑ a ∈ U, event₂ x t x a
  obtain ⟨hk,μ,hm⟩ := law
  have h2 := hm.weaken (precision_small (by omega) (by decide))
  have score : (Fᶜ.card:ℝ) * ((1-1/100)*P⁻¹) ≤ μ.mean good := by
    unfold good
    rw [map_sum]
    simpa using (sum_le_sum (s:=Fᶜ) (f:=fun _ => (1-1/100)*P⁻¹)
      (g:=fun z => μ.mean (event₂ x y x z)) (fun z hz =>
        pair_lower h2 hxy (show x ≠ z from fun e => (mem_compl.mp hz) (e ▸ hx))))
  have cost : μ.mean hits ≤ (T.card:ℝ)*(U.card*((1+1/100)*P⁻¹)) := by
    unfold hits
    rw [map_sum]
    apply le_trans (b:=∑ _t ∈ T, ∑ _a ∈ U, (1+1/100)*P⁻¹)
    · refine sum_le_sum fun t ht => ?_
      rw [map_sum]
      exact sum_le_sum fun a ha => pair_above h2
        (mem_erase.mp (mem_erase.mp ht).2).1.symm (mem_erase.mp ha).1.symm
    simp
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have pp : 0 < P := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have fp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have co : 4*(n:ℝ) ≤ 5*(Fᶜ.card:ℝ) := by
    have cc := card_add_card_compl F
    rw [Fintype.card_fin] at cc
    exact_mod_cast (show 4*n ≤ 5*Fᶜ.card by omega)
  have up : (U.card:ℝ) ≤ F.card := Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  have tp : (T.card:ℝ) ≤ F.card :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans up
  have e : μ.mean hits < ((4/3:ℝ)*(F.card:ℝ)^2/n)*μ.mean good := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left score (by positivity))
    apply lt_of_le_of_lt cost
    apply lt_of_le_of_lt (mul_le_mul tp (mul_le_mul_of_nonneg_right up
      (by positivity : 0 ≤ (1+1/100)*P⁻¹)) (by positivity) (by positivity))
    have hc : (1+1/100:ℝ)*P⁻¹ < (4/3:ℝ)/n*((Fᶜ.card:ℝ)*((1-1/100)*P⁻¹)) := by
      field_simp
      linarith only [co,np]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hc fp) fp)
    ring
  by_contra! bad
  apply e.not_ge
  rw [← μ.scale]
  apply μ.mono
  intro u hu
  have nn : 0 ≤ hits u := by
    simp only [hits,Finset.sum_apply]
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    unfold event₂
    split <;> norm_num
  by_cases h : u.val x = x
  · by_cases j : u.val y ∈ F
    · simpa [good,Finset.sum_apply,event₂,h,j] using nn
    have hit : hits u = extra T U x y (u.val y) u := by
      simp only [hits,extra,Finset.sum_apply,event₂,event₃,h, true_and]
    rw [hit]
    have g : good u = 1 := by simp [good,Finset.sum_apply,event₂,h,j]
    rw [g,mul_one]
    exact bad u hu h j
  simpa [good,Finset.sum_apply,event₂,h] using nn

theorem pair_word (hn : 10000 ≤ n) (law : Level S s 2) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 5*(moved w).card ≤ n) :
    ∃ v ∈ ball S (4*(r+s)), v ≠ 1 ∧
      ((moved v).card:ℝ) < 3 + (4:ℝ)*((moved w).card:ℝ)^2/n := by
  obtain ⟨x,hx⟩ := exists_moved ne
  obtain ⟨u,hu,hx',hy',he⟩ := pair_match hn law few hx (mem_support.mp hx).symm
  let a := u*w*u⁻¹
  have ha := conjugate_length hr hs hw hu
  have hsw := switch_length hr (by positivity : 0 ≤ r+2*s) hw ha
  rw [show 2*r+2*(r+2*s) = 4*(r+s) by ring] at hsw
  refine ⟨switch w a,hsw,switch_nontrivial (noncommuting_conjugate hx hy' hx' rfl),?_⟩
  have hI : ((moved w ∩ moved a).card:ℝ) < 1 + (4/3:ℝ)*((moved w).card:ℝ)^2/n := by
    dsimp only [a]
    rw [moved_conj]
    have hcount := overlap_count hy' hx' rfl
    linarith only [hcount,he]
  calc
    _ ≤ 3*((moved w ∩ moved a).card:ℝ) := by exact_mod_cast switch_support w a
    _ < 3*(1 + (4/3:ℝ)*((moved w).card:ℝ)^2/n) :=
      mul_lt_mul_of_pos_left hI (by norm_num)
    _ = _ := by ring


/-! The induction doubles i, the decay exponent of the support, as
in Thirteen.SquareCycle. The very last step uses the pair estimate again. -/
private lemma twice {N m d : ℝ} {i : ℕ} (hn : 0 < N) (hm : 0 < m)
    (small : 5*m ≤ N) (budget : 9/2*m*(11/10)^i ≤ N) (large : 6*N ≤ m^2)
    (step : d*N < 3*N + 4*m^2) :
    d < m ∧ 9/2*d*(11/10)^(i+i) ≤ N := by
  have q : d*N < 9/2*m^2 := by linarith only [large,step]
  constructor
  · apply (mul_lt_mul_iff_left₀ hn).mp
    linarith only [q,mul_le_mul_of_nonneg_right small hm.le,sq_pos_of_pos hm]
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    9/2*d*(11/10)^(i+i)*N = 9/2*(11/10)^(i+i)*(d*N) := by ring
    _ ≤ 9/2*(11/10)^(i+i)*(9/2*m^2) := mul_le_mul_of_nonneg_left q.le (by positivity)
    _ = (9/2*m*(11/10)^i)^2 := by rw [pow_add]; ring
    _ ≤ N^2 := pow_le_pow_left₀ (by positivity) budget 2
    _ = N*N := sq N

private lemma pair_cycle_aux {B : ℝ} (hn : 10000 ≤ n) (hl : Level S s 2)
    (hs : 0 ≤ s) (hB : 0 ≤ B) (i : ℕ) (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1)
    (hsmall : 5*(moved w).card ≤ n)
    (budget : 9/2*((moved w).card:ℝ)*(11/10)^i ≤ n)
    (length : r+2*s ≤ (i:ℝ)^2*B) :
    ∃ v ∈ ball S (6400*log (n:ℝ)^2*B), (moved v).card = 3 := by
  induction w using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf
      generalizing i r with
  | h w ih =>
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hm : 3 ≤ ((moved w).card:ℝ) := by exact_mod_cast nontrivial_support hne
    obtain ⟨u,hu,hne',hmove⟩ := pair_word hn hl hs hr hw hne hsmall
    have step : ((moved u).card:ℝ)*n < 3*(n:ℝ) + 4*((moved w).card:ℝ)^2 := by
      have e : ((moved u).card:ℝ)-3 < 4*((moved w).card:ℝ)^2/n := by
        linarith only [hmove]
      linarith only [(lt_div_iff₀ hn').mp e]
    have cost : 4*(r+s)+2*s ≤ 4*((i:ℝ)^2*B) := by linarith only [length,hs]
    rcases lt_or_ge (((moved w).card:ℝ)^2) (6*(n:ℝ)) with last | large
    · have tiny : ((moved u).card:ℝ) < 27 := by
        apply (mul_lt_mul_iff_left₀ hn').mp
        linarith only [step,last]
      have tiny' : (moved u).card < 27 := by exact_mod_cast tiny
      obtain ⟨v,hv,hv',hmv⟩ := pair_word hn hl hs (by positivity) hu hne' (by omega)
      have a : 4*((moved u).card:ℝ)^2/n < 1 := by
        apply (div_lt_iff₀ hn').mpr
        have top : (10000:ℝ) ≤ n := by exact_mod_cast hn
        linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) tiny.le 2,top]
      have f : (moved v).card < 4 := by
        exact_mod_cast (show ((moved v).card:ℝ) < 4 by linarith only [a,hmv])
      refine ⟨v,ball_mono ?_ hv,by have := nontrivial_support hv'; omega⟩
      have exp_bound : (11/10:ℝ)^i ≤ n :=
        (le_mul_of_one_le_left (by positivity) (show 1 ≤ 9/2*((moved w).card:ℝ) by
          linarith only [hm])).trans budget
      have log_bound := log_le_log (by positivity) exp_bound
      rw [log_pow] at log_bound
      have loglo : (1:ℝ)/20 ≤ log (11/10:ℝ) := by
        have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (11/10:ℝ)⁻¹)
        rw [log_inv] at h
        linarith only [h]
      have index : (i:ℝ) ≤ 20*log (n:ℝ) := by
        linarith only [log_bound,mul_le_mul_of_nonneg_left loglo (Nat.cast_nonneg (α:=ℝ) i)]
      have sqb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) index 2) hB
      linarith only [cost,hs,sqb]
    have small : 5*((moved w).card:ℝ) ≤ n := by exact_mod_cast hsmall
    obtain ⟨drop,hnext⟩ := twice hn' (by linarith only [hm]) small budget large step
    have lt : (moved u).card < (moved w).card := by exact_mod_cast drop
    refine ih u lt (i:=i+i) (r:=4*(r+s)) (by positivity) hu hne' (by omega) hnext ?_
    rw [Nat.cast_add]
    exact cost.trans_eq (by ring)

theorem pair_cycle (hn : 10000 ≤ n) (hl : Level S s 2)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1)
    (hsmall : 5*(moved w).card ≤ n) :
    ∃ v ∈ ball S (6400*log (n:ℝ)^2*(r+2*s)), (moved v).card = 3 := by
  refine pair_cycle_aux hn hl hs (by positivity) 1 hr hw hne hsmall ?_ ?_
  · have small : 5*((moved w).card:ℝ) ≤ n := by exact_mod_cast hsmall
    linarith only [small,Nat.cast_nonneg (α:=ℝ) (moved w).card]
  · simp


private lemma cheap_pair (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Level S (180*(n:ℝ)^3 * log (n:ℝ)^2) 2 := by
  have lp : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have p := hn.pos
  have rep : (repetitions n 2:ℝ) ≤ 45*log (n:ℝ) := by
    have a : (repetitions n 2:ℝ) < 22*(↑(2:ℕ):ℝ)*log (n:ℝ)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast at a
    linarith only [lp,a]
  have ord : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*n*log (n:ℝ) := by
    linarith only [order_log n,one_le_mul_of_one_le_of_one_le hn.one.le lp]
  have law := law_of_transport (by have := hn.size; omega)
    (by positivity) (fixed_transport gen 2)
  apply law.radius
  unfold Babai.mixRadius
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ (n:ℝ)^2))
    (Nat.cast_nonneg (repetitions n 2))).trans
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  exact le_of_eq (by ring)

/-- A nonidentity word moving at most a fifth of the letters. -/
theorem small_fifth (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 5*(moved w).card ≤ n) :
    diam S ≤ 6400*n*r*log (n:ℝ)^2 + 2304002*(n:ℝ)^4*log (n:ℝ)^4 := by
  have s := hn.size
  obtain ⟨v,hv,hc⟩ := pair_cycle s (cheap_pair hn gen) (by positivity) hr hw ne few
  apply (diameter_of_cycle (by omega) gen (by positivity) hv hc).trans
  have h : 1 ≤ log (n:ℝ)^4 := one_le_pow₀ (by linarith only [hn.long])
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^4 by positivity)]

/-- A concrete branch of exponent five. No opening tuple law is assumed. -/
theorem small_fifth_five (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hw : w ∈ ball S ((n:ℝ)^4/(12800*log (n:ℝ)^2))) (ne : w ≠ 1)
    (few : 5*(moved w).card ≤ n) : diam S ≤ (n:ℝ)^5 := by
  apply (small_fifth hn gen (by positivity) hw ne few).trans
  have lp := hn.plus
  have h : 4608004*log (n:ℝ)^4 ≤ n := by
    have b : 4608004 ≤ log (n:ℝ)^6 :=
      (show 4608004 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ log (n:ℝ)^4)).trans
    rw [←pow_add]
    exact hn.spare.trans (rpow_le_self_of_one_le hn.one.le (by norm_num))
  have z : 6400*n*((n:ℝ)^4/(12800*log (n:ℝ)^2))*log (n:ℝ)^2 = (n:ℝ)^5/2 := by
    field_simp
    ring
  rw [z]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)^4 by positivity)]

end Diameter250.Faster.Independent

end

noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent

theorem large_budget :
    2*(351/100:ℝ)+1/2+20073/10000*log (1/(49/100)) ≤ 89995/10000 := by
  rw [show (1/(49/100):ℝ) = 2*(50/49) by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 50/49)]

/-- A concrete sufficient condition in the remaining support case. -/
def NeedsMixing {n : ℕ} (S : Finset (A n)) : Prop :=
  ∀ w ∈ ball S ((n:ℝ)^4/(12800*log (n:ℝ)^2)), w ≠ 1 → n < 5*(moved w).card

def LargeCollision {n : ℕ} (S : Finset (A n)) : Prop :=
  ∃ (t m : ℕ) (μ : Law (Perm (Fin n))), PastThreshold n t ∧
    (49/100:ℝ)*log (n:ℝ) ≤ log (t:ℝ) ∧ (m:ℝ) ≤ (n:ℝ)^(1/2:ℝ) ∧
    (∀ g ∈ μ.support, ∃ v ∈ ball S ((n:ℝ)^(351/100:ℝ)), v.val = g) ∧
    collisions t (symmetrize μ ^ m) ≤ 2

/-- A proof of the second branch still needs the indicated collision input. -/
theorem combine_five : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (NeedsMixing S → LargeCollision S) → diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room,finish_five] with n hn finish
  intro S gen h
  by_cases far : NeedsMixing S
  · obtain ⟨t,m,μ,past,hl,hm,supp,coll⟩ := h far
    rw [← Real.rpow_natCast]
    apply finish gen
    exact ⟨t,m,49/100,351/100,1/2,μ,past,by norm_num,hl,by norm_num,
      by norm_num,hm,large_budget,supp,coll⟩
  unfold NeedsMixing at far
  push Not at far
  obtain ⟨w,hw,ne,few⟩ := far
  exact small_fifth_five hn gen hw ne few

theorem five_of_remaining (h : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → NeedsMixing S → LargeCollision S) :
    RealBound 5 := by
  apply uniform_real (by norm_num)
  filter_upwards [combine_five,h] with n finish law
  intro S gen
  simpa using finish gen (law gen)

end Diameter250.Faster.Independent
end
