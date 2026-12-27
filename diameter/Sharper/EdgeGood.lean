import EdgeSetup
import EdgeScales

/-! The tilted hit count for the shorter interval. The conditional
left-hand test still has the ordinary lower-tail estimate of Improved.Hits. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeGood
open Diameter250.Code EdgeSetup
variable {n m : ℕ} {T : Finset (Fin n)} {u : A n}
    {B : Finset (A n)} {μ : Babai.Law B}

private lemma many (h : Data n m) : 10^9 ≤ (lengthT n m:ℝ)*m/n := by
  linarith only [(EdgeScales.avg h).1,h.room.long]

private lemma far (h : Data n m) {i : ℕ} (hi : (i:ℝ) ≤ log n) :
    10^12*(i:ℝ)^2 ≤ lengthT n m ∧ 10^12*(i:ℝ)^2 ≤ m := by
  refine ⟨?_,(h.long.far hi).2⟩
  have hn := h.room
  have np := hn.pos
  have mp := h.mp
  have low : 10^12*(i:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 8+2 by decide,pow_add]
    exact mul_le_mul (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide)))
      (pow_le_pow_left₀ (by positivity) hi 2) (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ mp
  refine (mul_le_mul low h.high mp.le (by positivity)).trans ?_
  have up := hn.power (x:=804/1000) (y:=1) (by norm_num)
  rw [rpow_one] at up
  have v := (le_div_iff₀ np).mp (many h)
  linarith only [up,v,np]

private lemma price {L R : ℝ} {j : ℕ} (lp : 0 < L) (lo : 3155/10000*L ≤ R)
    (top : (j:ℝ)+1 ≤ 2691/10000*L) :
    39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/R ≤ 966/10000*L := by
  have rp : 0 < R := lt_of_lt_of_le (by positivity) lo
  have jt : (j:ℝ) ≤ 2691/10000*L := by linarith only [top]
  have frac : (3/8*(j:ℝ)*(j+1))/R ≤ 861/10000*L := by
    rw [div_le_iff₀ rp]
    calc
      _ ≤ 3/8*(2691/10000*L)*(2691/10000*L) := by gcongr
      _ ≤ 861/10000*L*(3155/10000*L) := by linarith only [sq_nonneg L]
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
  linarith only [frac,jt,lp]

private lemma charge_bound (hn : Room n) :
    8*exp (966/10000*log (n:ℝ)) ≤ charge n := by
  have u := hn.power (x:=966/10000) (y:=975/10000) (by norm_num)
  rw [mul_comm _ (log (n:ℝ)),←rpow_def_of_pos hn.pos]
  exact (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (10:ℕ) ≠ 0)))
    (rpow_pos_of_pos hn.pos _).le).trans u

theorem enough (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (hu : (fixed u).card = m) : 4*(charge n)⁻¹ ≤ μ.prob (loops T u) := by
  have hn := h.room
  have np := hn.pos
  have lp := hn.plus
  let j := ⌈269/1000*log (n:ℝ)⌉₊
  have lower : 269/1000*log (n:ℝ) ≤ j := Nat.le_ceil _
  have upper : (j:ℝ)+1 ≤ 2691/10000*log (n:ℝ) := by
    have a : (j:ℝ) < 269/1000*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [a,hn.long]
  have high : ((j+2:ℕ):ℝ) ≤ log (n:ℝ) := by
    push_cast
    linarith only [upper,hn.long]
  have fit : j+2 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact high.trans ((le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
      (by decide : (2:ℕ) ≠ 0)).trans (start_sq n))
  have avg := (EdgeScales.avg h).1
  have cut : 605/100*(baseQ n:ℝ) ≤ (j:ℝ)+999/1000*((lengthT n m:ℝ)*m/n) := by
    have a : (baseQ n:ℝ) < 5786/60000*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [avg,lower,a,hn.long]
  let X := Tilt.count T (fixed u) (fun W => W⁻¹)
  have P (i : ℕ) (hi : i ≤ j+2) : Tilt.precise μ X i ((lengthT n m:ℝ)*m/n) := by
    have z := far h ((Nat.cast_le (α:=ℝ) |>.mpr hi).trans high)
    have err : (n:ℝ)⁻¹ ≤ 1/10^12 := by
      rw [←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn.huge])
    rw [←ht,←hu]
    exact Tilt.precise_hits law.inverse (hi.trans fit)
      (by have := hn.toLarge.spare; omega) err np
      (by rw [ht]; exact Nat.cast_pos.mpr (EdgeScales.length h).pos)
      (by rw [hu]; exact h.mp) (by rw [ht]; exact z.1) (by rw [hu]; exact z.2)
  have b := Tilt.upper_tail (many h) (P j (by omega)) (P (j+1) (by omega)) (P (j+2) le_rfl)
    (price lp avg upper)
  refine le_trans ?_ (μ.prob_mono
    (P:=fun W => (j:ℝ)+999/1000*((lengthT n m:ℝ)*m/n) ≤ X W) ?_)
  · have cp : 0 < charge n := rpow_pos_of_pos np _
    rw [←div_eq_mul_inv,div_le_iff₀ cp]
    have a := mul_le_mul_of_nonneg_left (charge_bound hn)
      (μ.prob_nonneg (fun W => (j:ℝ)+999/1000*((lengthT n m:ℝ)*m/n) ≤ X W))
    linarith only [a,b]
  intro W _ hw
  have c : 605*(baseQ n:ℝ) ≤ 100*(X W:ℝ) := by linarith only [cut,hw]
  change 605*baseQ n ≤ 100*X W
  exact_mod_cast c

theorem left_good (h : Data n m) (law : Mask μ) (ht : T.card = lengthT n m)
    (hu : (fixed u).card = m) (a b W : A n) :
    μ.prob (fun V => ¬ leftTest T 2 a b u a (W,V)) ≤ 1/100 := by
  let D := (fixed u).map (b*W).val.toEmbedding
  have hd : D.card = m := (card_map _).trans hu
  have ma : 10^9 ≤ (T.card:ℝ)*D.card/n := by rw [ht,hd]; exact many h
  have draw := h.draw law
  refine le_trans (μ.prob_mono ?_) (lower_tail (T:=T) (D:=D) draw.spread.inverse
    (by have := h.long.repeats; omega) (by positivity) le_rfl h.room 1 (by linarith only [ma]))
  intro V _ he
  change ¬ 6*2 ≤ (leftScore T (readLeft (word a b u W V) (V*b)) a).card at he
  have eq : hits T (fixed u) ((V*b)⁻¹).val W⁻¹ = hits T D 1 V⁻¹ := by
    ext x
    simp only [hits,D,mem_filter,mem_map,Function.Embedding.coeFn_mk,
      mul_inv_rev,Subgroup.coe_inv,Subgroup.coe_mul,Perm.mul_apply,Perm.one_apply]
    refine and_congr_right fun _ => ⟨fun hz => ⟨_,hz,?_⟩,?_⟩
    · simp
    rintro ⟨y,hy,e⟩
    rw [←e]
    simpa using hy
  rw [left_true,eq] at he
  have c : ((hits T D 1 V⁻¹).card:ℝ) ≤ 12 := by
    exact_mod_cast (by omega : (hits T D 1 V⁻¹).card ≤ 12)
  linarith only [ma,c]


end Diameter250.Faster.Independent.EdgeGood
