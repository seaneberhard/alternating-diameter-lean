import Reduction.OverlapDouble

/-! Discharge every per-prefix price from one scale X. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Rates
variable {n k p q h f b : ℕ} {X x y z a u v w s H σ J : ℝ}

private lemma times_le (hn : 1 ≤ n) (ha : 0 ≤ a) (hu : u ≤ (n:ℝ)^x)
    (hv : v ≤ (n:ℝ)^y) (sz : x+y ≤ z) (av : 0 ≤ v) :
    u * (a * v) ≤ cost n a z := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ha
  refine (mul_le_mul hu hv av (by positivity)).trans ?_
  rw [← rpow_add (Nat.cast_pos.mpr hn)]
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) sz

private lemma two_le (hn : 1 ≤ n) (ha : 0 ≤ a) (h2 : 2 ≤ (n:ℝ)^X)
    (hu : u ≤ cost n a x) (hv : v ≤ cost n a x) (sz : X+x ≤ z) :
    u + v ≤ cost n a z := by
  refine (add_le_add hu hv).trans ?_
  rw [← two_mul]
  exact shift hn ha h2 sz

private lemma rooted (hn : 1 ≤ n) (ha : 0 ≤ a) (hu : u ≤ cost n (a^2) x)
    (sz : x ≤ y+y) : √u ≤ cost n a y := by
  refine Real.sqrt_le_iff.mpr ⟨nn n ha _,hu.trans ?_⟩
  rw [cost,cost,mul_pow,sq ((n:ℝ)^y),← rpow_add (Nat.cast_pos.mpr hn)]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) sz) (sq_nonneg _)

private lemma piece_price
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hX : 0 ≤ X) (h2 : 64 ≤ (n:ℝ)^X)
    (room : 10000*X ≤ (q:ℝ)) (save : 40*X ≤ σ*q)
    (qh : q ≤ h) (hq : h ≤ 2*q) (hn' : 2*q ≤ n) (hs : 0 ≤ σ)
    (cnt : J ≤ (n:ℝ)^X) (jp : 0 ≤ J)
    (loss : patternLoss q ≤ (n:ℝ)^X) (two : (2:ℝ)^q ≤ (n:ℝ)^X) :
    value n q h (2^4*a^2) J (threshold n h (2/100)) (decay n h σ) ≤
      cost n a (-14*X) := by
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le n1
  have c2 : 2 ≤ (n:ℝ)^X := by linarith
  have c16 : (2:ℝ)^4 ≤ (n:ℝ)^X := by linarith
  have slots_inv : (slots n q)⁻¹ ≤ (n:ℝ)^(X-q) := by
    refine (inv_anti₀ (by positivity) (slots_pow hn')).trans ?_
    rw [div_pow,inv_div,rpow_sub np,rpow_natCast]
    exact div_le_div_of_nonneg_right two (by positivity)
  have harm : patternLoss q * (slots n q)⁻¹ ≤ (n:ℝ)^(2*X-q) := by
    refine (mul_le_mul loss slots_inv (by unfold slots; positivity) (by positivity)).trans ?_
    rw [← rpow_add np,show X+(X-q)=2*X-q by ring]
  have inner : (n:ℝ)^((53/100:ℝ)*q) * (patternLoss q * (slots n q)⁻¹) +
      (n:ℝ)^(-(11/100:ℝ)*q)*J ≤ (n:ℝ)^(3*X-11/100*q) := by
    have e : (n:ℝ)^((53/100:ℝ)*q) * (patternLoss q * (slots n q)⁻¹) ≤
        (n:ℝ)^(2*X-11/100*q) := by
      refine (mul_le_mul_of_nonneg_left harm (by positivity)).trans ?_
      rw [← rpow_add np]
      exact rpow_le_rpow_of_exponent_le n1 (by linarith [Nat.cast_nonneg (α:=ℝ) q])
    have g : (n:ℝ)^(-(11/100:ℝ)*q)*J ≤ (n:ℝ)^(2*X-11/100*q) := by
      refine (mul_le_mul_of_nonneg_left cnt (by positivity)).trans ?_
      rw [← rpow_add np]
      exact rpow_le_rpow_of_exponent_le n1 (by linarith)
    refine (add_le_add e g).trans ?_
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right c2 (by positivity)).trans ?_
    rw [← rpow_add np,show X+(2*X-11/100*q)=3*X-11/100*q by ring]
  have light : lightPrice n q (2^4*a^2) J ≤ cost n (a^2) (4*X-11/100*q) := by
    unfold lightPrice
    rw [mul_assoc]
    apply times_le hn (sq_nonneg _) c16 inner (by linarith)
    have := patternLoss_nn q
    unfold slots
    positivity
  have gain := rooted hn ha light (y:=2*X-11/200*q) (by linarith)
  have htop : (h:ℝ) ≤ 2*q := by exact_mod_cast hq
  have vol : slots n h * threshold n h (2/100) ≤ (n:ℝ)^((4/100:ℝ)*q) := by
    refine (mul_le_mul_of_nonneg_right (slots_le n h) (threshold_nn _ _ _)).trans ?_
    rw [threshold,← rpow_natCast,← rpow_add np]
    exact rpow_le_rpow_of_exponent_le n1 (by linarith only [htop])
  have l := pay hn ha vol (x:=2*X-11/200*q) (y:=-16*X) (by linarith only [room,hX])
    (mul_nonneg (show 0 ≤ slots n h by unfold slots; positivity) (threshold_nn n h (2/100))) gain
  have hp := slots_pos (n:=n) (show h ≤ n by omega)
  have g : √(slots n h * decay n h σ) * √(2^4*a^2 * (J * (slots n h)⁻¹)) ≤
      cost n a (-16*X) := by
    rw [← sqrt_mul (mul_nonneg hp.le (decay_nn _ _ _))]
    apply rooted hn ha (x:=-32*X) _ (by linarith)
    have e : slots n h * decay n h σ * (2^4*a^2 * (J*(slots n h)⁻¹)) =
        2^4 * (a^2 * (J * decay n h σ)) := by field_simp
    rw [e]
    have d : J * decay n h σ ≤ (n:ℝ)^(-33*X) := by
      refine (mul_le_mul_of_nonneg_right cnt (decay_nn _ _ _)).trans ?_
      rw [decay,← rpow_add np]
      exact rpow_le_rpow_of_exponent_le n1 (by
        linarith only [hX,save,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr qh) hs])
    exact times_le hn (sq_nonneg _) c16 d (by linarith) (mul_nonneg jp (decay_nn _ _ _))
  exact pay hn ha c2 (by linarith) (by norm_num) (two_le hn ha c2 l g (z:=-15*X) (by linarith))

theorem prices_of_scale (hn : 1 ≤ n) (hk : 1 ≤ k) (kq : q ≤ 2*k) (hn' : 2*q ≤ n)
    (hX : 0 ≤ X) (room : 10000*X ≤ (q:ℝ)) (save : 40*X ≤ σ*q) (hs : 0 ≤ σ)
    (scale : (8*((2*k:ℕ):ℝ))^(4*(2*k)+2) ≤ (n:ℝ)^X)
    (width : 1 ≤ w) (lists : w^(2*k) ≤ (n:ℝ)^X)
    (price : s^4 * H / (b:ℝ) ≤ (n:ℝ)^(-20*X))
    (ra : a*((2*k:ℕ):ℝ) ≤ X) : Prices n k q f b s H w σ a := by
  intro p pk
  have kp : 1 ≤ 2*k := by omega
  have big : 8 ≤ 8*((2*k:ℕ):ℝ) := by linarith [Nat.one_le_cast (α:=ℝ) |>.mpr kp]
  have num := (room_price kp).trans scale
  have e := (list_price (show p ≤ 2*k by omega) kp).trans scale
  have one := Nat.one_le_cast (α:=ℝ) |>.mpr hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le one
  have count : countShapes q ≤ (n:ℝ)^X :=
    (count_price kq le_rfl big).trans
      ((pow_le_pow_right₀ (by linarith : 1 ≤ 8*((2*k:ℕ):ℝ)) (by omega : 2*(2*k)+1 ≤ 4*(2*k)+2)).trans scale)
  have loss := (pattern_price kq le_rfl big).trans scale
  have small (j : ℕ) (jle : j ≤ 2*k) : 2*(2:ℝ)^j ≤ (n:ℝ)^X := by
    refine le_trans ?_ ((list_price jle kp).trans scale)
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num)
  have two : (2:ℝ)^q ≤ (n:ℝ)^X := by linarith [small q kq,show 0 ≤ (2:ℝ)^q by positivity]
  let A := chargePins n f p
  have Ap : 0 ≤ A := chargePins_nn _ _ _
  let c := cost n A (-14*X)
  have cn : 0 ≤ c := nn n Ap _
  refine ⟨c,cn,fun h lo hi => piece_price hn Ap hX num room save lo hi hn' hs
    (small p (by omega)) (by positivity) loss two,?_⟩
  have c2 : 2 ≤ (n:ℝ)^X := by linarith
  have c16 : (2:ℝ)^4 ≤ (n:ℝ)^X := by linarith
  have cnt : 0 ≤ countShapes q := by unfold countShapes; positivity
  have first : s^4 * H / (b:ℝ) * (2^4*A) ≤ cost n A (-5*X) := by
    rw [mul_comm ((2:ℝ)^4) A]
    exact times_le hn Ap price c16 (by linarith) (by norm_num)
  have second : w^p * √((2^4*A)*(countShapes q*c)) ≤ cost n A (-5*X) := by
    have sel := (pow_le_pow_right₀ width (show p ≤ 2*k by omega)).trans lists
    refine pay hn Ap sel (x:=-6*X) (by linarith) (by positivity) ?_
    apply rooted hn Ap (x:=-12*X) _ (by linarith)
    have eq : 2^4*A*(countShapes q*c) =
        2^4*(countShapes q*cost n (A^2) (-14*X)) := by unfold c cost; ring
    rw [eq]
    exact pay hn (sq_nonneg A) c16 (by linarith) (by norm_num)
      (shift hn (sq_nonneg A) count (x:=-14*X) (y:=-13*X) (by linarith))
  refine (two_le hn Ap c2 first second (z:=-4*X) (by linarith)).trans ?_
  let lo := (1/4:ℝ)^4*((f:ℝ)/(4*n))^p
  have lon : 0 ≤ lo := by unfold lo; positivity
  have eq : A = 64 * (4*8^p) * lo := by
    have h : 2*(f:ℝ)/n = 8*(f/(4*(n:ℝ))) := by ring
    unfold A chargePins lo
    rw [h,mul_pow]
    ring
  have smallA : A ≤ cost n lo (2*X) := by
    rw [eq,mul_comm _ lo,cost,two_mul,rpow_add np]
    exact mul_le_mul_of_nonneg_left (mul_le_mul num e (by positivity) (by positivity)) lon
  have final : cost n A (-4*X) ≤ cost n lo (-(a*((2*k:ℕ):ℝ))) := by
    change A * (n:ℝ)^(-4*X) ≤ _
    rw [mul_comm]
    exact pay hn lon le_rfl (by linarith) (by positivity) smallA
  unfold cost at final
  rw [rpow_neg np.le] at final
  exact final

end Babai.Alt.Overlap
end
