import Ten.MovingBalls

/-!
# Costs of a list of delays

A row uses an arbitrary finite list of earlier walks, with a separate
last walk given by delay b. The constants below leave room both for
the diagonal pairs of marks and for the change of centre. The single
choice of tolerance works for every list with the given bounds.
-/

open Real Filter
noncomputable section
namespace Ten.Centres

def sqRadius (F : ℝ) (b : ℕ) : List ℕ → ℝ
  | [] => 1.0001*(1/F^b)
  | d::ds => 1.0001*(1/F^d) + 2*sqRadius F b ds

def tol (F R : ℝ) (D : ℕ) := 1/(10^6*F^D*(R^2+5))

def content (K : ℝ) (b : ℕ) : List ℕ → ℝ
  | [] => 0.9999/K^b
  | d::ds => 0.4999/K^d-0.0000001+content K b ds

variable {F R u s e δ : ℝ} {b d D : ℕ} {ds : List ℕ}

theorem sqRadiusPos (hf : 1 ≤ F) : 0 < sqRadius F b ds := by
  have hp := zero_lt_one.trans_le hf
  induction ds with
  | nil => rw [sqRadius]; positivity
  | cons d ds ih => rw [sqRadius]; positivity

theorem tolPos (hf : 1 ≤ F) : 0 < tol F R D := by
  have hp := zero_lt_one.trans_le hf
  unfold tol
  positivity

theorem tolSlack (hf : 1 ≤ F) (hd : d ≤ D) (he : e ≤ R^2) (hs : s ≤ R^2)
    (defn : s = 1.0001*(1/F^d) + 2*e) :
    2*(e+tol F R D*(e+3+tol F R D))+1/F^d ≤ s-2*tol F R D*(s+2) := by
  have hp := zero_lt_one.trans_le hf
  have high : tol F R D ≤ 1 := by
    unfold tol
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hf))
      (by linarith [sq_nonneg R])
  have eq : tol F R D*(R^2+5) = (1/10^6)*(1/F^D) := by
    unfold tol
    field_simp
  have le : 1/F^D ≤ 1/F^d :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hf hd)
  have p := (tolPos (D:=D) (R:=R) hf).le
  linarith only [eq,defn,le,mul_le_mul_of_nonneg_left he p,
    mul_le_mul_of_nonneg_left hs p,mul_le_mul_of_nonneg_left high p,p,
    show 0 ≤ 1/F^d by positivity]

end Ten.Centres
end

/-!
## Extracting a previous walk

We use the whole saved time as an independent quotient and keep both
terms of the bias estimate. The two numerical assumptions give the
factorial savings for the final walk and for each insertion.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Centres
open Ten.Interval Ten.Twist

variable {n t s b D M f : ℕ} {K F R W L δ : ℝ}

structure Gains (n t D f : ℕ) (K δ L : ℝ) : Prop where
  base : ∀ b ≤ D, ∀ s : ℕ, s ≤ t → (t:ℝ) ≤ s*K^b →
    (n:ℝ)^((0.9999/K^b)*t) ≤ δ*n.descFactorial s
  step : ∀ d ≤ D, ∀ s : ℕ, s ≤ t → (t:ℝ) ≤ s*K^d →
    (n:ℝ)^((0.4999/K^d-0.0000001)*t)*(L*2) ≤ δ*f.descFactorial s

variable {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Acting H E} {ξ : E}

theorem previous (data : Saved a ξ M K F D t (W^2)) (hb : b ≤ D) :
    ∃ s : ℕ, s ≤ t ∧ (t:ℝ) ≤ s*K^b ∧
      ∃ p : Law H, traceAt p.gram.w (fun g : H => g.val) s 1 ≤ 2 ∧
        bias ξ (a.walk p.gram ξ) ≤ (1/F^b)*W^2 := by
  obtain ⟨s,small,large,q,mix,pay⟩ := data b hb
  refine ⟨s,small,large,q.halfLaw M,?_⟩
  rw [Law.halfGram,Law.powerTrace,one_div,inv_mul_eq_div]
  exact ⟨mix,pay.bias⟩

theorem directCover (data : Saved a ξ M K F D t (W^2))
    (gr : Gains n t D f K (tol F R D) L)
    (hf : 1 ≤ F) (hw : 0 < W) (hb : b ≤ D)
    (rad : sqRadius F b [] ≤ R^2) (z : E) (hz : ‖z-ξ‖^2 ≤ W^2) :
    (n:ℝ)^(content K b []*t) ≤ (ball a ξ z (sqRadius F b []) W).card := by
  obtain ⟨s,small,large,q,mix,pay⟩ := previous data hb
  rw [content]
  refine (gr.base b hb s small large).trans
    (firstVolume a ξ mix hw hz (tolPos hf) (sqRadiusPos hf) pay ?_)
  have e := tolSlack hf hb (sq_nonneg R) rad (by rw [sqRadius];ring)
  have p := tolPos (R:=R) (D:=D) hf
  linarith only [e,p,sq_nonneg (tol F R D)]

end Ten.Centres
end

/-!
## Iterating the moving centres

No regularity of the list is assumed. Each element gives the delay
of one walk, counted from the present height. Each mark difference
is tested on the same enlarged ball.
-/

open Real Filter Equiv Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Centres
open Ten.Interval

variable {n t b D M f : ℕ} {K F R W L : ℝ} {ds : List ℕ}
    {H : Subgroup (Perm (Fin n))} {E I : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Acting H E} {ξ : E}
    {h : I → H}

theorem volumeAt (data : Saved a ξ M K F D t (W^2))
    (gr : Gains n t D f K (tol F R D) L)
    (mark : Marks a ξ h R W L (tol F R D) f)
    (hn : 0 < (n:ℝ)) (hf : 1 ≤ F) (hw : 0 < W) (hr : 0 ≤ R) (hl : 0 < L)
    (hb : b ≤ D) (hd : ∀ d ∈ ds, d ≤ D)
    (rad : sqRadius F b ds ≤ R^2) (z : E) (hz : ‖z-ξ‖^2 ≤ W^2) :
    (n:ℝ)^(content K b ds*t) ≤ (ball a ξ z (sqRadius F b ds) W).card := by
  induction ds generalizing z with
  | nil => exact directCover data gr hf hw hb rad z hz
  | cons d ds ih =>
    have hd' := hd d List.mem_cons_self
    obtain ⟨s,small,large,q,mix,pay⟩ := previous data hd'
    have hp := zero_lt_one.trans_le hf
    have hr' : sqRadius F b ds ≤ R^2 := by
      rw [sqRadius] at rad
      linarith only [rad,sqRadiusPos (b:=b) (ds:=ds) hf,
        show 0 ≤ 1/F^d by positivity]
    have hu : 1/F^d ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact one_le_pow₀ hf)
    have next := ih (fun x hx => hd x (List.mem_cons_of_mem d hx)) hr' _
      (stepOffset a ξ q.gram hw hu pay hz)
    have gain := moreVolume a ξ mix mark hw hr hl.le hz (tolPos hf)
      (sqRadiusPos (b:=b) (ds:=d::ds) hf) hr' hu pay
      (tolSlack hf hd' hr' rad (by rw [sqRadius]))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L*2)
    rw [content,add_mul,rpow_add hn,mul_right_comm]
    refine le_trans (mul_le_mul (gr.step d hd' s small large) next (by positivity)
      (mul_nonneg (tolPos hf).le (by positivity))) ?_
    rw [mul_comm (tol F R D*_ : ℝ),← mul_assoc]
    exact gain

theorem volume (data : Saved a ξ M K F D t (W^2))
    (gr : Gains n t D f K (tol F R D) L)
    (mark : Marks a ξ h R W L (tol F R D) f)
    (hn : 0 < (n:ℝ)) (hf : 1 ≤ F) (hw : 0 < W) (hr : 0 ≤ R) (hl : 0 < L)
    (hb : b ≤ D) (hd : ∀ d ∈ ds, d ≤ D) (rad : sqRadius F b ds ≤ R^2) :
    (n:ℝ)^(content K b ds*t) ≤ (zone a ξ (R*W)).card := by
  have z := volumeAt data gr mark hn hf hw hr hl hb hd rad ξ
    (by simpa using sq_nonneg W)
  refine z.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro g hg
  have e := (inBall a ξ g).mp hg
  rw [sub_self,norm_zero] at e
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change ‖a.act g ξ-ξ‖ ≤ R*W
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [e,mul_le_mul_of_nonneg_right rad (sq_nonneg W)]

end Ten.Centres
end

/-!
## A uniform factorial estimate

Both the end of the list and its other entries use this bound. It is
uniform down to a single letter. For a fixed positive tolerance the
cutoff is independent of all lengths and of the number of fixed points.
-/

open Real Filter
noncomputable section
namespace Ten.Centres

variable {n s f : ℕ} {x δ : ℝ}

theorem lowerFact (hn : 1 ≤ (n:ℝ))
    (room : 2 ≤ (n:ℝ)^(0.00001:ℝ)) (hx : 1/4 ≤ x)
    (many : (n:ℝ)^(x+0.00002) ≤ f) (low : (s:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) :
    (n:ℝ)^((x+0.00001)*s) ≤ f.descFactorial s := by
  have hp := zero_lt_one.trans_le hn
  have bound : (n:ℝ)^(x+0.00001)+(s:ℝ) ≤ (f:ℝ) := by
    have eq : (n:ℝ)^(x+0.00001)*(n:ℝ)^(0.00001:ℝ) = (n:ℝ)^(x+0.00002) := by
      rw [← rpow_add hp]
      congr 1
      ring
    have le := low.trans (rpow_le_rpow_of_exponent_le hn
      (show 1/4 ≤ x+0.00001 by linarith only [hx]))
    linarith only [many,eq,le,mul_le_mul_of_nonneg_left room
      (rpow_nonneg hp.le (x+0.00001))]
  have small : s ≤ f := by
    exact_mod_cast (le_trans (le_add_of_nonneg_left
      (rpow_nonneg hp.le (x+0.00001))) bound : (s:ℝ) ≤ f)
  have b : (n:ℝ)^(x+0.00001) ≤ (↑(f+1-s:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [bound]
  rw [rpow_mul_natCast hp.le]
  exact le_trans (pow_le_pow_left₀ (by positivity) b s)
    (by exact_mod_cast Nat.pow_sub_le_descFactorial f s)

theorem saving (hn : 1 ≤ (n:ℝ)) (hd : 0 < δ)
    (room : 2 ≤ (n:ℝ)^(0.00001:ℝ)) (margin : 2/δ ≤ (n:ℝ)^(0.00001:ℝ))
    (hx : 1/4 ≤ x) (many : (n:ℝ)^(x+0.00002) ≤ f)
    (hs : 0 < s) (low : (s:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) :
    (n:ℝ)^(x*s)*2 ≤ δ*f.descFactorial s := by
  have hp := zero_lt_one.trans_le hn
  have e : (0.00001:ℝ) ≤ 0.00001*s := by
    have h : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith only [h]
  have h := margin.trans (rpow_le_rpow_of_exponent_le hn e)
  have m := mul_le_mul_of_nonneg_left h (rpow_nonneg hp.le (x*s))
  rw [← rpow_add hp,← add_mul,← mul_div_assoc] at m
  rw [div_le_iff₀ hd] at m
  rw [mul_comm δ]
  exact m.trans (mul_le_mul_of_nonneg_right (lowerFact hn room hx many low) hd.le)

end Ten.Centres
end

/-!
## Gains for every saved length

The choice of lower bounds gives 0.9999 times the last relative
length and 0.4999 times each earlier relative length, less a fibre
cost of 0.0000001 for every insertion.
-/

open Real Filter
noncomputable section
namespace Ten.Centres

variable {n s t f d : ℕ} {K x δ : ℝ}

theorem scaleLength (hn : 1 ≤ (n:ℝ)) (hk : 1 ≤ K)
    (big : (t:ℝ) ≤ s*K^d) (hx : 0 ≤ x) :
    (n:ℝ)^((x/K^d)*t) ≤ (n:ℝ)^(x*s) := by
  have kp := zero_lt_one.trans_le hk
  refine rpow_le_rpow_of_exponent_le hn ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left big hx

theorem lengthPos (ht : 0 < t) (big : (t:ℝ) ≤ s*K^d) : 0 < s := by
  by_contra! hs
  rw [Nat.eq_zero_of_le_zero hs,Nat.cast_zero,zero_mul] at big
  exact (not_le_of_gt (Nat.cast_pos.mpr ht)) big

def fibres (n t : ℕ) := (n:ℝ)^((0.0000001:ℝ)*t)

theorem gains (hk : 1 ≤ K) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {t f D : ℕ}, 0 < t → (t:ℝ) ≤ (n:ℝ)^(1/4:ℝ) →
      (n:ℝ)^(0.49992:ℝ) ≤ f → Gains n t D f K δ (fibres n t) := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(0.00001:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00001)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop 2),
    lim.eventually (eventually_ge_atTop (2/δ)),eventually_ge_atTop 1] with n room margin np
  intro t f D ht low many
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have hp := zero_lt_one.trans_le hn
  constructor
  · intro b _ s st big
    have count : (n:ℝ)^((0.9999:ℝ)+0.00002) ≤ n := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn
        (by norm_num : (0.9999:ℝ)+0.00002 ≤ 1)
    have e := saving hn hd room margin (by norm_num : (1:ℝ)/4 ≤ 0.9999)
      count (lengthPos ht big) ((Nat.cast_le.mpr st).trans low)
    refine (scaleLength hn hk big (by norm_num : (0:ℝ) ≤ 0.9999)).trans ?_
    exact le_trans (le_mul_of_one_le_right (by positivity) (by norm_num)) e
  · intro d _ s st big
    have count : (n:ℝ)^((0.4999:ℝ)+0.00002) ≤ f := by
      rw [show (0.4999:ℝ)+0.00002 = 0.49992 by norm_num]
      exact many
    have e := saving hn hd room margin (by norm_num : (1:ℝ)/4 ≤ 0.4999)
      count (lengthPos ht big) ((Nat.cast_le.mpr st).trans low)
    unfold fibres
    rw [← mul_assoc,← rpow_add hp,← add_mul,sub_add_cancel]
    exact le_trans (mul_le_mul_of_nonneg_right
      (scaleLength hn hk big (by norm_num : (0:ℝ) ≤ 0.4999)) (by norm_num)) e

end Ten.Centres
end

/-!
## Combining the saved lengths

The slack in the relative lengths pays all 96 possible fibre costs
at once. The first 96 walks may be omitted in part or in full, as
long as the required total weight still exceeds one.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Centres
open Ten.Interval

def target (K : ℝ) (b : ℕ) : List ℕ → ℝ
  | [] => 0.9998/K^b
  | d::ds => 0.4998/K^d+target K b ds

theorem totalSlack {K : ℝ} (hk : 1 ≤ K) (b : ℕ) (ds : List ℕ) :
    1.0001*target K b ds ≤ content K b ds+0.0000001*ds.length := by
  have kp := zero_lt_one.trans_le hk
  induction ds with
  | nil =>
    rw [target,content,List.length_nil,Nat.cast_zero,mul_zero,add_zero,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  | cons d ds ih =>
    rw [target,content,List.length_cons,Nat.cast_succ,mul_add,← mul_div_assoc]
    linarith only [ih,div_le_div_of_nonneg_right
      (by norm_num : (1.0001:ℝ)*0.4998 ≤ 0.4999) (by positivity : 0 ≤ K^d)]

theorem targetBound {K : ℝ} {b : ℕ} {ds : List ℕ}
    (hk : 1 ≤ K) (len : ds.length ≤ 96) (z : 1 ≤ target K b ds) :
    target K b ds ≤ content K b ds := by
  have h : (ds.length:ℝ) ≤ 96 := by exact_mod_cast len
  linarith only [h,z,totalSlack hk b ds]

universe u v

theorem combined {K F R : ℝ} {D b : ℕ} {ds : List ℕ} (hk : 1 ≤ K) (hf : 1 ≤ F)
    (hr : 0 ≤ R) (len : ds.length ≤ 96) (z : 1 ≤ target K b ds)
    (hb : b ≤ D) (hd : ∀ d ∈ ds, d ≤ D) (rad : sqRadius F b ds ≤ R^2) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u} {I : Type v}
    [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting H E} {ξ : E} {h : I → H} {t M f : ℕ} {W : ℝ},
    0 < W → 0 < t → (t:ℝ) ≤ (n:ℝ)^(1/4:ℝ) → (n:ℝ)^(0.49992:ℝ) ≤ f →
    Saved a ξ M K F D t (W^2) → Marks a ξ h R W (fibres n t) (tol F R D) f →
    (n:ℝ)^(target K b ds*t) ≤ (zone a ξ (R*W)).card := by
  filter_upwards [gains hk (tolPos (R:=R) (D:=D) hf),eventually_ge_atTop 1] with n gain hn
  intro H E I _ _ _ _ a ξ h t M f W hw ht low many data mark
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have nn := zero_lt_one.trans_le np
  exact le_trans (rpow_le_rpow_of_exponent_le np
    (mul_le_mul_of_nonneg_right (targetBound hk len z) (Nat.cast_nonneg _)))
    (volume data (gain ht low many) mark nn hf hw hr (by unfold fibres;positivity) hb hd rad)

end Ten.Centres
end

#print axioms Ten.Centres.tolSlack
#print axioms Ten.Centres.directCover
#print axioms Ten.Centres.volume
#print axioms Ten.Centres.saving
#print axioms Ten.Centres.gains
#print axioms Ten.Centres.combined
