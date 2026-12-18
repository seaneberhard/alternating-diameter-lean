import Reduction.Diffuse

noncomputable section -- Babai.SlotClip
/-! Clipping a marginal of bounded relative second moment. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def clip (v a : ℝ) := min 1 (a/v)

lemma clip_unit (p : 0 < v) (h : 0 ≤ u) : clip v u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg h p.le),min_le_left _ _⟩

lemma clip_lower (p : 0 < v) (h : 0 ≤ u) :
    v*clip v u ≤ u ∧ u ≤ v*clip v u + u^2/v := by
  unfold clip
  rw [mul_min_of_nonneg _ _ p.le,mul_one,mul_div_cancel₀ _ p.ne']
  refine ⟨min_le_right _ _,?_⟩
  rcases le_total v u with e|e
  · rw [min_eq_left e,← sub_le_iff_le_add',le_div_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_left e h,sq_nonneg v]
  rw [min_eq_right e]
  exact le_add_of_nonneg_right (by positivity)

lemma clip_delta (p : 0 < v) (h : 0 ≤ u) (c : 0 ≤ ε)
    (e : u ≤ exp ε*q) : clip v u - clip v q ≤ ε := by
  have a := clip_unit p h
  have b : exp (-ε)*clip v u ≤ clip v q := by
    refine le_min (mul_le_one₀ (exp_le_one_iff.mpr (by linarith only [c])) a.1 a.2) ?_
    rw [exp_neg,←div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm _ (exp ε),
      ←mul_div_assoc]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right e p.le)
  linarith only [b,mul_le_mul_of_nonneg_right (add_one_le_exp (-ε)) a.1,
    mul_le_mul_of_nonneg_left a.2 c]

lemma Smooth.stable (h : Smooth S r ε f) (p : 0 < v) (c : 0 ≤ ε) :
    Stable S r ε (fun P => clip v (f P)) := by
  intro w hw P
  have a := h.change w⁻¹ (mem_ball_inv hw) (move w.val P)
  have d : move (w⁻¹).val (move w.val P) = P := funext fun _ => w.val.symm_apply_apply _
  rw [d] at a
  exact abs_le.mpr ⟨by linarith only [clip_delta p (h.pos _) c (h.change w hw P)],
    clip_delta p (h.pos _) c a⟩

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotAbundance
/-! A dyadic threshold with many points compared to its fourth-power envelope. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def soft (v : ℝ) (b : ℕ) (u : ℝ) := clip v u ^ b
def gauge (v u : ℝ) := (min u v)^2 + v^2 * soft v 4 u

lemma soft_unit (p : 0 < v) (q : 0 ≤ u) (b : ℕ) :
    soft v b u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (clip_unit p q).1 _,pow_le_one₀ (clip_unit p q).1 (clip_unit p q).2⟩

lemma soft_yes (p : 0 < v) (q : v ≤ u) (b : ℕ) : soft v b u = 1 := by
  rw [soft,clip,min_eq_left ((one_le_div p).mpr q),one_pow]

lemma gauge_upper (p : 0 < v) (q : 0 ≤ u) : gauge v u ≤ 2*v^2 := by
  have e := pow_le_pow_left₀ (le_min q p.le) (min_le_right u v) 2
  unfold gauge
  linarith only [e,mul_le_mul_of_nonneg_left (soft_unit p q 4).2 (sq_nonneg v)]

lemma gauge_lower (p : 0 < v) (q : 0 ≤ u) (b : u ≤ v) : u^2 ≤ gauge v u := by
  rw [gauge,min_eq_left b]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (soft_unit p q 4).1)

lemma gauge_step (p : 0 < v) (q : 0 ≤ u) :
    gauge (2*v) u + (v^2/2)*soft v 4 u ≤ gauge v u + (8*v^2)*bit (v ≤ u) := by
  by_cases e : v ≤ u
  · rw [bit_yes e,soft_yes p e,show gauge v u = 2*v^2 by
      rw [gauge,soft_yes p e,min_eq_right e];ring]
    linarith only [gauge_upper (show 0 < 2*v by positivity) q,sq_nonneg v]
  have r := le_of_not_ge e
  have t : u ≤ 2*v := by linarith only [r,p]
  have d : soft (2*v) 4 u = soft v 4 u / 16 := by
    rw [soft,soft,clip,clip,min_eq_right ((div_le_one (by positivity)).mpr t),
      min_eq_right ((div_le_one p).mpr r)]
    field_simp
    ring
  rw [bit_no e,gauge,gauge,d,min_eq_left t,min_eq_left r]
  linarith only [mul_nonneg (sq_nonneg v) (soft_unit p q 4).1]

variable {X : Type} {U : Finset X} {F : X → ℝ}

lemma abundance (μ : Law U) (h : ∀ x, 0 ≤ F x) (p : 0 < v)
    (s : 2*v^2 < μ.mean (fun x => F x ^ 2)) :
    ∃ u ≥ v, μ.mean (fun x => soft u 4 (F x)) ≤ 16*μ.prob (fun x => u ≤ F x) := by
  by_contra! z
  let D (u : ℝ) := μ.mean fun x => gauge u (F x)
  have sz (u : ℝ) (hu : v ≤ u) : D (2*u) ≤ D u := by
    have b := μ.mono (f:=fun x => gauge (2*u) (F x) + (u^2/2)*soft u 4 (F x))
      (g:=fun x => gauge u (F x) + (8*u^2)*bit (u ≤ F x))
      (fun x _ => gauge_step (p.trans_le hu) (h x))
    rw [Law.mean_add,Law.mean_add,Law.scale,Law.scale] at b
    have m := mul_le_mul_of_nonneg_left (z u hu).le (sq_nonneg u)
    unfold D
    unfold Law.prob at m
    linarith only [b,m]
  have e (i : ℕ) : D (2^i*v) ≤ 2*v^2 := by
    induction i with
    | zero =>
      rw [pow_zero,one_mul]
      exact μ.cap _ _ (fun x _ => gauge_upper p (h x))
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (sz _ (le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num)))).trans ih
  obtain ⟨x,_,c⟩ := exists_max_image U F μ.nonempty
  obtain ⟨i,d⟩ := pow_unbounded_of_one_lt (F x / v) (by norm_num : (1:ℝ) < 2)
  exact s.not_ge ((μ.mono (fun y hy => gauge_lower (by positivity : 0 < 2^i*v)
    (h y) ((c y hy).trans ((div_lt_iff₀ p).mp d).le))).trans (e i))

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotScaleChoice
/-! Choosing a sparse threshold whose envelope has comparable mass. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable {X : Type} {U : Finset X} {F : X → ℝ}

lemma moment_pos (μ : Law U) (h : ∀ x, 0 ≤ F x) (b : 0 < μ.mean (fun x => F x^2)) :
    0 < μ.mean F := by
  obtain ⟨x,_,c⟩ := exists_max_image U F μ.nonempty
  have t : μ.mean (fun y => F y^2) ≤ F x * μ.mean F := by
    rw [←Law.scale]
    exact μ.mono fun y hy => by rw [sq];exact mul_le_mul_of_nonneg_right (c y hy) (h _)
  by_contra! e
  exact b.not_ge (t.trans (mul_nonpos_of_nonneg_of_nonpos (h x) e))

lemma soft_mass (μ : Law U) (h : ∀ x, 0 ≤ F x) (l : 0 < μ.mean F) (p : 0 < v) :
    0 < μ.mean (fun x => soft v 4 (F x)) := by
  have a : μ.mean F = ∑ x ∈ U, μ.weight x * F x := μ.weighted _
  rw [a] at l
  have m : ∃ x ∈ U, 0 < μ.weight x * F x := by
    by_contra! e
    exact l.not_ge (sum_nonpos e)
  obtain ⟨x,hx,w⟩ := m
  obtain ⟨q,b⟩ := (mul_pos_iff.mp w).resolve_right (fun a => (μ.weight_nonneg x).not_gt a.1)
  rw [μ.weighted]
  apply Finset.sum_pos'
  · exact fun y _ => mul_nonneg (μ.weight_nonneg _) (soft_unit p (h _) _).1
  exact ⟨x,hx,mul_pos q (pow_pos (lt_min zero_lt_one (div_pos b p)) _)⟩

lemma choose_height (μ : Law U) (h : ∀ x, 0 ≤ F x)
    (s : spread j * (μ.mean F)^2 < μ.mean (fun x => F x^2)) :
    ∃ u : ℝ, 0 < u ∧ exp (20*width j)*μ.mean F ≤ u ∧
      0 < μ.prob (fun x => u ≤ F x) ∧
      μ.mean (fun x => soft u 4 (F x)) ≤ 16*μ.prob (fun x => u ≤ F x) := by
  have b := moment_pos μ h ((mul_nonneg (spread_pos j).le (sq_nonneg _)).trans_lt s)
  have z : 2 * exp (20*width j)^2 ≤ spread j := by
    rw [←log_le_log_iff (by positivity) (spread_pos j),Real.log_mul (by norm_num)
      (by positivity),log_pow,log_exp,log_spread,Nat.cast_ofNat]
    linarith only [Lengths.log_two_high,width_low j]
  have p : 0 < exp (20*width j) * μ.mean F := mul_pos (exp_pos _) b
  obtain ⟨u,m,q⟩ := abundance μ h p (by
    rw [mul_pow,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans_lt s)
  have r := p.trans_le m
  exact ⟨u,r,m,by linarith only [q,soft_mass μ h b r],q⟩

lemma soft_floor (p : 0 < u) (r : u/4 ≤ v) :
    bit (v ≤ d) ≤ 256 * soft u 4 d := by
  by_cases e : v ≤ d
  · rw [bit_yes e]
    have a : 1/4 ≤ clip u d :=
      le_min (by norm_num) ((le_div_iff₀ p).mpr (by linarith only [r,e]))
    unfold soft
    linarith only [pow_le_pow_left₀ (by norm_num) a 4]
  rw [bit_no e,soft]
  positivity

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotBand
/-! A short interval of logarithmic thresholds carrying little relative mass. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def bandCount (n : ℕ) := ⌈scale n ^ 70⌉₊

lemma slope {N : ℕ} (w : ℕ → ℝ) (b : w 0 < N * δ) (d : 0 ≤ w N) :
    ∃ i < N, w i ≤ w (i+1) + δ := by
  by_contra! h
  have a (i : ℕ) (r : i ≤ N) : w i + i * δ ≤ w 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [h i r,ih (Nat.le_of_succ_le r)]
  linarith only [a N le_rfl,b,d]

def slide (v c : ℝ) := v*exp c
lemma slide_pos (p : 0 < v) (c : ℝ) : 0 < slide v c := mul_pos p (exp_pos _)
lemma slide_add (v c d : ℝ) : slide (slide v c) d = slide v (c+d) := by
  rw [slide,slide,slide,exp_add,mul_assoc]
lemma slide_mono (p : 0 < v) (e : c ≤ d) : slide v c ≤ slide v d :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) p.le
lemma slide_zero (v : ℝ) : slide v 0 = v := by simp [slide]
lemma slide_half (p : 0 < v) (e : -1/2 ≤ c) : v/2 ≤ slide v c := by
  have d : 1/2 ≤ exp c := by linarith only [e,add_one_le_exp c]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left d p.le)

def pointAt (n : ℕ) (u : ℝ) (i : ℕ) : ℝ :=
  slide u ((i:ℝ)*(20*tiny n 100)-1/2)

lemma step_point (n i : ℕ) (u : ℝ) :
    pointAt n u (i+1) = slide (pointAt n u i) (20*tiny n 100) := by
  rw [pointAt,pointAt,slide_add,Nat.cast_succ]
  congr 1
  ring

namespace Window
variable (h : Window S R r k j ν)
include h

lemma steps_enough : 4096 < (bandCount n:ℝ) * tiny n 60 := by
  have s : scale n ^ 70 ≤ (bandCount n:ℝ) := Nat.le_ceil _
  have u := (mul_le_mul_of_nonneg_right s (tiny_pos n 60).le)
  rw [show (70:ℕ)=10+60 by decide,pow_add,mul_assoc,tiny,mul_inv_cancel₀
    (by have := scale_pos n;positivity),mul_one] at u
  exact (lt_of_lt_of_le (by linarith only [h.unit] : 4096 < scale n)
    (le_self_pow₀ h.unit_one (by decide : (10:ℕ) ≠ 0))).trans_le u

lemma point_upper (p : 0 < u) {i : ℕ} (c : i ≤ bandCount n) : pointAt n u i ≤ u := by
  have q := scale_pos n
  have a : (i:ℝ) ≤ 2*scale n^70 :=
    (Nat.cast_le.mpr c).trans (by
      unfold bandCount
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ scale n^70),
        one_le_pow₀ h.unit_one (n:=70)])
  refine (slide_mono p ?_).trans_eq (slide_zero u)
  have y := mul_le_mul_of_nonneg_right a (tiny_pos n 100).le
  have m : scale n ^ 70 * tiny n 100 = tiny n 30 := scale_tiny n 70 30
  linarith only [y,m,h.tiny_small (by decide : 1 < 30),h.tiny_one 1,tiny_pos n 30]

end Window

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotPoint
/-! Two powers of the same clipped function, one for smoothing and one for domination. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

lemma clip_growth (p : 0 < v) (e : 0 ≤ ε)
    (s : d ≤ exp ε*q) : clip v d ≤ exp ε * clip v q := by
  unfold clip
  rw [mul_min_of_nonneg _ _ (exp_pos _).le,mul_one]
  refine le_min ((min_le_left _ _).trans (one_le_exp_iff.mpr e)) ((min_le_right _ _).trans ?_)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right s p.le

lemma Smooth.soft (s : Smooth S r ε f) (e : 0 ≤ ε) (hp : 0 < v)
    (b₀ : 0 < b) (d : (b:ℝ)*ε ≤ δ) :
    Smooth S r δ (fun P => Slot.soft v b (f P)) := by
  refine ⟨fun P => (soft_unit hp (s.pos P) b).1,?_,?_⟩
  · intro P a
    rw [s.off _ a,Slot.soft,clip,zero_div,min_eq_right zero_le_one,zero_pow b₀.ne']
  intro w m P
  have z := pow_le_pow_left₀ (clip_unit hp (s.pos _)).1
    (clip_growth hp e (s.change w m P)) b
  rw [mul_pow,←exp_nat_mul] at z
  exact z.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr d)
    (soft_unit hp (s.pos P) b).1)

def steep (n : ℕ) := 4 + ⌈scale n ^ 200⌉₊

lemma steep_four (n : ℕ) : 4 ≤ steep n := Nat.le_add_right _ _
lemma soft_steep (hp : 0 < v) (q : 0 ≤ u) :
    soft v (steep n) u ≤ soft v 4 u :=
  pow_le_pow_of_le_one (clip_unit hp q).1 (clip_unit hp q).2 (steep_four _)

lemma Window.steep_change (h : Window S R r k j ν) :
    (steep n:ℝ)*delta n k t ≤ tiny n 500 := by
  have p := scale_pos n
  have w : (steep n:ℝ) ≤ 6*scale n ^ 200 := by
    rw [steep,Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ scale n ^ 200),
      one_le_pow₀ h.unit_one (n:=200)]
  refine (mul_le_mul w (delta_le n k t) (delta_pos _ _ _).le (by positivity)).trans ?_
  rw [mul_assoc,show scale n ^ 200 * tiny n 1000 = tiny n 800 from scale_tiny n 200 800]
  linarith only [h.tiny_small (by decide : 500 < 800),tiny_pos n 800]

lemma soft_tail (hp : 0 < v) (q : 0 ≤ u) (e : u ≤ slide v (-10*tiny n 100)) :
    soft v (steep n) u ≤ tiny n 100 * soft v 4 u := by
  have x : clip v u ≤ exp (-10*tiny n 100) :=
    (min_le_right _ _).trans ((div_le_iff₀ hp).mpr (e.trans_eq (mul_comm _ _)))
  have y := pow_le_pow_left₀ (clip_unit hp q).1 x ⌈scale n ^ 200⌉₊
  rw [←exp_nat_mul] at y
  unfold soft steep
  rw [pow_add,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (clip_unit hp q).1 4)
  refine y.trans ?_
  have p := scale_pos n
  have c := mul_le_mul_of_nonneg_right (Nat.le_ceil (scale n ^ 200)) (tiny_pos n 100).le
  have a : scale n ^ 200 * tiny n 100 = scale n ^ 100 := by
    rw [show (200:ℕ) = 100+100 by decide,pow_add,mul_assoc,tiny,
      mul_inv_cancel₀ (by positivity),mul_one]
  rw [a] at c
  rw [←log_le_log_iff (exp_pos _) (tiny_pos _ _),log_exp,tiny,log_inv]
  unfold tiny at c
  linarith only [c,Real.log_le_sub_one_of_pos (show 0 < scale n^100 by positivity),
    show 0 < scale n^100 by positivity]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotThreshold
/-! Existence of a sparse threshold with a controlled boundary and a diffuse envelope. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

lemma soft_shift (p : 0 < u) (m : u/2 ≤ v) (e : 0 ≤ d) :
    soft v 4 d ≤ 16 * soft u 4 d := by
  have a : 0 < v := by linarith only [p,m]
  have b : clip v d ≤ 2 * clip u d := by
    unfold clip
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    refine le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans ?_)
    rw [← mul_div_assoc,div_le_div_iff₀ a p]
    linarith only [mul_le_mul_of_nonneg_left m e]
  unfold soft
  refine (pow_le_pow_left₀ (clip_unit a e).1 b 4).trans_eq ?_
  rw [mul_pow];norm_num

variable [NeZero n]

def cut (f : Listing n t → ℝ) (v c : ℝ) (P : Listing n t) := slide v c ≤ f P

structure Threshold (n j : ℕ) {t : ℕ} [NeZero n] (f : Listing n t → ℝ) (v p : ℝ) : Prop where
  height : 0 < v
  pos : 0 < p
  rare : p ≤ exp (-10*width j)
  centre : (lists n t).prob (cut f v 0) = p
  major : (lists n t).mean (fun P => soft v 4 (f P)) ≤ 256*p
  thin : (lists n t).prob (cut f v (-10*tiny n 100)) ≤
    (lists n t).prob (cut f v (10*tiny n 100)) + tiny n 60*p

lemma Window.threshold (h : Window S R r k j ν)
    (b : ∀ P, 0 ≤ f P)
    (s : spread j * ((lists n t).mean f)^2 < (lists n t).mean (fun P => f P ^ 2)) :
    ∃ v p, Threshold n j f v p := by
  let μ := lists n t
  obtain ⟨u,c,d,m,q⟩ := choose_height μ b s
  let p := μ.prob (fun P => u ≤ f P)
  let w (i : ℕ) := μ.prob (fun P => pointAt n u i ≤ f P)
  have l (i : ℕ) : u/2 ≤ pointAt n u i :=
    slide_half c (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (tiny_pos n 100).le])
  have e : w 0 ≤ 4096*p := by
    have r := μ.mono (f:=fun P => bit (pointAt n u 0 ≤ f P))
      (g:=fun P => 256 * soft u 4 (f P)) (fun P _ => soft_floor c
      (by linarith only [l 0,c]))
    rw [Law.scale] at r
    exact r.trans (by unfold p;linarith only [q])
  have y := e.trans_lt (mul_lt_mul_of_pos_right h.steps_enough m)
  rw [mul_assoc] at y
  obtain ⟨i,a,z⟩ := slope w y (μ.prob_nonneg _)
  let v := slide (pointAt n u i) (10*tiny n 100)
  have x : 0 < pointAt n u i := by linarith only [l i,c]
  have lv : u/2 ≤ v := (l i).trans ((le_of_eq (slide_zero _).symm).trans
    (slide_mono x (mul_nonneg (by norm_num) (tiny_pos _ _).le)))
  have uv : v ≤ u :=
    (slide_mono x (show 10*tiny n 100 ≤ 20*tiny n 100 by
      linarith only [tiny_pos n 100])).trans ((step_point n i u).symm.le.trans (h.point_upper c a))
  have vp : 0 < v := by linarith only [c,lv]
  let r := μ.prob (cut f v 0)
  have pr : p ≤ r := μ.prob_mono (fun P _ hl => (slide_zero v).le.trans (uv.trans hl))
  refine ⟨v,r,vp,m.trans_le pr,?_,rfl,?_,?_⟩
  · have j₀ := μ.markov (P:=cut f v 0) (f:=f) (r:=v)
      (fun P _ => b P) (fun P _ e => (slide_zero v).symm.le.trans e)
    have a₀ : exp (10*width j) ≤ (1/2)*exp (20*width j) := by
      rw [←log_le_log_iff (exp_pos _) (by positivity),log_mul (by norm_num)
        (exp_pos _).ne',log_exp,log_exp,log_div (by norm_num) (by norm_num),log_one]
      linarith only [width_low j,Lengths.log_two_high]
    have m₀ := mul_le_mul_of_nonneg_right a₀ (μ.lower f 0 fun P _ => b P)
    have z₀ : exp (10*width j) * (v*r) ≤ v := by
      linarith only [mul_le_mul_of_nonneg_left j₀ (exp_pos (10*width j)).le,m₀,d,lv]
    rw [neg_mul,exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
    apply le_of_mul_le_mul_left _ vp
    linarith only [z₀]
  · have g := μ.mono (f:=fun P => soft v 4 (f P)) (g:=fun P => 16*soft u 4 (f P))
      (fun P _ => soft_shift c lv (b P))
    rw [Law.scale] at g
    exact g.trans (by change _ ≤ 256*r;change _ ≤ 16*p at q;linarith only [q,pr])
  have s₁ : slide v (-10*tiny n 100) = pointAt n u i := by
    unfold v
    rw [slide_add,show 10*tiny n 100 + -10*tiny n 100 = 0 by ring,slide_zero]
  have s₂ : slide v (10*tiny n 100) = pointAt n u (i+1) := by
    unfold v
    rw [slide_add,step_point,show 10*tiny n 100 + 10*tiny n 100 = 20*tiny n 100 by ring]
  unfold cut
  simp only [s₁,s₂]
  exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_left pr (tiny_pos _ _).le) _)

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotMarginal
/-! Relative mean error from a slowly varying function and a smoother majorant. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

lemma clip_distance (p : 0 < v) (f : 0 ≤ d) (g : 0 ≤ m) :
    |d-m| ≤ v*|clip v d-clip v m| + v⁻¹*d^2 + v⁻¹*m^2 := by
  obtain ⟨u,b⟩ := clip_lower p f
  obtain ⟨l,c⟩ := clip_lower p g
  rw [div_eq_inv_mul] at b c
  have a := abs_le.mp (le_refl |clip v d-clip v m|)
  exact abs_le.mpr ⟨by linarith only [c,u,mul_le_mul_of_nonneg_left a.1 p.le,
    show 0 ≤ v⁻¹*d^2 by positivity],
    by linarith only [b,l,mul_le_mul_of_nonneg_left a.2 p.le,
    show 0 ≤ v⁻¹*m^2 by positivity]⟩

lemma clip_osc {X : Type} {D : Finset X} (μ : Law D) (F : X → ℝ)
    (p : 0 < v) (u : ∀ x, 0 ≤ F x) :
    osc μ F ≤ v * osc μ (fun x => clip v (F x)) + 2 * (v⁻¹ * μ.mean (fun x => F x ^ 2)) := by
  let H (x y : X) := v*|clip v (F x)-clip v (F y)| + v⁻¹*F x ^ 2 + v⁻¹*F y ^ 2
  refine (μ.mono (g:=fun x => μ.mean (H x))
    (fun x _ => μ.mono (fun y _ => clip_distance p (u x) (u y)))).trans_eq ?_
  unfold H osc
  simp only [Law.mean_add,Law.const,Law.scale]
  ring

variable [NeZero n]

lemma Lower.relative (l : Lower S r k t j) (h : Window S R r k j ν)
    (sf : Smooth S r (tiny n 500) f) (sg : Smooth S r (delta n k t) g)
    (fg : ∀ P, f P ≤ g P) (e : 0 < p) (size : (lists n t).mean g ≤ 100*p) :
    deviation (lists n t) f ≤ tiny n 100*p := by
  let D := scale n
  have a : 0 < D := scale_pos n
  have v : 0 < D^200*p := by positivity
  let μ := lists n t
  have y := l.vary _ (fun P => clip_unit v (sf.pos P)) (sf.stable v (tiny_pos _ _).le)
  have m : μ.mean (fun P => (f P)^2) ≤ D*(100*p)^2 :=
    (μ.mono (fun P _ => pow_le_pow_left₀ (sf.pos P) (fg P) 2)).trans
      ((l.diffuse g sg).trans (mul_le_mul h.spread_le
        (pow_le_pow_left₀ sg.mean size 2) (sq_nonneg _) a.le))
  have q : D^200*p*tiny n 480 = tiny n 280*p := by
    rw [mul_right_comm]
    exact congrArg (· * p) (scale_tiny n 200 280)
  have w : (D^200*p)⁻¹*(D*(100*p)^2) = 10000*tiny n 199*p := by
    change _ = 10000*(D^199)⁻¹*p
    field_simp
    ring
  refine (deviation_osc μ f).trans ((clip_osc μ f v sf.pos).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left y v.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (inv_nonneg.mpr v.le))
      (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [q,w]
  linarith only [mul_le_mul_of_nonneg_right (h.tiny_small (by decide : 100 < 199)) e.le,
    mul_le_mul_of_nonneg_right (h.tiny_le (by decide : 199 ≤ 280)) e.le,
    mul_pos (tiny_pos n 199) e]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotBoundary
/-! A common soft approximation for the whole interval of thresholds. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

lemma cut_anti {P : Listing n t} (hp : 0 < v) (a : c ≤ d) (b : cut f v d P) :
    cut f v c P := (slide_mono hp a).trans b

lemma cut_error (hp : 0 < v) (a : |c| ≤ 10*tiny n 100)
    (P : Listing n t) (b : 0 ≤ f P) :
    |bit (cut f v c P)-soft v (steep n) (f P)| ≤
      bit (cut f v (-10*tiny n 100) P) - bit (cut f v (10*tiny n 100) P) +
        tiny n 100 * soft v 4 (f P) := by
  have m := (abs_le.mp a).2
  have r : -10*tiny n 100 ≤ c := by linarith only [(abs_le.mp a).1]
  have q := mul_nonneg (tiny_pos n 100).le (soft_unit hp b 4).1
  by_cases e : cut f v (10*tiny n 100) P
  · have z : v ≤ f P := ((slide_zero v).symm.le.trans (slide_mono hp
      (show 0 ≤ 10*tiny n 100 by linarith only [tiny_pos n 100]))).trans e
    rw [bit_yes e,bit_yes (cut_anti hp m e),bit_yes (cut_anti hp (r.trans m) e),
      soft_yes hp z,sub_self,abs_zero,zero_add]
    exact q
  rw [bit_no e,sub_zero]
  by_cases d : cut f v (-10*tiny n 100) P
  · rw [bit_yes d]
    obtain ⟨l,u⟩ := soft_unit hp b (steep n)
    exact (abs_le.mpr ⟨by linarith only [u,bit_pos (cut f v c P)],
      by linarith only [l,bit_le (cut f v c P)]⟩).trans (le_add_of_nonneg_right q)
  rw [bit_no d,bit_no (mt (cut_anti hp r) d),zero_sub,abs_neg,
    abs_of_nonneg (soft_unit hp b _).1,zero_add]
  exact soft_tail hp b (le_of_not_ge d)

variable [NeZero n]

lemma Threshold.boundary (b : Threshold n j f v p) (h : Window S R r k j ν)
    (a : |c| ≤ 10*tiny n 100) (q : ∀ P, 0 ≤ f P) :
    (lists n t).mean (fun P => |bit (cut f v c P)-soft v (steep n) (f P)|) ≤
      tiny n 59*p := by
  let μ := lists n t
  refine (μ.mono (fun P _ => cut_error (f:=f) b.height a P (q P))).trans ?_
  rw [Law.mean_add,Law.mean_sub,Law.scale]
  have z := b.thin
  unfold Law.prob at z
  linarith only [z,mul_le_mul_of_nonneg_left b.major (tiny_pos n 100).le,
    mul_le_mul_of_nonneg_right (h.tiny_le (by decide : 60 ≤ 100)) b.pos.le,
    mul_le_mul_of_nonneg_right (h.tiny_small (by decide : 59 < 60)) b.pos.le,
    mul_pos (tiny_pos n 60) b.pos]

lemma Threshold.total (b : Threshold n j f v p) (h : Window S R r k j ν)
    (q : ∀ P, 0 ≤ f P) :
    |(lists n t).mean (fun P => soft v (steep n) (f P)) - p| ≤ tiny n 59*p := by
  rw [abs_sub_comm]
  nth_rw 1 [←b.centre]
  rw [Law.prob,←Law.mean_sub]
  refine (mean_abs _ _).trans ?_
  exact b.boundary h (by rw [abs_zero];linarith only [tiny_pos n 100]) q

end Babai.Alt.Slot
end
