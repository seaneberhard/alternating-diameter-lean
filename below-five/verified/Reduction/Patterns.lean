import Reduction.Prediction

noncomputable section -- Babai.SignedEntry
/-! Signed estimate for a single matrix element. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p} {s : Shape q h} {t : Shape h b}

lemma Avoids.tensor (off : Avoids P u) (hs : Full s) : Avoids P (tensor s u) := by
  intro z nz i j
  have e := mul_ne_zero_iff.mp nz
  rcases hs j with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact off _ e.1 i l
  exact off _ e.2 i l

lemma Avoids.fewer (off : Avoids P u) (e : Fin d ↪ Fin p) : Avoids (face e P) u :=
  fun _ hy i j => off _ hy (e i) j

lemma pin_fewer (e : Fin d ↪ Fin p) {v : A n} (h : pin P F v) :
    pin (face e P) F v := fun i => h (e i)

lemma precision_mass (hn : 1 ≤ n) (hb : b ≤ k)
    {g : Tuples n b → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    precision n k * (∑ z, |g z|) ≤ 1 := by
  unfold precision
  rw [inv_mul_le_iff₀ (by positivity),mul_one]
  refine (sum_le_sum (fun z _ => hg z)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,slots_card]
  exact (slots_le n b).trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by omega))

lemma tensor_unit (norm : energy u ≤ 1) (s : Shape q h) (z : Tuples n h) :
    |tensor s u z| ≤ 1 := by
  have c (y : Tuples n q) : |u y| ≤ 1 := by
    have e := (coord_sq u y).trans norm
    nlinarith only [e,sq_abs (u y),sq_nonneg (|u y| - 1)]
  simpa only [one_pow] using tensor_abs (s:=s) c z

lemma double_unit (norm : energy u ≤ 1) (s : Shape q h) (t : Shape h b)
    (z : Tuples n b) : |tensor t (tensor s u) z| ≤ 1 := by
  simpa only [one_pow] using tensor_abs (s:=t) (tensor_unit norm s) z

lemma signed_entry (hk : k+2 ≤ n) (large : 2*k ≤ n) (hp : p+b ≤ k) (hb : b ≤ 2*h)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (ht : Full t) (z : Tuples n b) :
    |μ.mean (fun v => bit (pin P F v) * tensor t (tensor s u) (v • z))| ≤
      chargePins n F.card p * (((2*h).factorial:ℝ) + 1) * (slots n b)⁻¹ := by
  have nn : 0 ≤ precision n k := by unfold precision;positivity
  refine (pin_forward (marginal hm hk hp) nn F z ((off.tensor hs).tensor ht)).trans ?_
  apply pay_slots (by omega) (by omega) _ (by positivity)
  exact add_le_add ((tensor_signed hs ht hu norm).trans
    (Nat.cast_le.mpr (Nat.factorial_le hb)))
    (precision_mass (by omega) (by omega) (double_unit norm s t))

end Babai.Alt
end

noncomputable section -- Babai.Matrix
/-! Uncentred matrix moments using counting inner products. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y] {μ : Law B} {Z : G → X → ℝ}

def cross (μ : Law B) (Z : G → X → ℝ) (W : G → Y → ℝ) (z : X × Y) :=
  μ.mean (fun g => Z g z.1 * W g z.2)

def gram (μ : Law B) (Z : G → X → ℝ) := cross μ Z Z

def squareVec (t : X → ℝ) (z : X × X) := t z.1*t z.2

lemma square_energy (t : X → ℝ) : energy (squareVec t) = energy t ^ 2 := by
  unfold energy squareVec
  rw [Fintype.sum_prod_type,sq,sum_mul]
  exact sum_congr rfl (fun x _ => by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => mul_pow _ _ _))

lemma square_pair (s t : X → ℝ) : pairing (squareVec s) (squareVec t) = pairing s t ^ 2 := by
  unfold pairing squareVec
  rw [Fintype.sum_prod_type,sq,sum_mul]
  exact sum_congr rfl (fun x _ => by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring))

lemma weighted_square (μ : Law B) (w : G → ℝ) (Z : G → X → ℝ) (t : X → ℝ) :
    μ.mean (fun g => w g * pairing (Z g) t ^ 2) =
      pairing (fun z => μ.mean (fun g => w g * squareVec (Z g) z)) (squareVec t) := by
  simp_rw [← square_pair]
  unfold pairing
  simp only [mul_sum]
  rw [μ.linear_sum univ (fun z g => w g * (squareVec (Z g) z * squareVec t z))]
  apply sum_congr rfl
  intro z _
  rw [mul_comm _ (squareVec t z),← μ.scale]
  exact μ.congr (fun _ _ => by ring)

lemma gram_pair (μ : Law B) (Z : G → X → ℝ) (t : X → ℝ) :
    μ.mean (fun g => pairing (Z g) t ^ 2) = pairing (gram μ Z) (squareVec t) := by
  simpa only [one_mul] using! weighted_square μ (fun _ => 1) Z t

def QuadraticBound (μ : Law B) (Z : G → X → ℝ) (a : ℝ) :=
  ∀ t, μ.mean (fun g => pairing (Z g) t ^ 2) ≤ a * energy t

lemma gram_bound (μ : Law B) (Z : G → X → ℝ) :
    QuadraticBound μ Z (√(energy (gram μ Z))) := by
  intro t
  rw [gram_pair]
  have h := Real.sqrt_le_sqrt (pairing_sq (gram μ Z) (squareVec t))
  rw [Real.sqrt_sq_eq_abs,square_energy,Real.sqrt_mul (energy_nonneg _),
    Real.sqrt_sq (energy_nonneg _)] at h
  exact (le_abs_self _).trans h

lemma uniform_second (h : B.Nonempty) (Z : G → X → ℝ) :
    QuadraticBound (Law.uniform h) Z a ↔ Second B Z a := by
  have pos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  unfold QuadraticBound Second
  apply forall_congr'
  intro t
  rw [mul_assoc]
  exact inv_mul_le_iff₀ pos

lemma pairing_abs (f g : X → ℝ) :
    pairing f g ≤ ∑ x, |f x| * |g x| :=
  sum_le_sum (fun _ _ => (le_abs_self _).trans_eq (abs_mul _ _))

end Babai
end

noncomputable section -- Babai.Cross
/-! Mixed moments are controlled in squared Hilbert–Schmidt norm by
one operator norm and one trace, with no dimension loss. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y] {μ : Law B} {Z : G → X → ℝ}

namespace Law

lemma cauchy (μ : Law B) (f g : G → ℝ) :
    μ.mean (fun x => f x * g x) ^ 2 ≤
      μ.mean (fun x => f x ^ 2) * μ.mean (fun x => g x ^ 2) := by
  have e (x : G) : √(μ.weight x)*f x*(√(μ.weight x)*g x) = μ.weight x * (f x * g x) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.weight_nonneg _)]
  have h := sum_mul_sq_le_sq_mul_sq B
    (fun x => √(μ.weight x)*f x) (fun x => √(μ.weight x)*g x)
  simp only [e,mul_pow,Real.sq_sqrt (μ.weight_nonneg _)] at h
  rwa [μ.weighted,μ.weighted,μ.weighted]

lemma abs_mean (μ : Law B) (f : G → ℝ) :
    |μ.mean f| ≤ μ.mean (fun x => |f x|) := by
  rw [μ.weighted,μ.weighted]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (μ.weight_nonneg x)]

lemma times (μ : Law B) (f : G → ℝ) (c : ℝ) :
    μ.mean (fun x => f x * c) = μ.mean f * c := by
  rw [mul_comm _ c,← μ.scale]
  exact μ.congr fun _ _ => mul_comm _ _

end Law

lemma QuadraticBound.column (d : QuadraticBound μ Z a) (ha : 0 ≤ a) (w : G → ℝ) :
    energy (fun x => μ.mean (fun g => Z g x*w g)) ≤ a * μ.mean (fun g => w g^2) := by
  let c (x : X) := μ.mean (fun g => Z g x*w g)
  have e : μ.mean (fun g => pairing (Z g) c * w g) = energy c := by
    rw [← pairing_self]
    unfold pairing
    simp_rw [sum_mul]
    rw [μ.linear_sum univ (fun x g => Z g x*c x*w g)]
    exact sum_congr rfl fun x _ => by
      rw [← μ.times (fun g => Z g x*w g) (c x)]
      exact μ.congr fun _ _ => by ring
  have b := (μ.cauchy (fun g => pairing (Z g) c) w).trans
    (mul_le_mul_of_nonneg_right (d c) (μ.lower _ _ (fun _ _ => sq_nonneg _)))
  rw [e,sq,mul_comm a,mul_assoc] at b
  rcases (energy_nonneg c).eq_or_lt with z|lt
  · change energy c ≤ _
    rw [← z]
    exact mul_nonneg ha (μ.lower _ _ (fun _ _ => sq_nonneg _))
  exact le_of_mul_le_mul_left b lt

lemma QuadraticBound.cross_energy (d : QuadraticBound μ Z a) (ha : 0 ≤ a) (W : G → Y → ℝ) :
    energy (cross μ Z W) ≤ a * μ.mean (fun g => energy (W g)) := by
  unfold energy cross
  rw [Fintype.sum_prod_type,sum_comm,μ.linear_sum univ (fun y g => W g y ^ 2),mul_sum]
  exact sum_le_sum fun y _ => d.column ha (fun g => W g y)

end Babai
end

noncomputable section -- Babai.Transition
/-! Split a doubly stochastic transition matrix at an arbitrary threshold.
The first argument is the output. The second argument is the input. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y] {μ : Law B} {Z : G → X → ℝ}

namespace Law
variable [Group G] [MulAction G X] (ν : Law C) {τ : ℝ}

def kernel (z y : X) := ν.prob fun x => x • y = z

def light (τ : ℝ) (z y : X) := bit (ν.kernel z y ≤ τ) * ν.kernel z y
def heavy (τ : ℝ) (z y : X) := bit (τ < ν.kernel z y) * ν.kernel z y

def Tail (ν : Law C) (X : Type*) [Fintype X] [MulAction G X] (τ β : ℝ) :=
  ∑ y : X, ∑ z : X, ν.heavy τ z y ≤ (Fintype.card X:ℝ)*β

omit [Fintype X] in
lemma kernel_nn (z y : X) : 0 ≤ ν.kernel z y := ν.prob_nonneg _

omit [Fintype X] in
lemma light_nn (τ : ℝ) (z y : X) : 0 ≤ ν.light τ z y :=
  mul_nonneg (bit_pos _) (ν.kernel_nn _ _)

omit [Fintype X] in
lemma heavy_nn (τ : ℝ) (z y : X) : 0 ≤ ν.heavy τ z y :=
  mul_nonneg (bit_pos _) (ν.kernel_nn _ _)

omit [Fintype X] in
lemma light_le (ht : 0 ≤ τ) (z y : X) : ν.light τ z y ≤ τ := by
  unfold light
  by_cases h : ν.kernel z y ≤ τ
  · rw [bit_yes h,one_mul];exact h
  rw [bit_no h,zero_mul]
  exact ht

omit [Fintype X] in
lemma split_kernel (τ : ℝ) (z y : X) :
    ν.light τ z y + ν.heavy τ z y = ν.kernel z y := by
  rcases le_or_gt (ν.kernel z y) τ with h|h
  · simp [light,heavy,h,not_lt.mpr h]
  simp [light,heavy,h,not_le.mpr h]

lemma kernel_sum (y : X) : ∑ z, ν.kernel z y = 1 :=
  ν.mass_sum (fun g => g • y) (fun _ _ => mem_univ _)

lemma kernel_apply (f : X → ℝ) (y : X) :
    ∑ z, ν.kernel z y * f z = ν.mean (fun g => f (g • y)) :=
  ν.push_sum (fun g => g • y) (fun _ _ => mem_univ _) f

lemma light_sum (τ : ℝ) (y : X) : ∑ z, ν.light τ z y ≤ 1 := by
  rw [← ν.kernel_sum y]
  exact sum_le_sum fun z _ => (le_add_of_nonneg_right (ν.heavy_nn τ z y)).trans_eq
    (ν.split_kernel _ _ _)

lemma heavy_sum (τ : ℝ) (y : X) : ∑ z, ν.heavy τ z y ≤ 1 := by
  rw [← ν.kernel_sum y]
  exact sum_le_sum fun z _ => (le_add_of_nonneg_left (ν.light_nn τ z y)).trans_eq
    (ν.split_kernel _ _ _)

lemma light_energy (ht : 0 ≤ τ) (y : X) : energy (fun z => ν.light τ z y) ≤ τ := by
  unfold energy
  refine le_trans ?_ (mul_le_of_le_one_right ht (ν.light_sum τ y))
  rw [mul_sum]
  exact sum_le_sum fun z _ => by
    rw [sq];exact mul_le_mul_of_nonneg_right (ν.light_le ht z y) (ν.light_nn _ _ _)

lemma heavy_apply (f : X → ℝ) (τ : ℝ) (y : X) :
    ∑ z, ν.heavy τ z y * f z =
      ν.mean (fun g => bit (τ < ν.kernel (g • y) y)*f (g • y)) := by
  rw [← ν.kernel_apply (fun z => bit (τ < ν.kernel z y)*f z) y]
  exact sum_congr rfl fun _ _ => by unfold heavy;ring

lemma light_apply (f : X → ℝ) (τ : ℝ) (y : X) :
    ∑ z, ν.light τ z y * f z =
      ν.mean (fun g => bit (ν.kernel (g • y) y ≤ τ)*f (g • y)) := by
  rw [← ν.kernel_apply (fun z => bit (ν.kernel z y ≤ τ)*f z) y]
  exact sum_congr rfl fun _ _ => by unfold light;ring

end Law
end Babai
end

noncomputable section -- Babai.Schur
/-! Schur's bound for a positive outer product average, and the trace
bound for errors. Neither estimate needs a spectral decomposition. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y] {μ : Law B} {Z : G → X → ℝ}

lemma schur_point {f : X → ℝ} (h : ∀ i, 0 ≤ f i) (t : X → ℝ) :
    pairing f t ^ 2 ≤ (∑ i, f i) * ∑ i, f i * t i ^ 2 := by
  have b := sum_mul_sq_le_sq_mul_sq univ
    (fun i => √(f i)) (fun i => √(f i)*t i)
  simp only [← mul_assoc,Real.mul_self_sqrt (h _),mul_pow,Real.sq_sqrt (h _)] at b
  exact b

lemma schur_bound (ha : 0 ≤ a) (h : ∀ g ∈ B, ∀ x, 0 ≤ Z g x)
    (rows : ∀ g ∈ B, ∑ x, Z g x ≤ a) (cols : ∀ x, μ.mean (fun g => Z g x) ≤ b) :
    QuadraticBound μ Z (a*b) := by
  intro t
  have w (g : G) (hg : g ∈ B) :
      pairing (Z g) t ^ 2 ≤ a * (∑ x, Z g x * t x ^ 2) :=
    (schur_point (h _ hg) t).trans (mul_le_mul_of_nonneg_right (rows _ hg)
      (sum_nonneg (fun x _ => mul_nonneg (h _ hg x) (sq_nonneg _))))
  refine (μ.mono w).trans ?_
  rw [μ.scale,mul_assoc,μ.linear_sum univ (fun x g => Z g x * t x ^ 2)]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [energy,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [μ.times]
  exact mul_le_mul_of_nonneg_right (cols x) (sq_nonneg _)

lemma trace_bound (μ : Law B) (Z : G → X → ℝ) :
    QuadraticBound μ Z (μ.mean (fun g => energy (Z g))) := by
  intro t
  rw [← μ.times]
  exact μ.mono fun _ _ => pairing_sq _ _

lemma QuadraticBound.add {W : G → X → ℝ} (hz : QuadraticBound μ Z a)
    (hw : QuadraticBound μ W b) :
    QuadraticBound μ (fun g x => Z g x + W g x) (2*(a+b)) := by
  intro t
  have p (g : G) : pairing (fun x => Z g x + W g x) t ^ 2 ≤
      2*(pairing (Z g) t ^ 2 + pairing (W g) t ^ 2) := by
    have e : pairing (fun x => Z g x + W g x) t =
        pairing (Z g) t + pairing (W g) t :=
      by simp only [pairing,add_mul,sum_add_distrib]
    rw [e]
    nlinarith only [sq_nonneg (pairing (Z g) t - pairing (W g) t)]
  refine (μ.mono (fun g _ => p g)).trans ?_
  rw [μ.scale,μ.mean_add,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hz t) (hw t)) (by norm_num)

end Babai
end

noncomputable section -- Babai.Retention
/-! Keeping the light transitions of a nonnegative vector and controlling
the omitted mass on the entire fibre. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y] {μ : Law B} {Z : G → X → ℝ}

namespace Law
variable [Group G] [MulAction G X] (ν : Law C) {τ : ℝ}

def retained (f : X → ℝ) (τ : ℝ) (g : G) (y : X) :=
  bit (ν.kernel (g • y) y ≤ τ)*f (g • y)

def omitted (f : X → ℝ) (τ : ℝ) (g : G) (y : X) :=
  bit (τ < ν.kernel (g • y) y)*f (g • y)

def heavyRow (τ : ℝ) (z : X) := ∑ y, ν.heavy τ z y

lemma kept (f : X → ℝ) (ht : 0 ≤ τ) (ha : 0 ≤ a)
    (pos : ∀ x, 0 ≤ f x) (hf : ∑ x, f x ≤ a) :
    QuadraticBound ν (ν.retained f τ) (a*(τ*a)) := by
  refine schur_bound ha (fun _ _ _ => mul_nonneg (bit_pos _) (pos _)) ?_ ?_
  · intro g _
    have le (y : X) : ν.retained f τ g y ≤ f (g • y) :=
      mul_le_of_le_one_left (pos _) (bit_le _)
    exact (sum_le_sum (s:=univ) (fun y _ => le y)).trans
      ((Equiv.sum_comp (MulAction.toPerm g) f).le.trans hf)
  intro y
  unfold retained
  rw [← ν.light_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf ht)
  rw [mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ν.light_le ht z y) (pos z)

lemma lost (f : X → ℝ) (τ : ℝ) :
    ν.mean (fun g => energy (ν.omitted f τ g)) =
      ∑ z, ν.heavyRow τ z * f z^2 := by
  have e (g : G) : energy (ν.omitted f τ g) =
      ∑ y, bit (τ < ν.kernel (g • y) y) * (f (g • y))^2 := by
    unfold energy omitted
    apply sum_congr rfl
    intro y _
    unfold bit
    split <;> simp
  rw [ν.congr (fun g _ => e g),ν.linear_sum univ (fun y g =>
    bit (τ < ν.kernel (g • y) y)*(f (g • y))^2)]
  simp_rw [heavyRow,sum_mul]
  rw [sum_comm (f:=fun z y => ν.heavy τ z y * f z^2)]
  exact sum_congr rfl fun y _ => (ν.heavy_apply (fun z => f z^2) τ y).symm

lemma retain_bound (f : X → ℝ) (ht : 0 ≤ τ) (ha : 0 ≤ a)
    (pos : ∀ x, 0 ≤ f x) (hf : ∑ x, f x ≤ a) (v : G) :
    QuadraticBound ν (shifted f v)
      (2*(a*(τ*a) + ∑ z, ν.heavyRow τ (v⁻¹ • z)*f z^2)) := by
  let w (x : X) := f (v • x)
  have hw : ∑ x, w x ≤ a := (Equiv.sum_comp (MulAction.toPerm v) f).le.trans hf
  have c := (ν.kept w ht ha (fun _ => pos _) hw).add (trace_bound ν (ν.omitted w τ))
  rw [ν.lost] at c
  have e : shifted f v = fun x y => ν.retained w τ x y + ν.omitted w τ x y := by
    funext x y
    rcases le_or_gt (ν.kernel (x • y) y) τ with h|h
    · simp [shifted,w,retained,omitted,h,not_lt.mpr h,mul_smul]
    simp [shifted,w,retained,omitted,h,not_le.mpr h,mul_smul]
  have r : ∑ z, ν.heavyRow τ z * w z^2 = ∑ z, ν.heavyRow τ (v⁻¹ • z)*f z^2 := by
    rw [← Equiv.sum_comp (MulAction.toPerm v : Equiv.Perm X)
      (fun z => ν.heavyRow τ (v⁻¹ • z)*f z^2)]
    simp only [MulAction.toPerm_apply,inv_smul_smul,w]
  rw [e,← r]
  exact c

end Law
end Babai
end

noncomputable section -- Babai.InverseMean
/-! Unsigned average of the trace of the omitted vector.
A level-q observation only costs q of the available k coordinates. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p} {τ : ℝ}

lemma inverse_pinned (hk : k+2 ≤ n) (large : 2*k ≤ n) (hp : p+q ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) {t : Tuples n q} (dis : Apart P t)
    (z : Tuples n q) :
    μ.prob (fun v => pin P F v ∧ v⁻¹ • t = z) ≤
      chargePins n F.card p * 2 * (slots n q)⁻¹ := by
  exact (pin_inversepoint (marginal hm hk hp) he F z dis).trans
    (pay_slots (by omega) (by omega) F.card (by positivity) (by linarith))

lemma inverse_mean (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+q ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) {t : Tuples n q} (dis : Apart P t)
    (f : Tuples n q → ℝ) (pos : ∀ z, 0 ≤ f z) (size : ∑ z, f z ≤ slots n q * β) :
    μ.mean (fun v => bit (pin P F v) * f (v⁻¹ • t)) ≤
      chargePins n F.card d * 2 * β := by
  have e (v : A n) : bit (pin P F v)*f (v⁻¹ • t) =
      ∑ z, f z * bit (pin P F v ∧ v⁻¹ • t = z) := by
    rw [sum_eq_single_of_mem (v⁻¹ • t) (mem_univ _) (fun _ _ ne => by
      rw [bit_no (fun h => ne h.2.symm),mul_zero]),bit_and,bit_yes rfl,mul_one,mul_comm]
  let r := Fin.castLEEmb le
  have o : Apart (face r P) t := fun i j => dis (r i) j
  have fwd (z : Tuples n q) :
      μ.prob (fun v => pin P F v ∧ v⁻¹ • t = z) ≤
        chargePins n F.card d * 2 * (slots n q)⁻¹ :=
    le_trans (μ.prob_mono (fun _ _ h => ⟨pin_fewer r h.1,h.2⟩))
      (inverse_pinned hk large cap hm he he' F o z)
  rw [μ.congr (fun v _ => e v),μ.linear_sum univ
    (fun z v => f z * bit (pin P F v ∧ v⁻¹ • t = z))]
  simp_rw [μ.scale]
  refine (sum_le_sum (s:=univ) fun z _ => mul_le_mul_of_nonneg_left (fwd z) (pos z)).trans ?_
  have slot := slots_pos (show q ≤ n by omega)
  have nn := chargePins_nn n F.card d
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_
  field_simp

lemma lost_average (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+q ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (tail : ν.Tail (Tuples n q) τ β) (hb : 0 ≤ β) :
    μ.mean (fun v => bit (pin P F v) * (∑ z, ν.heavyRow τ (v⁻¹ • z)*u z^2)) ≤
      chargePins n F.card d * 2 * β := by
  have size : ∑ z : Tuples n q, ν.heavyRow τ z ≤ slots n q * β := by
    unfold Law.heavyRow
    rw [sum_comm,← slots_card]
    exact tail
  let w := chargePins n F.card d * 2 * β
  have nn : 0 ≤ w := by unfold w; have := chargePins_nn n F.card d;positivity
  have cost (z : Tuples n q) :
      μ.mean (fun v => bit (pin P F v) * (ν.heavyRow τ (v⁻¹ • z)*u z^2)) ≤ w*u z^2 := by
    by_cases zero : u z = 0
    · simp [zero,μ.const]
    simp_rw [← mul_assoc]
    rw [μ.times]
    refine mul_le_mul_of_nonneg_right (inverse_mean hk large le cap hm he he' F
      (off z zero) _ ?_ size) (sq_nonneg _)
    exact fun _ => sum_nonneg fun _ _ => ν.heavy_nn _ _ _
  simp_rw [mul_sum]
  rw [μ.linear_sum univ (fun z v => bit (pin P F v) *
    (ν.heavyRow τ (v⁻¹ • z)*u z^2))]
  refine (sum_le_sum (fun z _ => cost z)).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right nn norm

end Babai.Alt
end

noncomputable section -- Babai.Spikes
/-! The large coordinates have a small first moment. The light transition
test on that part only uses level q, so it loses fewer membership tests. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p} {τ M : ℝ}

def spikes (M : ℝ) (u : Tuples n q → ℝ) (z : Tuples n q) :=
  if M⁻¹ < |u z| then |u z| else 0

def low (M : ℝ) (u : Tuples n q → ℝ) (z : Tuples n q) :=
  if M⁻¹ < |u z| then 0 else |u z|

lemma spikes_parts (M : ℝ) (u : Tuples n q → ℝ) (z : Tuples n q) :
    |u z| = spikes M u z + low M u z := by
  unfold spikes low
  split <;> simp

lemma spikes_nn (M : ℝ) (u : Tuples n q → ℝ) (z : Tuples n q) : 0 ≤ spikes M u z := by
  unfold spikes
  split <;> simp

lemma low_nn (M : ℝ) (u : Tuples n q → ℝ) (z : Tuples n q) : 0 ≤ low M u z := by
  unfold low
  split <;> simp

lemma low_le (hM : 0 < M) (u : Tuples n q → ℝ) (z : Tuples n q) :
    low M u z ≤ M⁻¹ := by
  unfold low
  split
  · positivity
  exact le_of_not_gt (by assumption)

lemma spikes_energy (M : ℝ) (u : Tuples n q → ℝ) : energy (spikes M u) ≤ energy u := by
  unfold energy
  apply sum_le_sum
  intro z _
  unfold spikes
  split <;> simp [sq_nonneg]

lemma spikes_sum (hM : 0 < M) (norm : energy u ≤ 1) : ∑ z, spikes M u z ≤ M := by
  refine le_trans ?_ (mul_le_of_le_one_right hM.le norm)
  rw [energy,mul_sum]
  refine sum_le_sum fun z _ => ?_
  unfold spikes
  split
  · rename_i gt
    have hl : 1 ≤ M*|u z| := by
      have b := (div_lt_iff₀ hM).mp (show 1/M < |u z| by simpa using gt)
      rw [mul_comm];exact b.le
    have e := mul_le_mul_of_nonneg_right hl (abs_nonneg (u z))
    rwa [one_mul,mul_assoc,← sq,sq_abs] at e
  positivity

lemma Avoids.spikes (off : Avoids P u) (M : ℝ) : Avoids P (spikes M u) := by
  intro z nz
  apply off
  intro h
  simp [Alt.spikes,h] at nz

def spikeLoss (n f p d : ℕ) (M τ β : ℝ) :=
  2*(2*chargePins n f p * (M*(τ*M)) + chargePins n f d * 2 * β)

theorem sparse_average (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p)
    (cap : d+q ≤ k) (pk : p ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (tail : ν.Tail (Tuples n q) τ β) (hb : 0 ≤ β) (ht : 0 ≤ τ) (hM : 0 < M) :
    ∃ r : A n → ℝ, (∀ v, 0 ≤ r v ∧ QuadraticBound ν (shifted (spikes M u) v) (r v)) ∧
      μ.mean (fun v => bit (pin P F v) * r v) ≤ spikeLoss n F.card p d M τ β := by
  let w := spikes M u
  let e (v : A n) := ∑ z, ν.heavyRow τ (v⁻¹ • z)*w z^2
  refine ⟨fun v => 2*(M*(τ*M) + e v),fun v => ⟨?_,ν.retain_bound _ ht hM.le
    (spikes_nn _ _) (spikes_sum hM norm) v⟩,?_⟩
  · have r : 0 ≤ e v := sum_nonneg fun _ _ => mul_nonneg
      (sum_nonneg fun _ _ => ν.heavy_nn _ _ _) (sq_nonneg _)
    positivity
  have cost := lost_average hk large le cap hm he he' F (off.spikes M)
    ((spikes_energy _ _).trans norm) tail hb
  have prob := pin_upper (by omega) (by omega) P F (marginal hm hk pk) he'
  have alg (v : A n) :
      bit (pin P F v) * (2*(M*(τ*M)+e v)) =
        2*(bit (pin P F v)*(M*(τ*M)) + bit (pin P F v)*e v) := by ring
  rw [μ.congr (fun v _ => alg v),μ.scale,μ.mean_add,μ.times]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right prob (by positivity)) cost) (by norm_num)

end Babai.Alt
end

noncomputable section -- Babai.SplitGram
/-! Pointwise decomposition on one shape. Light entries keep the signs
of both original harmonic factors. The mixed terms are full matrices. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {M τ : ℝ} {s : Shape q h}

def signedTerm (ν : Law C) (τ : ℝ) (s : Shape q h) (u : Tuples n q → ℝ)
    (v : A n) (y : Tuples n h) :=
  pairing (fun z => tensor s u (v • z)) (fun z => ν.light τ z y)

def denseTerm (ν : Law C) (τ M : ℝ) (y : Tuples n h) :=
  (∑ z, ν.heavy τ z y) * M⁻¹ ^ 2

def mixedTerm (ν : Law C) (M : ℝ) (u : Tuples n q → ℝ) (v : A n) :=
  cross ν (shifted (spikes M u) v) (shifted (fun z => |u z|) v)

lemma signed_mean (ν : Law C) (τ : ℝ) (s : Shape q h) (u : Tuples n q → ℝ)
    (v : A n) (y : Tuples n h) :
    signedTerm ν τ s u v y =
      ν.mean (fun x => bit (ν.kernel (x • y) y ≤ τ) * tensor s u (v • x • y)) := by
  refine Eq.trans ?_ (ν.light_apply (fun z => tensor s u (v • z)) τ y)
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma dense_mean (ν : Law C) (τ M : ℝ) (y : Tuples n h) :
    denseTerm ν τ M y = ν.mean (fun x => bit (τ < ν.kernel (x • y) y) * M⁻¹ ^ 2) := by
  rw [denseTerm,sum_mul]
  exact ν.heavy_apply (fun _ => M⁻¹ ^ 2) τ y

lemma product_point (hM : 0 < M) (u : Tuples n q → ℝ) (a b : Tuples n q) (P : Prop) :
    |bit (¬P) * (u a*u b)| ≤ bit (¬P)*M⁻¹ ^ 2 +
      spikes M u a * |u b| + spikes M u b * |u a| := by
  have ra := spikes_nn M u a
  have rb := spikes_nn M u b
  by_cases hp : P
  · rw [bit_no (not_not.mpr hp),zero_mul,zero_mul,abs_zero]
    positivity
  rw [bit_yes hp,one_mul,one_mul,abs_mul]
  have w := mul_le_mul (low_le hM u a) (low_le hM u b) (low_nn M u b) (by positivity)
  rw [spikes_parts M u a,spikes_parts M u b]
  nlinarith only [w,mul_nonneg ra rb]

lemma split_gram (ν : Law C) (τ : ℝ) (hM : 0 < M) (s : Shape q h)
    (u : Tuples n q → ℝ) (v : A n) (y : Tuples n h) :
    |gram ν (shifted u v) (pairAt s y)| ≤ |signedTerm ν τ s u v y| + denseTerm ν τ M y +
      mixedTerm ν M u v (pairAt s y) + mixedTerm ν M u v (pairAt s y).swap := by
  let f (x : A n) := tensor s u (v • x • y)
  let P (x : A n) := ν.kernel (x • y) y ≤ τ
  let W (x : A n) := bit (¬P x) * f x
  have c : gram ν (shifted u v) (pairAt s y) = signedTerm ν τ s u v y + ν.mean W := by
    rw [signed_mean,← ν.mean_add]
    apply ν.congr
    intro x _
    change tensor s u ((v*x) • y) = _
    change f x = bit (P x)*f x + bit (¬P x)*f x
    by_cases hp : P x <;> simp [hp]
  rw [c,dense_mean,add_assoc,add_assoc]
  refine (abs_add_le _ _).trans (add_le_add_right ((ν.abs_mean W).trans ?_) _)
  unfold mixedTerm cross
  rw [← ν.mean_add,← ν.mean_add]
  apply ν.mono
  intro x _
  rw [← add_assoc,show (τ < ν.kernel (x • y) y) = (¬P x) from propext (not_le.symm)]
  simp only [shifted,mul_smul]
  exact product_point hM u (face s.1 (v • x • y)) (face s.2 (v • x • y)) (P x)

end Babai.Alt
end
