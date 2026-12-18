import Reduction.Patterns

noncomputable section -- Babai.SignedBound
/-! The signed estimate without radiality or exact tuple transitivity.
The retained number of pins d may be chosen separately for each shape. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p} {s : Shape q h}

def patternLoss (h : ℕ) := countShapes h * (((2*h).factorial:ℝ)+1)

lemma patternLoss_nn (h : ℕ) : 0 ≤ patternLoss h := by
  unfold patternLoss countShapes
  positivity

private lemma signed_test (hk : k+2 ≤ n) (large : 2*k ≤ n) (hp : p+2*h ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (g : Tuples n h → ℝ) :
    μ.mean (fun v => bit (pin P F v) * pairing (fun z => tensor s u (v • z)) g ^ 2) ≤
      patternLoss h * chargePins n F.card p * (slots n h)⁻¹ * energy g := by
  rw [weighted_square]
  let K (x : Tuples n h × Tuples n h) :=
    μ.mean fun v => bit (pin P F v) * squareVec (fun z => tensor s u (v • z)) x
  let c := chargePins n F.card p * (((2*h).factorial:ℝ)+1)
  have nn : 0 ≤ c := mul_nonneg (chargePins_nn _ _ _) (by positivity)
  have gn := energy_nonneg g
  have hn := slots_pos (show h ≤ n by omega)
  refine (pairing_abs K (squareVec g)).trans ?_
  have e : patternLoss h * chargePins n F.card p * (slots n h)⁻¹ * energy g =
      countShapes h * (c * ((slots n h)⁻¹ * energy g)) := by
    unfold patternLoss c
    ring
  rw [e]
  refine shape_sum _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity) ?_
  intro b _ hb t ht
  have slot := slots_pos (show b ≤ n by omega)
  have ent (z : Tuples n b) : |K (pairAt t z)| ≤ c * (slots n b)⁻¹ :=
    signed_entry hk large (by omega) hb hm hu norm off F hs ht z
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ent z)
    (abs_nonneg (squareVec g (pairAt t z)))).trans ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ nn
  exact (inv_mul_le_iff₀ slot).mpr (pair_energy (by omega) t g)

theorem signed_bound (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+2*h ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (g : Tuples n h → ℝ) :
    μ.mean (fun v => bit (pin P F v) * pairing (fun z => tensor s u (v • z)) g ^ 2) ≤
      patternLoss h * chargePins n F.card d * (slots n h)⁻¹ * energy g := by
  let e := Fin.castLEEmb le
  refine le_trans ?_ (signed_test hk large cap hm hu norm (off.fewer e) F hs g)
  exact μ.mono fun _ _ => mul_le_mul_of_nonneg_right (bit_mono (pin_fewer e)) (sq_nonneg _)

end Babai.Alt
end

noncomputable section -- Babai.Pieces
/-! Energy of each part of the second-moment matrix. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p} {τ M : ℝ} {s : Shape q h}

theorem signed_energy (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+2*h ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (ν : Law C) (ht : 0 ≤ τ) :
    μ.mean (fun v => bit (pin P F v) * energy (signedTerm ν τ s u v)) ≤
      patternLoss h * chargePins n F.card d * τ := by
  let r := patternLoss h * chargePins n F.card d
  have nn : 0 ≤ r := mul_nonneg (patternLoss_nn _) (chargePins_nn _ _ _)
  have hp : 0 < slots n h := slots_pos (by omega)
  have row (y : Tuples n h) :
      μ.mean (fun v => bit (pin P F v) * signedTerm ν τ s u v y ^ 2) ≤
      r * (slots n h)⁻¹ * τ :=
    (signed_bound hk large le cap hm hu norm off F hs (fun z => ν.light τ z y)).trans
      (mul_le_mul_of_nonneg_left (ν.light_energy ht y)
        (mul_nonneg nn (inv_nonneg.mpr hp.le)))
  simp_rw [energy,mul_sum]
  rw [μ.linear_sum univ (fun y v => bit (pin P F v)*signedTerm ν τ s u v y ^ 2)]
  refine (sum_le_sum (fun y _ => row y)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,slots_card]
  change _ = r * τ
  field_simp

theorem dense_energy (tail : ν.Tail (Tuples n h) τ β) (M : ℝ) :
    energy (denseTerm (n:=n) (h:=h) ν τ M) ≤ slots n h * β * (M⁻¹)^4 := by
  have f (y : Tuples n h) : denseTerm ν τ M y ^ 2 ≤
      (∑ z, ν.heavy τ z y) * (M⁻¹)^4 := by
    rw [denseTerm,mul_pow,← pow_mul]
    have e := ν.heavy_sum τ y
    have t := mul_le_of_le_one_right (sum_nonneg (s:=univ) (fun z _ => ν.heavy_nn τ z y)) e
    rw [← sq] at t
    exact mul_le_mul_of_nonneg_right t (show 0 ≤ (M⁻¹)^4 by positivity)
  refine (sum_le_sum (fun y _ => f y)).trans ?_
  rw [← sum_mul,← slots_card]
  exact mul_le_mul_of_nonneg_right tail (by positivity)

lemma mixed_energy (norm : energy u ≤ 1) (v : A n) (ha : 0 ≤ a)
    (hs : QuadraticBound ν (shifted (spikes M u) v) a) :
    energy (mixedTerm ν M u v) ≤ a := by
  refine (hs.cross_energy ha (shifted (fun z => |u z|) v)).trans ?_
  refine mul_le_of_le_one_right ha (ν.cap _ _ ?_)
  intro x _
  unfold shifted
  rw [energy_action (fun z => |u z|) (v*x)]
  simpa [energy] using norm

lemma energy_on {X Y : Type*} [Fintype X] [Fintype Y]
    {i : X → Y} (hi : Function.Injective i) (f : Y → ℝ) :
    energy (fun x => f (i x)) ≤ energy f := by
  unfold energy
  rw [← sum_image (f:=fun x => f x ^ 2) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma four_parts {X : Type*} [Fintype X] {w f g r t : X → ℝ}
    (e : ∀ x, |w x| ≤ |f x| + g x + r x + t x) :
    energy w ≤ 4 * (energy f + energy g + energy r + energy t) := by
  unfold energy
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  have b := pow_le_pow_left₀ (abs_nonneg _) (e x) 2
  rw [sq_abs] at b
  nlinarith only [b,sq_abs (f x),sq_nonneg (|f x|-g x),
    sq_nonneg (r x-t x),sq_nonneg (|f x|+g x-(r x+t x))]

lemma gram_shape (hs : Full s) (ν : Law C) (τ : ℝ) (hM : 0 < M)
    (u : Tuples n q → ℝ) (v : A n) :
    energy (fun y => gram ν (shifted u v) (pairAt s y)) ≤
      4 * (energy (signedTerm ν τ s u v) + energy (denseTerm (h:=h) ν τ M)
        + energy (mixedTerm ν M u v) + energy (mixedTerm ν M u v)) := by
  refine (four_parts (split_gram ν τ hM s u v)).trans ?_
  have l := energy_on hs.inj (mixedTerm ν M u v)
  have r := energy_on (Prod.swap_injective.comp hs.inj) (mixedTerm ν M u v)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right l _) r) (by norm_num)

end Babai.Alt
end

noncomputable section -- Babai.AverageGram
/-! Sum the light, dense and sparse errors over the actual tuple
patterns. Inputs are explicit real thresholds and integer pin counts. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p} {τ M ξ : ℝ} {s : Shape q h}

lemma mean_four (μ : Law B) (w d f g : A n → ℝ)
    (hn : ∀ v, 0 ≤ w v) (hd : ∀ v, d v ≤ 4*(f v + c + g v + g v))
    (hf : μ.mean (fun v => w v*f v) ≤ a) (hg : μ.mean (fun v => w v*g v) ≤ β) :
    μ.mean (fun v => w v*d v) ≤ 4*(a + μ.mean w*c + 2*β) := by
  have up (v : A n) : w v*d v ≤ 4*(w v*f v + w v*c + 2*(w v*g v)) :=
    (mul_le_mul_of_nonneg_left (hd v) (hn v)).trans_eq (by ring)
  refine (μ.mono (fun v _ => up v)).trans ?_
  rw [μ.scale,μ.mean_add,μ.mean_add,μ.times,μ.scale]
  linarith only [hf,hg]

def pieceLoss (n f p h d : ℕ) (τ β M ξ : ℝ) :=
  4*(patternLoss h * chargePins n f d * τ +
    2*chargePins n f p * (slots n h * β * M⁻¹ ^ 4) + 2*ξ)

lemma pieces_average (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+2*h ≤ k)
    (pk : p ≤ k) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (hM : 0 < M) (ht : 0 ≤ τ)
    (tail : ν.Tail (Tuples n h) τ β)
    (mix : μ.mean (fun v => bit (pin P F v) * energy (mixedTerm ν M u v)) ≤ ξ) :
    μ.mean (fun v => bit (pin P F v) *
      energy (fun y => gram ν (shifted u v) (pairAt s y))) ≤
        pieceLoss n F.card p h d τ β M ξ := by
  have up := pin_upper (by omega) (by omega) P F (marginal hm hk pk)
    (precision_lt pos (by omega)).le
  have sc := signed_energy hk large le cap hm hu norm off F hs ν ht
  refine (mean_four μ (fun v => bit (pin P F v)) _ _ _
    (fun _ => bit_pos _) (gram_shape hs ν τ hM u) sc mix).trans ?_
  have g := mul_le_mul up (dense_energy tail M) (energy_nonneg _)
    (mul_nonneg (by norm_num) (chargePins_nn _ _ _))
  unfold pieceLoss
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right g _) _) (by norm_num)

def MatrixTests (ν : Law C) (k p q f : ℕ) (M ξ c : ℝ) : Prop :=
  ∀ h, q ≤ h → h ≤ 2*q → ∃ (d : ℕ) (τ β : ℝ), d ≤ p ∧ d+2*h ≤ k ∧ 0 ≤ τ ∧
    ν.Tail (Tuples n h) τ β ∧ pieceLoss n f p h d τ β M ξ ≤ c

theorem gram_average (hk : k+2 ≤ n) (large : 2*k ≤ n)
    (pk : p ≤ k) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hM : 0 < M) (hc : 0 ≤ c)
    (tests : MatrixTests ν k p q F.card M ξ c)
    (mix : μ.mean (fun v => bit (pin P F v) * energy (mixedTerm ν M u v)) ≤ ξ) :
    μ.mean (fun v => bit (pin P F v)*energy (gram ν (shifted u v))) ≤ countShapes q * c := by
  let g (z : Tuples n q × Tuples n q) (v : A n) :=
    bit (pin P F v)*gram ν (shifted u v) z ^ 2
  simp_rw [energy,mul_sum]
  rw [μ.linear_sum univ g]
  refine shape_sum _ (fun z => μ.lower _ _
    (fun _ _ => mul_nonneg (bit_pos _) (sq_nonneg _))) hc ?_
  intro h lo hi s hs
  obtain ⟨d,τ,β,le,cap,ht,tail,cost⟩ := tests h lo hi
  have w := (pieces_average hk large le cap pk pos hm hu norm off F hs hM ht tail mix).trans cost
  simp_rw [energy,mul_sum] at w
  rw [← μ.linear_sum univ (fun z => g (pairAt s z))]
  exact w

lemma sparse_mixed (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p)
    (cap : d+q ≤ k) (pk : p ≤ k) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (F : Finset (Fin n))
    (off : Avoids P u) (norm : energy u ≤ 1)
    (tail : ν.Tail (Tuples n q) τ β) (hb : 0 ≤ β) (ht : 0 ≤ τ) (hM : 0 < M) :
    μ.mean (fun v => bit (pin P F v)*energy (mixedTerm ν M u v)) ≤
      spikeLoss n F.card p d M τ β := by
  obtain ⟨r,good,cost⟩ := sparse_average hk large le cap pk hm
    (by unfold precision;positivity) (precision_lt pos (by omega)).le F off norm tail hb ht hM
  exact le_trans (μ.mono fun v _ =>
    mul_le_mul_of_nonneg_left (mixed_energy norm v (good v).1 (good v).2) (bit_pos _)) cost

end Babai.Alt
end

noncomputable section -- Babai.Cost
/-! Convert the averaged Hilbert–Schmidt estimate to the form required
by the record lemma, retaining the membership probability. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y] {μ : Law B} {Z : G → X → ℝ}

variable {A : G → Prop} {H : Finset G} {W : G → G → X → ℝ}

lemma Law.restricted_root (μ : Law B) (A : G → Prop) (f : G → ℝ) (h : ∀ v, 0 ≤ f v) :
    μ.mean (fun v => bit (A v) * √(f v)) ^ 2 ≤
      μ.prob A * μ.mean (fun v => bit (A v)*f v) := by
  have e (v : G) (x : ℝ) : bit (A v)*(bit (A v)*x) = bit (A v)*x := by
    unfold bit;split <;> simp
  have g (v : G) : bit (A v) ^ 2 = bit (A v) := by unfold bit;split <;> simp
  have p := μ.cauchy (fun v => bit (A v)) (fun v => bit (A v)*√(f v))
  simpa only [e,g,mul_pow,Real.sq_sqrt (h _),Law.prob] using p

theorem Cost.of_gram (hh : H.Nonempty) (ha : μ.prob A ≤ a) (hb : 0 ≤ b)
    (sq : a*c ≤ b^2)
    (bound : μ.mean (fun v => bit (A v)*energy (gram (Law.uniform hh) (W v))) ≤ c) :
    Cost μ A H W b := by
  let f (v : G) := energy (gram (Law.uniform hh) (W v))
  have nn (v : G) : 0 ≤ f v := energy_nonneg _
  refine ⟨fun v => √(f v),fun v _ _ => ⟨Real.sqrt_nonneg _,
    (uniform_second hh _).mp (gram_bound _ _)⟩,?_⟩
  have e := (μ.restricted_root A f nn).trans ((mul_le_mul ha bound
    (μ.lower _ _ (fun v _ => mul_nonneg (bit_pos _) (nn v))) ((μ.prob_nonneg A).trans ha)).trans sq)
  exact le_of_sq_le_sq e hb

lemma Second.scale (h : Second H Z b) (r : ℝ) :
    Second H (fun x y => r*Z x y) (b*r^2) := by
  intro t
  have e (x : G) : pairing (fun y => r*Z x y) t = r*pairing (Z x) t := by
    simp only [pairing,mul_sum,mul_assoc]
  simp_rw [e,mul_pow,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h t) (sq_nonneg r)).trans_eq (by ring)

lemma Cost.scale (h : Cost μ A H W b) (r : ℝ) :
    Cost μ A H (fun v x y => r*W v x y) (b*r^2) := by
  obtain ⟨d,up,avg⟩ := h
  refine ⟨fun v => d v*r^2,fun v hv hA =>
    ⟨mul_nonneg (up v hv hA).1 (sq_nonneg _),(up v hv hA).2.scale r⟩,?_⟩
  simp_rw [← mul_assoc]
  rw [μ.times]
  exact mul_le_mul_of_nonneg_right avg (sq_nonneg _)

end Babai
end

noncomputable section -- Babai.Covariance
/-! Conditional covariance from two transition-tail tests.
The membership event stays inside the averages, so the displayed
right hand side is an unnormalised bound. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p}

lemma Harmonic.scale (hu : Harmonic u) (a : ℝ) : Harmonic (fun z => a * u z) := by
  intro i hi e
  funext y
  have r := congrFun (hu i hi e) y
  have eq : ∑ x, bit (face e x = y) * u x = 0 := r
  change ∑ x, bit (face e x = y) * (a * u x) = 0
  rw [← mul_zero a,← eq,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma normalize (hu : Harmonic u) (off : Avoids P u) :
    ∃ w : Tuples n q → ℝ, Harmonic w ∧ Avoids P w ∧ energy w ≤ 1 ∧
      u = (fun x => √(energy u) * w x) := by
  rcases (energy_nonneg u).eq_or_lt with z|pos
  · refine ⟨u,hu,off,by rw [← z];norm_num,?_⟩
    rw [← z,energy_zero z.symm]
    ext x
    simp
  have gt := Real.sqrt_pos.mpr pos
  refine ⟨_,hu.scale (√(energy u))⁻¹,?_,?_,?_⟩
  · exact fun x nz => off x (right_ne_zero_of_mul nz)
  · rw [energy_scale,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  ext x
  rw [mul_inv_cancel_left₀ gt.ne']

/-- The first test uses the sparse threshold only at q.
The second test ranges over q ≤ h ≤ 2q, and d may vary with h. -/
def CovarianceTests (ν : Law C) (k p q f : ℕ) (a : ℝ) : Prop :=
  ∃ (d : ℕ) (τ β M ξ c : ℝ), d ≤ p ∧ d+q ≤ k ∧ 0 ≤ τ ∧ 0 ≤ β ∧ 0 < M ∧ 0 ≤ c ∧
    ν.Tail (Tuples n q) τ β ∧ spikeLoss n f p d M τ β ≤ ξ ∧
    MatrixTests ν k p q f M ξ c ∧
    2*chargePins n f p * (countShapes q * c) ≤ a^2

theorem covariance (hk : k+2 ≤ n) (large : 2*k ≤ n) (pk : p ≤ k) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (off : Avoids P u) (F : Finset (Fin n))
    (hh : C.Nonempty) (ha : 0 ≤ a)
    (tests : CovarianceTests (Law.uniform hh) k p q F.card a) :
    Cost μ (pin P F) C (shifted u) (a * energy u) := by
  obtain ⟨w,hw,ow,nw,eq⟩ := normalize hu off
  obtain ⟨d,τ,β,M,ξ,c,le,cap,ht,hb,hM,hc,tail,spike,pattern,price⟩ := tests
  have sparse := (sparse_mixed hk large le cap pk pos hm F ow nw tail hb ht hM).trans spike
  have avg := gram_average hk large pk pos hm hw nw ow F hM hc pattern sparse
  have prob := pin_upper (by omega) (by omega) P F (marginal hm hk pk)
    (precision_lt pos (by omega)).le
  have cost := (Cost.of_gram hh prob ha price avg).scale (√(energy u))
  rw [Real.sq_sqrt (energy_nonneg _)] at cost
  have e : shifted u (G:=A n) =
      fun v x y => √(energy u) * shifted w v x y := by
    funext v x y
    exact congrFun eq _
  rw [e]
  exact cost

end Babai.Alt
end

noncomputable section -- Babai.Rates
/-! Exponential accounting with the unnormalised membership factor.
No estimates here use limits or unspecified rounding errors. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

def cost (n : ℕ) (w x : ℝ) := w * (n:ℝ)^x

lemma nn (n : ℕ) (hw : 0 ≤ w) (x : ℝ) : 0 ≤ cost n w x := by
  unfold cost
  positivity

lemma mono (hn : 1 ≤ n) (hw : 0 ≤ w) (h : x ≤ y) : cost n w x ≤ cost n w y :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) h) hw

lemma shift (hn : 1 ≤ n) (hw : 0 ≤ w) (hc : c ≤ (n:ℝ)^z) (h : z+x ≤ y) :
    c * cost n w x ≤ cost n w y := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr hn
  unfold cost
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc (by positivity)).trans
    ((rpow_add p _ _).ge.trans (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) h))) hw

lemma pay (hn : 1 ≤ n) (hw : 0 ≤ w) (hc : c ≤ (n:ℝ)^z) (h : z+x ≤ y) (ha : 0 ≤ c)
    (e : a ≤ cost n w x) : c*a ≤ cost n w y :=
  (mul_le_mul_of_nonneg_left e ha).trans (shift hn hw hc h)

lemma ratio (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(47/100:ℝ) ≤ f) :
    chargePins n f d ≤ cost n (chargePins n f p) ((53/100:ℝ)*((p:ℝ)-d)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have base : 1 ≤ (2*(f:ℝ)/n) * (n:ℝ)^(53/100:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    calc
      (n:ℝ) = (n:ℝ)^(47/100:ℝ)*(n:ℝ)^(53/100:ℝ) := by
        rw [← rpow_add hp];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) f]) (by positivity)
  have e := one_le_pow₀ (n:=p-d) base
  rw [mul_pow,← rpow_mul_natCast hp.le,Nat.cast_sub hd] at e
  have b := le_mul_of_one_le_right (chargePins_nn n f d) e
  unfold cost chargePins at *
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le hd] at b

lemma drop (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(47/100:ℝ) ≤ f)
    (h : (53/100:ℝ)*((p:ℝ)-d) + z ≤ x) :
    chargePins n f d * (n:ℝ)^z ≤ cost n (chargePins n f p) x := by
  rw [mul_comm]
  exact pay hn (chargePins_nn _ _ _) (le_refl _) (by linarith only [h])
    (by positivity) (ratio hn hd hf)

lemma retained (hp : (p:ℝ)+q ≤ k+x)
    (hq : q ≤ h) (hh : h ≤ 2*q) (hk : 2*h ≤ k)
    (small : 100*x ≤ (35/100:ℝ)*q) :
    (53/100:ℝ)*((p:ℝ)-(min p (k-2*h):ℕ)) + (-(98/100:ℝ)*h) ≤ -99*x := by
  have y : (q:ℝ) ≤ h := by exact_mod_cast hq
  have z : (h:ℝ) ≤ 2*q := by exact_mod_cast hh
  rw [Nat.cast_min,Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  rcases le_total (p:ℝ) ((k:ℝ)-2*h) with l|l
  · rw [min_eq_left l]
    linarith only [y,small]
  rw [min_eq_right l]
  linarith only [hp,z,small]

lemma sparse_retained (hp : (p:ℝ)+q ≤ k+x) (hx : 0 ≤ x)
    (hk : q ≤ k) (small : 100*x ≤ σ*q) :
    (53/100:ℝ)*((p:ℝ)-(min p (k-q):ℕ)) + (-σ*q) ≤ -99*x := by
  rw [Nat.cast_min,Nat.cast_sub hk]
  rcases le_total (p:ℝ) ((k:ℝ)-q) with l|l
  · rw [min_eq_left l]
    linarith only [small,hx]
  rw [min_eq_right l]
  linarith only [hp,small,hx]

end Rates
end Babai.Alt
end

noncomputable section -- Babai.Decay
/-! Two transition cutoffs. Only one term uses the sparse cutoff. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

def threshold (n h : ℕ) (ρ : ℝ) := (n:ℝ)^(-(1-ρ)*h)
def decay (n h : ℕ) (ρ : ℝ) := (n:ℝ)^(-ρ*h)
def splitAt (n q : ℕ) (γ : ℝ) := (n:ℝ)^((1/2-γ)*q)

lemma threshold_nn (n h : ℕ) (ρ : ℝ) : 0 ≤ threshold n h ρ := by
  unfold threshold;positivity

lemma decay_nn (n h : ℕ) (ρ : ℝ) : 0 ≤ decay n h ρ := by
  unfold decay;positivity

lemma split_pos (hn : 1 ≤ n) (q : ℕ) (γ : ℝ) : 0 < splitAt n q γ := by
  unfold splitAt;positivity

lemma spread (hn : 1 ≤ n) (small : 100*x ≤ γ*q) :
    splitAt n q γ * (threshold n q γ * splitAt n q γ) ≤ (n:ℝ)^(-100*x) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [splitAt,threshold,← rpow_add hp,← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith only [small])

lemma dense (hn : 1 ≤ n) (hq : q ≤ h) (hh : h ≤ 2*q)
    (hd : 0 ≤ δ) (small : 100*x ≤ (δ-4*γ)*q) :
    slots n h * decay n h δ * (splitAt n q γ)⁻¹ ^ 4 ≤ (n:ℝ)^(-100*x) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h1 : (q:ℝ) ≤ h := by exact_mod_cast hq
  have h2 : (h:ℝ) ≤ 2*q := by exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slots_le n h) (decay_nn n h δ)) (by positivity)).trans ?_
  rw [splitAt,decay,← rpow_natCast,← rpow_add hp,← rpow_neg hp.le,
    ← rpow_mul_natCast hp.le,← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  push_cast
  linarith only [h2,small,mul_le_mul_of_nonneg_left h1 hd]

lemma sparse (hn : 1 ≤ n) (hf : (n:ℝ)^(47/100:ℝ) ≤ f)
    (hp : (p:ℝ)+q ≤ k+x) (hx : 0 ≤ x) (hk : q ≤ k)
    (small : 100*x ≤ σ*q) :
    chargePins n f (min p (k-q)) * decay n q σ ≤ cost n (chargePins n f p) (-99*x) :=
  drop hn (min_le_left _ _) hf (sparse_retained hp hx hk small)

lemma signed (hn : 1 ≤ n) (hf : (n:ℝ)^(47/100:ℝ) ≤ f)
    (hp : (p:ℝ)+q ≤ k+x) (hq : q ≤ h) (hh : h ≤ 2*q) (hk : 2*h ≤ k)
    (small : 100*x ≤ (35/100:ℝ)*q) :
    chargePins n f (min p (k-2*h)) * threshold n h (2/100) ≤
      cost n (chargePins n f p) (-99*x) := by
  rw [threshold,show (1-2/100:ℝ) = 98/100 by norm_num]
  exact drop hn (min_le_left _ _) hf (retained hp hq hh hk small)

end Rates
end Babai.Alt
end

noncomputable section -- Babai.TestPrices
/-! Assemble the explicit rates for the two tail hypotheses.
Here x is a small positive multiple of q. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

structure Regime (n k p q : ℕ) (x γ δ σ : ℝ) : Prop where
  size : 1 ≤ n
  side : 4*q ≤ k
  above : (p:ℝ)+q ≤ k+x
  pos : 0 ≤ x
  room : 64 ≤ (n:ℝ)^x
  base : 100*x ≤ (35/100:ℝ)*q
  spike : 100*x ≤ γ*q
  dense : 100*x ≤ (δ-4*γ)*q
  sparse : 100*x ≤ σ*q
  delta : 0 ≤ δ
  shapes : countShapes q ≤ (n:ℝ)^x
  patterns : ∀ h, q ≤ h → h ≤ 2*q → patternLoss h ≤ (n:ℝ)^x

variable (r : Regime n k p q x γ δ σ)

include r

lemma Regime.spike_cost (hf : (n:ℝ)^(47/100:ℝ) ≤ f) :
    spikeLoss n f p (min p (k-q)) (splitAt n q γ) (threshold n q γ) (decay n q σ) ≤
      cost n (chargePins n f p) (-95*x) := by
  have w := chargePins_nn n f p
  have t := mul_le_mul_of_nonneg_left (spread r.size r.spike) w
  have u := Rates.sparse r.size hf r.above r.pos (by linarith only [r.side]) r.sparse
  have b := (mono r.size w (show -100*x ≤ -99*x by linarith only [r.pos]))
  have e := shift r.size w r.room (show x+-99*x ≤ -95*x by linarith only [r.pos])
  have g := nn n w (-99*x)
  change _ ≤ cost n (chargePins n f p) (-100*x) at t
  unfold spikeLoss
  linarith only [t,u,b,e,g]

lemma Regime.piece_cost (hf : (n:ℝ)^(47/100:ℝ) ≤ f) (lq : q ≤ h) (hq : h ≤ 2*q) :
    pieceLoss n f p h (min p (k-2*h)) (threshold n h (2/100)) (decay n h δ)
      (splitAt n q γ) (cost n (chargePins n f p) (-95*x)) ≤
        cost n (chargePins n f p) (-90*x) := by
  have w := chargePins_nn n f p
  have t := mul_le_mul_of_nonneg_left (Rates.dense r.size lq hq r.delta r.dense) w
  have u := signed r.size hf r.above lq hq (by linarith only [r.side,hq]) r.base
  have e := pay r.size w (r.patterns h lq hq)
    (show x+-99*x ≤ -95*x by linarith only [r.pos]) (patternLoss_nn h) u
  have b := mono r.size w (show -100*x ≤ -95*x by linarith only [r.pos])
  have j := shift r.size w r.room (show x+-95*x ≤ -90*x by linarith only [r.pos])
  have g := nn n w (-95*x)
  change _ ≤ cost n (chargePins n f p) (-100*x) at t
  unfold pieceLoss
  linarith only [t,b,e,j,g]

lemma Regime.square_cost (f : ℕ) :
    2*chargePins n f p * (countShapes q * cost n (chargePins n f p) (-90*x)) ≤
      cost n (chargePins n f p) (-40*x)^2 := by
  have hn := r.size
  have w := chargePins_nn n f p
  have b := shift hn w r.shapes (show x+-90*x ≤ -89*x by linarith only [r.pos])
  have e := pay hn w (show (2:ℝ) ≤ (n:ℝ)^x by linarith only [r.room])
    (show x+-89*x ≤ -80*x by linarith only [r.pos]) (by norm_num) b
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have eq : cost n (chargePins n f p) (-40*x)^2 =
      chargePins n f p * cost n (chargePins n f p) (-80*x) := by
    rw [cost,cost,mul_pow,← rpow_mul_natCast hp.le,
      show (-40*x)*(↑(2:ℕ)) = -80*x by push_cast;ring]
    ring
  rw [eq,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left e w

theorem Regime.tests (hf : (n:ℝ)^(47/100:ℝ) ≤ f)
    (tail₁ : ν.Tail (Tuples n q) (threshold n q γ) (decay n q σ))
    (tail₂ : ∀ h, q ≤ h → h ≤ 2*q → ν.Tail (Tuples n h)
      (threshold n h (2/100)) (decay n h δ)) :
    CovarianceTests ν k p q f (cost n (chargePins n f p) (-40*x)) := by
  have hk := r.side
  refine ⟨min p (k-q),_,_,splitAt n q γ,_,_,
    min_le_left _ _,by omega,threshold_nn _ _ _,decay_nn _ _ _,split_pos r.size _ _,
    nn _ (chargePins_nn _ _ _) _,tail₁,r.spike_cost hf,?_,r.square_cost f⟩
  intro h hq hi
  exact ⟨min p (k-2*h),_,_,min_le_left _ _,by omega,threshold_nn _ _ _,
    tail₂ h hq hi,r.piece_cost hf hq hi⟩

end Rates
end Babai.Alt
end

noncomputable section -- Babai.ShapePrices
/-! Explicit uniform cost of all the equality patterns and list overhead. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

variable {r : ℝ}

lemma count_price (lh : h ≤ k) (kr : 8*(k:ℝ) ≤ r) (hr : 8 ≤ r) :
    countShapes h ≤ r^(2*k+1) := by
  have h' : (h:ℝ) ≤ k := by exact_mod_cast lh
  have a : 1 ≤ r := by linarith
  rw [countShapes,pow_succ']
  exact mul_le_mul (by linarith)
    ((pow_le_pow_left₀ (by positivity) (show 2*(h:ℝ) ≤ r by linarith) _).trans
      (pow_le_pow_right₀ a (show 2*h ≤ 2*k by omega)))
    (by positivity) (by linarith)

lemma pattern_price (lh : h ≤ k) (kr : 8*(k:ℝ) ≤ r) (hr : 8 ≤ r) :
    patternLoss h ≤ r^(4*k+2) := by
  have h' : (h:ℝ) ≤ k := by exact_mod_cast lh
  have a : 1 ≤ r := by linarith
  have hp : ((2*h).factorial:ℝ) ≤ r^(2*k) := by
    have e : ((2*h).factorial:ℝ) ≤ (2*(h:ℝ))^(2*h) := by exact_mod_cast Nat.factorial_le_pow _
    exact e.trans ((pow_le_pow_left₀ (by positivity) (by linarith : 2*(h:ℝ) ≤ r) _).trans
      (pow_le_pow_right₀ a (show 2*h ≤ 2*k by omega)))
  have b : ((2*h).factorial:ℝ)+1 ≤ r^(2*k+1) := by
    rw [pow_succ']
    exact (add_le_add hp (one_le_pow₀ a)).trans
      (by rw [← two_mul];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [show 4*k+2 = (2*k+1)+(2*k+1) by omega,pow_add]
  exact mul_le_mul (count_price lh kr hr) b (by positivity) (by positivity)

lemma master_price (hn : 1 ≤ n) (hi : k ≤ 5*q) (he : 0 ≤ η)
    (h : 8*(k:ℝ) ≤ (n:ℝ)^(η/40)) (hk : 1 ≤ k) :
    (8*(k:ℝ))^(4*k+2) ≤ (n:ℝ)^(η*q) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  rw [← rpow_mul_natCast hp.le]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  have e : (4:ℝ)*k+2 ≤ 40*q := by exact_mod_cast (show 4*k+2 ≤ 40*q by omega)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left e he]

lemma room_price (hk : 1 ≤ k) :
    64 ≤ (8*(k:ℝ))^(4*k+2) := by
  have t : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  calc
    (64:ℝ) = 8^2 := by norm_num
    _ ≤ (8*(k:ℝ))^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

lemma list_price (pk : p ≤ k) (hk : 1 ≤ k) :
    4*8^p ≤ (8*(k:ℝ))^(4*k+2) := by
  have t : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  refine le_trans ?_ (pow_le_pow_right₀ (a:=8*(k:ℝ)) (by linarith)
    (show p+1 ≤ 4*k+2 by omega))
  rw [pow_succ']
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    (by positivity) (by positivity)

theorem regime (hn : 1 ≤ n) (hk : 1 ≤ k) (lo : 4*q ≤ k)
    (hi : k ≤ 5*q) (hp : (p:ℝ)+q ≤ k+η*q) (he : 0 ≤ η)
    (h : 8*(k:ℝ) ≤ (n:ℝ)^(η/40))
    (base : 100*η ≤ 35/100) (spike : 100*η ≤ γ) (dense : 100*η ≤ δ-4*γ)
    (sparse : 100*η ≤ σ) : Regime n k p q (η*q) γ δ σ := by
  have u := master_price hn hi he h hk
  have hr : 8 ≤ 8*(k:ℝ) := by linarith [show (1:ℝ) ≤ k from Nat.one_le_cast.mpr hk]
  have q0 : 0 ≤ (q:ℝ) := by positivity
  refine ⟨hn,lo,hp,by positivity,(room_price hk).trans u,?_,?_,?_,?_,by linarith,?_,?_⟩
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right base q0
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right spike q0
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right dense q0
  · rw [← mul_assoc];exact mul_le_mul_of_nonneg_right sparse q0
  · exact (count_price (show q ≤ k by omega) le_rfl hr).trans
      ((pow_le_pow_right₀ (by linarith) (show 2*k+1 ≤ 4*k+2 by omega)).trans u)
  intro b _ hb
  exact (pattern_price (show b ≤ k by omega) le_rfl hr).trans u

end Rates
end Babai.Alt
end

noncomputable section -- Babai.TwoTails
/-! A finite, fully quantified form of the conditional covariance estimate.
The small loss parameter is η and the unnormalised rate is n^(-40ηq). -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

structure Tails (ν : Law C) (q : ℕ) (γ δ σ : ℝ) : Prop where
  sparse : ν.Tail (Tuples n q) (threshold n q γ) (decay n q σ)
  dense : ∀ h, q ≤ h → h ≤ 2*q →
    ν.Tail (Tuples n h) (threshold n h (2/100)) (decay n h δ)

structure Setup (n k q : ℕ) (η γ δ σ : ℝ) : Prop where
  hk : k+2 ≤ n
  large : 2*k ≤ n
  pos : 1 ≤ k
  lo : 4*q ≤ k
  hi : k ≤ 5*q
  ep : 0 < η
  room : 8*(k:ℝ) ≤ (n:ℝ)^(η/40)
  base : 100*η ≤ 35/100
  spike : 100*η ≤ γ
  dense : 100*η ≤ δ-4*γ
  sparse : 100*η ≤ σ

variable (cfg : Setup n k q η γ δ σ) {P : Tuples n p}

include cfg

lemma Setup.one : 1 ≤ n := by linarith [cfg.hk]

lemma Setup.excess (pk : p ≤ k) : 4*8^p ≤ (n:ℝ)^(η*q) :=
  (list_price pk cfg.pos).trans (master_price cfg.one cfg.hi cfg.ep.le cfg.room cfg.pos)

lemma Setup.local (hp : (p:ℝ)+q ≤ k+η*q) : Regime n k p q (η*q) γ δ σ :=
  regime cfg.one cfg.pos cfg.lo cfg.hi hp cfg.ep.le cfg.room
    cfg.base cfg.spike cfg.dense cfg.sparse

theorem conditional_covariance (pk : p ≤ k) (hp : (p:ℝ)+q ≤ k+η*q)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (off : Avoids P u) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (hc : C.Nonempty) (tails : Tails (Law.uniform hc) q γ δ σ) :
    Cost μ (pin P F) C (shifted u)
      (cost n (chargePins n F.card p) (-40*(η*q)) * energy u) :=
  covariance cfg.hk cfg.large pk cfg.pos hm hu off F hc
    (nn _ (chargePins_nn _ _ _) _) ((cfg.local hp).tests hf tails.sparse tails.dense)

lemma layer_price (pk : p ≤ k) (f : ℕ) {s l : ℝ}
    (hs : s ≤ (n:ℝ)^(-40*(η*q))) (hl : l ≤ (n:ℝ)^(η*q)) :
    s * (2*chargePins n f p) + l*cost n (chargePins n f p) (-40*(η*q)) ≤
      cost n (chargePins n f p) (-(η*q)) * rate n k η := by
  have hn : 1 ≤ n := cfg.one
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have high : 2 ≤ (n:ℝ)^(η*q) := by
    have b := cfg.excess pk
    linarith only [b,one_le_pow₀ (show (1:ℝ) ≤ 8 by norm_num) (n:=p)]
  have w := chargePins_nn n f p
  have e := shift hn w high (show η*q+-40*(η*q) ≤ -39*(η*q) by linarith)
  have y := shift hn w hl (show η*q+-40*(η*q) ≤ -39*(η*q) by linarith)
  have z := shift hn w high (show η*q+-39*(η*q) ≤ -(η*q) + -(η*k) by
    have t : (k:ℝ) ≤ 5*q := by exact_mod_cast cfg.hi
    linarith only [mul_le_mul_of_nonneg_left t cfg.ep.le,
      mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have first : s * (2*chargePins n f p) ≤ cost n (chargePins n f p) (-39*(η*q)) := by
    refine le_trans ?_ e
    rw [mul_comm s,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs w) (by norm_num)
  have b := (add_le_add first y).trans (show _ ≤ cost n _ _ by
    rw [← two_mul];exact z)
  refine b.trans_eq ?_
  rw [cost,cost,rate,Real.rpow_add hp,← mul_assoc,Real.rpow_neg hp.le (η*k)]

end Rates
end Babai.Alt
end
