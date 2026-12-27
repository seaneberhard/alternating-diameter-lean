import EdgeMain
import SoftBase
import Reduction.ReadPlainTail

/-! The harmonic square and large-pinning tail estimates for error 1/n^k.
Adapted from Faster.PairSaving, Reduction.ReadPlainTail, Faster.TailSaving
and the mass estimate in Reduction.Patterns. The signed tensor has at
most k distinct arguments, so its absolute mass costs at most n^k. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Plain
open Classical

variable {n p q h k : ℕ} {B : Finset (A n)} {μ : Law B}
  {u : Tuples n q → ℝ} {s : Shape q h}

private lemma soft_pair_mass {b : ℕ} (hn : 1 ≤ n) (hb : b ≤ k)
    {g : Tuples n b → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    softError n k * (∑ z, |g z|) ≤ 1 := by
  unfold softError
  rw [inv_mul_le_iff₀ (by positivity),mul_one]
  refine (sum_le_sum (fun z _ => hg z)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,slots_card]
  exact (slots_le n b).trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) hb)

private lemma soft_pair_signed (hs : Full s) (hu : Harmonic u) (norm : energy u ≤ 1) :
    |∑ z, tensor s u z| ≤ (h.factorial : ℝ) := by
  let a (j : Bool) (l : Fin q) := if j then s.1 l else s.2 l
  have cov : Incidence.covers a := by
    intro i
    rcases hs i with ⟨l,e⟩ | ⟨l,e⟩
    · exact ⟨true,(Incidence.mem_letters _ _ _).mpr ⟨l,e⟩⟩
    · exact ⟨false,(Incidence.mem_letters _ _ _).mpr ⟨l,e⟩⟩
  have e (z : Tuples n h) : tensor s u z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using Incidence.signed a hu norm cov

private lemma soft_pair_entry (hk : k+2 ≤ n) (large : 2*k ≤ n) (hp : p+h ≤ k) (hh : h ≤ 2*q)
    (hm : μ.Mixes (Tuples n k) (softError n k)) {P : Tuples n p}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (z : Tuples n h) :
    |μ.mean (fun v => bit (pin P F v) * tensor s u (v • z))| ≤
      chargePins n F.card p * (((2*q).factorial:ℝ) + 1) * (slots n h)⁻¹ := by
  have nn : 0 ≤ softError n k := by unfold softError; positivity
  refine (pin_forward (marginal hm hk hp) nn F z (off.tensor hs)).trans ?_
  apply pay_slots (by omega) (by omega) _ (by positivity)
  exact add_le_add ((soft_pair_signed hs hu norm).trans (Nat.cast_le.mpr (Nat.factorial_le hh)))
    (soft_pair_mass (by omega) (by omega) (tensor_unit norm s))

/-- A harmonic second moment retaining the full cost of every pin. -/
theorem pair_soft (hk : k+2 ≤ n) (large : 2*k ≤ n) (hp : p+2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (P : Tuples n p) (F : Finset (Fin n))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) (w : A n) :
    μ.mean (fun v => bit (pin P F v) * pairing (Overlap.moved u v) (Overlap.moved u w) ^ 2) ≤
      patternLoss q * chargePins n F.card p * (slots n q)⁻¹ := by
  let g := Overlap.moved u w
  have gn : energy g ≤ 1 := (energy_action u w).trans_le norm
  rw [weighted_square]
  let K (x : Tuples n q × Tuples n q) :=
    μ.mean fun v => bit (pin P F v) * squareVec (Overlap.moved u v) x
  let c := chargePins n F.card p * (((2*q).factorial:ℝ)+1)
  have nn : 0 ≤ c := mul_nonneg (chargePins_nn _ _ _) (by positivity)
  have hn := slots_pos (show q ≤ n by omega)
  refine (pairing_abs K (squareVec g)).trans ?_
  have e : patternLoss q * chargePins n F.card p * (slots n q)⁻¹ =
      countShapes q * (c * (slots n q)⁻¹) := by
    unfold patternLoss c
    ring
  rw [e]
  refine shape_sum _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity) ?_
  intro b _ hb t ht
  have slot := slots_pos (show b ≤ n by omega)
  have ent (z : Tuples n b) : |K (pairAt t z)| ≤ c * (slots n b)⁻¹ :=
    soft_pair_entry hk large (by omega) hb hm hu norm off F ht z
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ent z)
    (abs_nonneg (squareVec g (pairAt t z)))).trans ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ nn
  exact (inv_mul_le_iff₀ slot).mpr ((pair_energy (by omega) t g).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) gn) slot.le))

end Babai.Alt.Reading.Plain
end

noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Direct

variable {n k p q : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
    {u : Tuples n q → ℝ}

private lemma soft_event_mass {T : Finset (A n)} (ρ : Law T) (E : A n → Prop) :
    ρ.prob E = ∑ v, ρ.weight v * bit (E v) := by
  rw [Law.prob, ρ.weighted]
  exact sum_subset (subset_univ T) (fun v _ hv => by rw [ρ.weight_off hv, zero_mul])

/-- The exact law pays once and the approximate law pays at most twice.
Neither harmonicity nor a restriction on the suffix length is needed. -/
private theorem soft_tail_test (hk : k+2 ≤ n) (hn : 2*k ≤ n) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (hv : ν.Mixes (Tuples n k) 0)
    (P : Tuples n p) (D : Fin p → Finset (Fin n)) (G : Finset (Fin n))
    (sub : ∀ i, D i ⊆ G) (bound : G.card ≤ p)
    (I : Finset (Fin p)) (room : I.card ≤ k)
    (norm : energy u ≤ 1) (w : A n) :
    (∑ v, if I ⊆ meets P D v then |diff μ ν v * dot4 u v w| else 0) ≤
      3 * ((p:ℝ)/n)^I.card := by
  let Q := (idx I).trans P
  let E := pin Q G
  have event (v : A n) (h : I ⊆ meets P D v) : E v := by
    intro i
    have hi : idx I i ∈ I := (I.equivFin.symm i).property
    exact sub _ (mem_filter.mp (h hi)).2
  have draws : slots G.card I.card / slots n I.card ≤ ((p:ℝ)/n)^I.card := by
    refine (Plain.ordered_fraction (show G.card ≤ n by simpa using G.card_le_univ)
      I.card (room.trans ((Nat.le_mul_of_pos_left k (by decide : 0 < 2)).trans hn))).trans ?_
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)) _
  have cost {T : Finset (A n)} {ρ : Law T} {ε : ℝ}
      (mix : ρ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) :
      ρ.prob E ≤ (1+ε) * ((p:ℝ)/n)^I.card := by
    refine (pin_cost Q G (marginal mix hk room)).2.trans ?_
    rw [mul_left_comm, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left draws (by positivity)
  have err : softError n k ≤ 1 :=
    (soft_lt pos (by omega : 2 ≤ n)).le
  refine le_trans (b := μ.prob E + ν.prob E) ?_ ?_
  · rw [soft_event_mass, soft_event_mass, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases h : I ⊆ meets P D v
    · rw [ite_eq_left h, bit_yes (event v h), mul_one, mul_one, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (dot4_bound norm v w)).trans ?_
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)])
    rw [ite_eq_right h]
    exact add_nonneg (mul_nonneg (μ.weight_nonneg v) (bit_pos _))
      (mul_nonneg (ν.weight_nonneg v) (bit_pos _))
  · refine (add_le_add (cost hm (by unfold softError; positivity)) (cost hv le_rfl)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [err])
      (by positivity)

private lemma soft_tail_full (ρ : Law B) (f : A n → ℝ) :
    ρ.mean f = ∑ v, ρ.weight v * f v := by
  rw [ρ.weighted]
  exact sum_subset (subset_univ B) fun v _ hv => by rw [ρ.weight_off hv, zero_mul]

private lemma soft_tail_square (hk : k+2 ≤ n) (large : 2*k ≤ n)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (hv : ν.Mixes (Tuples n k) 0)
    (P : Tuples n p) (D : Fin p → Finset (Fin n)) (G : Finset (Fin n))
    (sub : ∀ i, D i ⊆ G) (I : Finset (Fin p)) (room : I.card+2*q ≤ k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) (w : A n) :
    (∑ v, if I ⊆ meets P D v then |diff μ ν v * dot4 u v w| else 0) ≤
      2 * (patternLoss q * chargePins n G.card I.card * (slots n q)⁻¹) := by
  let Q := face (idx I) P
  let Z (v : A n) := pairing (Overlap.moved u v) (Overlap.moved u w)
  let L (v : A n) := bit (pin Q G v) * Z v ^ 2
  have event (v : A n) (h : I ⊆ meets P D v) : pin Q G v := by
    intro i
    have hi : idx I i ∈ I := (I.equivFin.symm i).property
    exact sub _ (mem_filter.mp (h hi)).2
  have dot (v : A n) : |dot4 u v w| ≤ Z v ^ 2 := by
    have h (x : A n) : energy (Overlap.moved u x) ≤ 1 := (energy_action u x).trans_le norm
    have b : Z v ^ 2 ≤ 1 :=
      (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (h v)).trans (h w))
    rw [dot4, vec, vec, square_pair, square_pair, abs_of_nonneg (sq_nonneg _)]
    change (Z v ^ 2)^2 ≤ _
    rw [sq (Z v ^ 2)]
    exact mul_le_of_le_one_right (sq_nonneg _) b
  have cost {T : Finset (A n)} {ρ : Law T} (mix : ρ.Mixes (Tuples n k) (softError n k)) :
      ρ.mean L ≤ patternLoss q * chargePins n G.card I.card * (slots n q)⁻¹ :=
    Plain.pair_soft hk large room mix Q G hu norm (off.fewer (idx I)) w
  refine le_trans (b := μ.mean L + ν.mean L) ?_ ?_
  · rw [soft_tail_full, soft_tail_full, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases h : I ⊆ meets P D v
    · rw [ite_eq_left h, abs_mul, ← add_mul]
      have d : |diff μ ν v| ≤ μ.weight v + ν.weight v :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)])
      have e : L v = Z v ^ 2 := by unfold L; rw [bit_yes (event v h),one_mul]
      rw [e]
      exact mul_le_mul d (dot v) (abs_nonneg _)
        (add_nonneg (μ.weight_nonneg _) (ν.weight_nonneg _))
    rw [ite_eq_right h]
    have pos : 0 ≤ L v := mul_nonneg (bit_pos _) (sq_nonneg _)
    exact add_nonneg (mul_nonneg (μ.weight_nonneg _) pos) (mul_nonneg (ν.weight_nonneg _) pos)
  rw [two_mul]
  exact add_le_add (cost hm) (cost (hv.weaken (by unfold softError; positivity)))

private lemma soft_tail_two (hn : Diameter250.Room n) :
    2 ≤ (n:ℝ)^(1/20000:ℝ) := by
  have h : 2 ≤ log (n:ℝ) := by linarith only [hn.L]
  have a : 2 ≤ log (n:ℝ)^10 :=
    (by norm_num : (2:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) h 10)
  exact (a.trans (Diameter250.Room.spare hn)).trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

private lemma soft_tail_scale (hn : Diameter250.Room n)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) :
    2*(k:ℝ) ≤ (n:ℝ)^(41/20000:ℝ) := by
  refine (mul_le_mul (soft_tail_two hn) small (by positivity) (by positivity)).trans ?_
  rw [← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

private lemma soft_tail_pattern (hn : Diameter250.Room n) (hk : 10000 ≤ k)
    (large : 2*k ≤ n) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hq : q = (146*k+999)/1000) :
    patternLoss q * (slots n q)⁻¹ ≤ (n:ℝ)^(-(99/100:ℝ)*q) := by
  have np := hn.pos
  have qmin : 1460 ≤ (q:ℝ) := by exact_mod_cast (show 1460 ≤ q by omega)
  have scale : 8*(q:ℝ) ≤ (n:ℝ)^(41/20000:ℝ) :=
    le_trans (by exact_mod_cast (show 8*q ≤ 2*k by omega)) (soft_tail_scale hn small)
  have shape := Rates.pattern_price (h:=q) (k:=q) le_rfl scale
    (by linarith only [qmin,scale])
  have slot : (slots n q)⁻¹ ≤ ((n:ℝ)^((1/20000:ℝ)-1))^q := by
    refine (inv_anti₀ (by positivity) (slots_pow (by omega : 2*q ≤ n))).trans ?_
    rw [← inv_pow,inv_div,rpow_sub np,rpow_one]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (soft_tail_two hn)
      (by positivity)) _
  refine (mul_le_mul shape slot (by unfold slots; positivity) (by positivity)).trans ?_
  rw [← rpow_mul_natCast np.le, ← rpow_mul_natCast np.le, ← rpow_add np]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  push_cast
  linarith only [qmin]

private lemma soft_tail_ratio (hn : Diameter250.Room n)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    {a : ℕ} (ha : a ≤ k) {f : ℝ} (many : (n:ℝ)^(499/1000:ℝ) ≤ f) :
    2*(a:ℝ)/f ≤ (n:ℝ)^(-(496/1000:ℝ)) := by
  have fp := (rpow_pos_of_pos hn.pos _).trans_le many
  have base := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr ha)
    (by norm_num : (0:ℝ) ≤ 2)).trans (soft_tail_scale hn small)
  refine (div_le_div_of_nonneg_right base fp.le).trans
    ((div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos hn.pos _) many).trans ?_)
  rw [← rpow_sub hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

/-- Each summand includes the cost of all the prescribed positions. -/
theorem tail_soft (hn : Diameter250.Room n) (hk : 10000 ≤ k) (large : 2*k ≤ n)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hq : q = (146*k+999)/1000)
    (hp : p ≤ k)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (P : Tuples n p) (D : Fin p → Finset (Fin n)) (G : Finset (Fin n))
    (sub : ∀ i, D i ⊆ G) (bound : G.card ≤ p) (I : Finset (Fin p))
    (high : k-4*q < I.card)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) (w : A n) :
    ((n:ℝ)/F.card)^I.card *
      (∑ v, if I ⊆ meets P D v then |diff μ ν v * dot4 u v w| else 0) ≤
      3 * (n:ℝ)^(-(350/1000:ℝ)*k) := by
  have np := hn.pos
  have nk : k+2 ≤ n := by omega
  have qhi : 10000*(q:ℝ) ≤ 1461*(k:ℝ) := by
    exact_mod_cast (show 10000*q ≤ 1461*k by omega)
  have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  by_cases room : I.card+2*q ≤ k
  · have estimate := soft_tail_square nk large hm hv P D G sub I room hu norm off w
    refine (mul_le_mul_of_nonneg_left estimate (by positivity :
      0 ≤ ((n:ℝ)/F.card)^I.card)).trans ?_
    have eq : ((n:ℝ)/F.card)^I.card * chargePins n G.card I.card =
        (2*(G.card:ℝ)/F.card)^I.card := by
      rw [chargePins, ← mul_pow,mul_comm ((n:ℝ)/F.card),div_mul_div_cancel₀ np.ne']
    have gain : (2*(G.card:ℝ)/F.card)^I.card * (patternLoss q * (slots n q)⁻¹) ≤
        (n:ℝ)^(-(350/1000:ℝ)*k) := by
      have s : (k:ℝ) ≤ (I.card:ℝ)+4*q := by
        exact_mod_cast (show k ≤ I.card+4*q by omega)
      have qlo : 146*(k:ℝ) ≤ 1000*(q:ℝ) := by
        exact_mod_cast (show 146*k ≤ 1000*q by omega)
      refine (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (soft_tail_ratio hn small (bound.trans hp) many) I.card)
        (soft_tail_pattern hn hk large small hq)
        (mul_nonneg (patternLoss_nn _) (by unfold slots; positivity)) (by positivity)).trans ?_
      rw [← rpow_mul_natCast np.le, ← rpow_add np]
      apply rpow_le_rpow_of_exponent_le hn.one.le
      linarith only [s,qhi,qlo,kp]
    rw [← eq] at gain
    calc
      _ = 2 * ((((n:ℝ)/F.card)^I.card * chargePins n G.card I.card) *
          (patternLoss q * (slots n q)⁻¹)) := by ring
      _ ≤ 2 * (n:ℝ)^(-(350/1000:ℝ)*k) := mul_le_mul_of_nonneg_left gain (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have len := (card_finset_fin_le I).trans hp
  have estimate := soft_tail_test nk large (by omega) hm hv P D G sub bound I len norm w
  refine (mul_le_mul_of_nonneg_left estimate (by positivity :
    0 ≤ ((n:ℝ)/F.card)^I.card)).trans ?_
  have base : (p:ℝ)/F.card ≤ (n:ℝ)^(-(496/1000:ℝ)) := by
    refine le_trans ?_ (soft_tail_ratio hn small hp many)
    exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) p])
      (by positivity)
  rw [mul_left_comm, ← mul_pow, mul_comm ((n:ℝ)/F.card), div_mul_div_cancel₀ np.ne']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (pow_le_pow_left₀ (by positivity) base I.card).trans ?_
  rw [← rpow_mul_natCast np.le]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  have s : (k:ℝ) ≤ (I.card:ℝ)+2*q := by
    exact_mod_cast (show k ≤ I.card+2*q by omega)
  linarith only [s,qhi,kp]

end Babai.Alt.Reading
end
