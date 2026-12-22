import Reduction.Terminal

/-! Both directions of the nested comparison use half the opening degree. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Classical Nest Cube Finish

variable {n k t q ℓ : ℕ} {δ ε E : ℝ} {B C : Finset (A n)} {μ : Law B}
  {F : Finset (Fin n) → Sym n → ℝ} {U : Finset (Fin n)}

structure Smoothing (n k t q ℓ : ℕ) : Prop where
  range : Nest.Range n k t q (k/2)
  degree : k/2 + 4*ℓ ≤ k
  pos : 1 ≤ ℓ
  size : 5*(t+1) ≤ 4*n
  rate : Nest.rate n k t q (k/2) ≤ ((n:ℝ)^(100*ℓ+3))⁻¹

private lemma smooth_floor (hn : Large n) (he' : ε ≤ 1) (hp : 0 < E) :
    Sizes n (Finish.cut n ε E) (Finish.cut n (ε/2) E) ε E := by
  have both (v : ℝ) (hv : v ≤ 1) :
      (1-v)*E-log (n:ℝ) ≤ Finish.cut n v E*log (n:ℝ) ∧
      Finish.cut n v E*log (n:ℝ) ≤ (1-v)*E := by
    unfold Finish.cut
    constructor
    · linarith only [(div_lt_iff₀ hn.plus).mp (Nat.lt_floor_add_one ((1-v)*E/log (n:ℝ)))]
    exact (le_div_iff₀ hn.plus).mp (Nat.floor_le
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hv) hp.le) hn.plus.le))
  exact ⟨(both ε he').1,(both ε he').2,(both (ε/2) (by linarith only [he'])).1,(both (ε/2) (by linarith only [he'])).2⟩

lemma smoothing_slack (hn : Large n) (he : 0 < ε) (hs : 4*ε ≤ δ)
    (depth : 10000 ≤ ε^2*log (n:ℝ)) (lo : (n:ℝ)^δ ≤ E) :
    100*log (n:ℝ) ≤ ε^2*E := by
  have l := hn.plus
  have u : (ε*log (n:ℝ))^4 ≤ E := by
    refine le_trans ?_ lo
    rw [rpow_def_of_pos hn.pos]
    refine (pow_le_pow_left₀ (by positivity)
      (show ε*log (n:ℝ) ≤ exp (ε*log (n:ℝ)) by
        linarith only [add_one_le_exp (ε*log (n:ℝ))]) 4).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hs l.le]
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) depth 3
  linarith only [mul_le_mul_of_nonneg_right a l.le,
    mul_le_mul_of_nonneg_left u (sq_nonneg ε),l]

private lemma half_degree (hn : Large n) :
    log (n:ℝ)^3 ≤ (↑(start n/2 : ℕ) : ℝ) := by
  have a : (start n:ℝ) ≤ 2*↑(start n/2 : ℕ) + 1 := by
    exact_mod_cast (show start n ≤ 2*(start n/2)+1 by omega)
  have b : 1 ≤ log (n:ℝ)^3 := one_le_pow₀ (by linarith only [hn.L])
  have c : log (n:ℝ)^4 ≤ (start n:ℝ) := Nat.le_ceil _
  linarith only [a,b,c,mul_le_mul_of_nonneg_right hn.L (zero_le_one.trans b)]

private lemma smooth_power (hn : Large n) (he : 0 < ε) (scale : 10000 ≤ ε*log (n:ℝ))
    (len : (ℓ:ℝ) ≤ log (n:ℝ)) (ratio : (t:ℝ)/q ≤ 1-ε/4) :
    ((t:ℝ)/q)^(start n/2) ≤ ((n:ℝ)^(2*(100*ℓ+4+5)))⁻¹ := by
  have a : (t:ℝ)/q ≤ exp (-(ε/4)) :=
    ratio.trans (by linarith only [add_one_le_exp (-(ε/4))])
  refine (pow_le_pow_left₀ (by positivity) a _).trans ?_
  rw [← exp_nat_mul,← Real.log_le_log_iff (by positivity)
    (inv_pos.mpr (pow_pos hn.pos _)),log_exp,log_inv,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (half_degree hn) he.le,
    mul_le_mul_of_nonneg_right scale (sq_nonneg (log (n:ℝ))),
    mul_le_mul_of_nonneg_right len hn.plus.le,
    mul_le_mul_of_nonneg_right hn.L hn.plus.le,hn.plus]

theorem smoothing_of_sizes (hn : Large n) (he : 0 < ε) (he' : ε ≤ 1/2)
    (scale : 10000 ≤ ε*log (n:ℝ)) (hp : 0 < E)
    (slack : 100*log (n:ℝ) ≤ ε*E) (cap : E ≤ 76/100*n*log (n:ℝ))
    (sizes : Sizes n t q ε E) (hl : 1 ≤ ℓ) (len : (ℓ:ℝ) ≤ log (n:ℝ)) :
    (t:ℝ)/q ≤ 1-ε/4 ∧ Smoothing n (start n) t q ℓ := by
  have pos : 0 < t := by
    apply Nat.cast_pos (α:=ℝ) |>.mp
    refine pos_of_mul_pos_left ?_ hn.plus.le
    linarith only [sizes.lo,slack,hn.plus,mul_le_mul_of_nonneg_right he' hp.le]
  have tq : t < q := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ hn.plus.le
    linarith only [sizes.hi,sizes.big,slack,hn.plus]
  have top : q*log (n:ℝ) < E := by linarith only [sizes.top,mul_pos he hp]
  have bound : (q:ℝ) ≤ 76/100*n :=
    le_of_mul_le_mul_right (top.le.trans cap) hn.plus
  have hq : q < n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [bound,hn.pos]
  have size : 5*(t+1) ≤ 4*n := by
    have b : 100*(q:ℝ) ≤ 76*n := by linarith only [bound]
    have c : 100*q ≤ 76*n := by exact_mod_cast b
    omega
  have ratio : (t:ℝ)/q ≤ 1-ε/4 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (pos.trans tq))]
    apply le_of_mul_le_mul_right _ hn.plus
    linarith only [sizes.hi,sizes.big,slack,hn.plus,mul_le_mul_of_nonneg_left top.le he.le]
  have room : 110*ℓ+10 ≤ start n/2 := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine le_trans ?_ (half_degree hn)
    push_cast
    have sq : 10000*log (n:ℝ) ≤ log (n:ℝ)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hn.L hn.plus.le]
    linarith only [sq,len,hn.L,mul_le_mul_of_nonneg_right hn.L (sq_nonneg (log (n:ℝ)))]
  have n0 := hn.size
  refine ⟨ratio,⟨by omega,hn.room le_rfl,pos,tq,hq,by omega⟩,by omega,hl,size,?_⟩
  have z := Nest.rate_bound (k:=start n) (d:=start n/2) (n:=n) (m:=100*ℓ+4) (by omega) (by omega)
    (smooth_power hn he scale len ratio)
  refine z.trans ?_
  rw [show 100*ℓ+4 = 100*ℓ+3+1 by omega,pow_succ _ (100*ℓ+3)]
  have np := hn.pos
  field_simp
  linarith only [show (10000:ℝ) ≤ n by exact_mod_cast hn.size]

/-- Exact floors, with ε allowed to depend on δ and the number of words. -/
theorem eventual_smoothing (he : 0 < ε) (hs : 4*ε ≤ δ) (hd : δ ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ E : ℝ, (n:ℝ)^δ ≤ E → E ≤ 76/100*n*log (n:ℝ) →
      100*log (n:ℝ) ≤ ε^2*E ∧
      Sizes n (Finish.cut n ε E) (Finish.cut n (ε/2) E) ε E ∧
      ((Finish.cut n ε E:ℝ)/Finish.cut n (ε/2) E ≤ 1-ε/4) ∧
      Smoothing n (start n) (Finish.cut n ε E) (Finish.cut n (ε/2) E) ⌈δ*log (n:ℝ)/100⌉₊ := by
  obtain ⟨a,ha⟩ := eventually_large
  refine ⟨max a ⌈exp (10000/ε^2)⌉₊,fun n hn E lo cap => ?_⟩
  obtain ⟨h,g⟩ := max_le_iff.mp hn
  have b := ha n h
  have depth : 10000 ≤ ε^2*log (n:ℝ) := by
    rw [mul_comm,← div_le_iff₀ (pow_pos he 2),Real.le_log_iff_exp_le b.pos]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr g)
  have sq : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right he.le (by linarith only [hs,hd])
  have scale := depth.trans (mul_le_mul_of_nonneg_right sq b.plus.le)
  have hp := (rpow_pos_of_pos b.pos δ).trans_le lo
  have slack := smoothing_slack b he hs depth lo
  have sz := smooth_floor (ε:=ε) b (by linarith) hp
  have e : 0 < δ*log (n:ℝ)/100 := by
    have d : 0 < δ := by linarith
    have l := b.plus
    positivity
  refine ⟨slack,sz,smoothing_of_sizes (ℓ:=⌈δ*log (n:ℝ)/100⌉₊) b he (by linarith only [hs,hd]) scale hp
    (slack.trans (mul_le_mul_of_nonneg_right sq hp.le)) cap sz (Nat.ceil_pos.mpr e) ?_⟩
  linarith only [Nat.ceil_lt_add_one e.le,b.L,mul_le_mul_of_nonneg_right hd b.plus.le]

namespace Smoothing
variable (a : Smoothing n k t q ℓ)
include a

private lemma mean_square {D : Finset (Finset (Fin n))} (hD : D.Nonempty)
    (pieces : Finset (Fin n) → Finset (Finset (Fin n)))
    (size : ∀ I v, |F I v| ≤ (n:ℝ))
    (est : avg D (fun T => |avg (pieces T) (discrepancy μ F)|) ≤ Nest.rate n k t q (k/2)) :
    avg D (fun T => (avg (pieces T) (discrepancy μ F))^2) < ((n:ℝ)^(100*ℓ))⁻¹ := by
  let f T := avg (pieces T) (discrepancy μ F)
  have bound (T : Finset (Fin n)) : |f T| ≤ 2*n := by
    by_cases p : (pieces T).Nonempty
    · let v := Law.uniform p
      exact abs_le.mpr
        ⟨v.lower (discrepancy μ F) (-(2*(n:ℝ))) (fun I _ => (abs_le.mp (magnitude μ size I)).1),
         v.cap (discrepancy μ F) (2*(n:ℝ)) (fun I _ => (abs_le.mp (magnitude μ size I)).2)⟩
    · have emp := not_nonempty_iff_eq_empty.mp p
      simp [f,emp,Cube.avg]
  let ν := Law.uniform hD
  have h : 16 ≤ (n:ℝ) := by exact_mod_cast a.range.large
  have np : 0 < (n:ℝ) := by linarith only [h]
  have c : ν.mean (fun T => |f T|) ≤ ((n:ℝ)^(100*ℓ+3))⁻¹ := est.trans a.rate
  calc
    _ ≤ ν.mean (fun T => (2*(n:ℝ))*|f T|) := by
      change ν.mean (fun T => (f T)^2) ≤ _
      apply ν.mono
      intro T _
      simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_right (bound T) (abs_nonneg (f T))
    _ ≤ (2*(n:ℝ))*((n:ℝ)^(100*ℓ+3))⁻¹ := by
      rw [ν.scale]
      exact mul_le_mul_of_nonneg_left c (by positivity)
    _ < _ := by
      rw [pow_add]
      field_simp
      linarith only [h,sq_nonneg ((n:ℝ)-2)]

/-- A training set sampled inside a uniform q-set. -/
theorem smaller (law : μ.Mixes (Tuples n k) (precision n k))
    (hu : U.card ≤ 4*ℓ) (qry : ∀ I, Queries U (F I))
    (size : ∀ I v, |F I v| ≤ (n:ℝ)) :
    avg (layer (Fin n) q) (fun T =>
      (avg (powersetCard t T) (discrepancy μ F))^2) < ((n:ℝ)^(100*ℓ))⁻¹ :=
  a.mean_square (μ:=μ) (layer_ready a.range.bn.le) (powersetCard t) size
    (Nest.smaller a.range law (U:=U) (by have := a.degree; omega) qry size)

/-- A fixing set sampled above a uniform t-set. -/
theorem larger (law : μ.Mixes (Tuples n k) (precision n k))
    (hu : U.card ≤ 4*ℓ) (qry : ∀ I, Queries U (F I))
    (size : ∀ I v, |F I v| ≤ (n:ℝ)) :
    avg (layer (Fin n) t) (fun T =>
      (avg (above q T) (discrepancy μ F))^2) < ((n:ℝ)^(100*ℓ))⁻¹ :=
  a.mean_square (μ:=μ) (layer_ready (a.range.ab.trans a.range.bn).le) (above q) size
    (Nest.larger a.range law (U:=U) (by have := a.degree; omega) qry size)

private lemma pair_cost :
    (n:ℝ)^2 * Nest.rate n k t q (k/2) ≤ 1/2*(n:ℝ)⁻¹ := by
  have h : 16 ≤ (n:ℝ) := by exact_mod_cast a.range.large
  have np : 0 < (n:ℝ) := by linarith only [h]
  have r : Nest.rate n k t q (k/2) ≤ ((n:ℝ)^4)⁻¹ :=
    a.rate.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith only [h]) (by have := a.pos; omega)))
  refine (mul_le_mul_of_nonneg_left r (sq_nonneg _)).trans ?_
  field_simp
  linarith only [h]

/-- A common training support works for all true and false trials at once. -/
theorem choose_accurate (law : μ.Mixes (Tuples n k) (precision n k))
    (trial : Fin n → Fin n → Finset (Fin n) → Sym n → ℝ)
    (qry : ∀ x z D, Queries {x,z} (trial x z D))
    (size : ∀ x z D v, |trial x z D v| ≤ (n:ℝ)) :
    ∃ T : Finset (Fin n), T.card = q ∧ ∀ x z,
      |avg (powersetCard t T) (discrepancy μ (trial x z))| ≤ (n:ℝ)⁻¹ := by
  let ρ := Law.uniform (layer_ready a.range.bn.le)
  let f (p : Fin n × Fin n) (T : Finset (Fin n)) :=
    avg (powersetCard t T) (discrepancy μ (trial p.1 p.2))
  have g (p : Fin n × Fin n) (_ : p ∈ univ) :
      ρ.mean (fun T => |f p T|) ≤ Nest.rate n k t q (k/2) := by
    have b := card_insert_le p.1 {p.2}
    rw [card_singleton] at b
    have d := a.degree
    have l := a.pos
    exact Nest.smaller a.range law (U:={p.1,p.2}) (by omega)
      (qry p.1 p.2) (size p.1 p.2)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := a.range.large; omega)
  have c := ρ.bad_cost univ f (inv_pos.mpr np) g (c:=1/2)
    (by simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using a.pair_cost)
  obtain ⟨T,hT,b⟩ := ρ.choose_ok (c.trans_lt (by norm_num))
  exact ⟨T,layer_mem.mp hT,fun x z => b (x,z) (mem_univ _)⟩

theorem training (law : μ.Mixes (Tuples n k) (precision n k)) (ν : Law C) (s : ℝ) :
    ∃ T : Finset (Fin n), T.card = q ∧ Finish.accurate μ ν s t T :=
  a.choose_accurate law (Finish.trial ν s) (trial_queries ν s) (trial_size ν s)

end Smoothing
end Babai.Alt.Reading
end
