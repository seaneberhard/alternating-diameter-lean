import Six.MomentMarkers
import Reduction.ReadArrowUniform
import Reduction.ReadPlainSigned
import Reduction.Covariance

/-!
# Comparing the two laws after a fixed inverse prescription

Paper lines 810–824. Every prescription of the second block and selected
first-block positions is one ordinary tuple event. Tensor coordinates use
at most four more tuples, even when their letters overlap. The square test
uses the signed two-factor cancellation in `Reduction.ReadPlainSigned`.
-/
noncomputable section
open Finset Babai Babai.Alt
open scoped Classical
namespace Six.MomentRow

open Six.MomentMarkers
variable {n p i j k q h b : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

private abbrev eps (n k : ℕ) := Six.MomentMarkers.precision n k

structure Laws (μ : Law B) (ν : Law C) (k : ℕ) : Prop where
  large : 4*k ≤ n
  room : 2*k+2 ≤ n
  approx : μ.Mixes (Tuples n k) (Six.MomentMarkers.precision n k)
  exactLaw : ν.Mixes (Tuples n (2*k)) 0

variable (l : Laws μ ν k)

private lemma mean_full (μ : Law B) (f : A n → ℝ) :
    μ.mean f = ∑ v, μ.weight v * f v := by
  rw [μ.weighted]
  exact sum_subset (subset_univ B) fun v _ hv => by rw [μ.weight_off hv, zero_mul]

theorem accurate_of_mixes (hy : μ.Mixes (Tuples n (2*i)) (Six.MomentMarkers.precision n k))
    (hi : 2*i+2 ≤ n) :
    Accurate k i B μ.weight (fun v : A n => v.val) := by
  intro D hD y
  let e := D.equivFin.symm
  let X : Tuples n D.card := e.toEmbedding.trans y
  let Y : Tuples n D.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have eq (v : A n) : assignment D y v.val = bit (v • X = Y) := by
    have test : (∀ x : D, v.val.symm x = y x) ↔ v • X = Y := by
      constructor
      · intro h
        refine Function.Embedding.ext fun a => ?_
        exact (v.val.symm_apply_eq.mp (h (e a))).symm
      intro h x
      obtain ⟨a,rfl⟩ := e.surjective x
      exact v.val.symm_apply_eq.mpr (DFunLike.congr_fun h a).symm
    by_cases h : v • X = Y <;> simp only [assignment,bit,test,h,↓reduceIte]
  have a := mix_point (marginal hy hi hD) X Y
  rw [tuple_card,Law.prob,μ.weighted] at a
  simpa only [eq] using! a

include l

private theorem exacts : ∀ m ≤ 2*k, ν.Mixes (Tuples n m) 0 :=
  fun _ hm => marginal l.exactLaw l.room hm

private theorem prob (P R : Tuples n p) (hp : p ≤ k) :
    ν.prob (fun v => v • R = P) = (slots n p)⁻¹ := by
  have e := mix_point (exacts l p (by omega)) R P
  rwa [slots_card, zero_mul, abs_nonpos_iff, sub_eq_zero] at e

private theorem compare_pos {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) (pos : ∀ g, 0 ≤ f g) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      eps n k * ν.mean (fun g => f g.val) := by
  have hk := l.room
  have e := query_diff l.exactLaw hk (show D.card ≤ 2*k by omega) hf pos
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at e
  rw [e]
  exact query_diff l.approx (by omega) hd hf pos

private theorem compare {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      eps n k * ν.mean (fun g => |f g.val|) := by
  have a := compare_pos l (f := fun g => |f g| + f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => by linarith only [neg_le_abs (f g)])
  have b := compare_pos l (f := fun g => |f g| - f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => sub_nonneg.mpr (le_abs_self _))
  rw [μ.mean_add,ν.mean_add] at a
  rw [μ.mean_sub,ν.mean_sub] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

omit l in
private lemma same (U : Finset (Fin n)) (z : Tuples n q)
    (hz : labels z ⊆ U) (v w : Sym n) (e : ∀ x ∈ U, v x = w x) :
    v • z = w • z := by
  refine Function.Embedding.ext fun i => ?_
  exact e _ (hz (mem_map.mpr ⟨i,mem_univ _,rfl⟩))

omit l in
private lemma lab (z : Tuples n q) : (labels z).card = q := by simp [labels]

private theorem compare_pin (P R : Tuples n p) {D : Finset (Fin n)} {f : Sym n → ℝ}
    (hd : p+D.card ≤ k) (hf : Queries D f) :
    |μ.mean (fun g => bit (g • R = P) * f g.val) -
      ν.mean (fun g => bit (g • R = P) * f g.val)| ≤
        eps n k * ν.mean (fun g => bit (g • R = P) * |f g.val|) := by
  have a := compare l (D := labels R ∪ D) (f := fun g => bit (g • R = P) * f g)
    ((card_union_le _ _).trans (by rw [lab]; exact hd))
    (fun v w e => by
      simp only [same _ R subset_union_left v w e, hf v w (fun x hx => e _ (mem_union_right _ hx))])
  simp only [abs_mul,abs_of_nonneg (bit_pos _)] at a
  exact a

abbrev Quad (n q : ℕ) := (Tuples n q × Tuples n q) × (Tuples n q × Tuples n q)

def moved (u : Tuples n q → ℝ) (v : A n) (z : Tuples n q) : ℝ := u (v • z)

variable {u : Tuples n q → ℝ}

private theorem fourth_entry (P R : Tuples n p) (z : Quad n q) (room : p+4*q ≤ k) :
    |μ.mean (fun v => bit (v • R = P) * fourth (moved u v) z) -
      ν.mean (fun v => bit (v • R = P) * fourth (moved u v) z)| ≤
        eps n k * ν.mean (fun v => bit (v • R = P) * |fourth (moved u v) z|) := by
  let D (x : Tuples n q × Tuples n q) := labels x.1 ∪ labels x.2
  have size (x : Tuples n q × Tuples n q) : (D x).card ≤ 2*q :=
    (card_union_le _ _).trans (by rw [lab, lab]; omega)
  apply compare_pin l P R (D := D z.1 ∪ D z.2) (f := fun v => fourth (fun y => u (v • y)) z)
    (by have := card_union_le (D z.1) (D z.2); have := size z.1; have := size z.2; omega)
  intro v w e
  simp only [fourth, same _ z.1.1 (subset_union_left.trans subset_union_left) v w e,
    same _ z.1.2 (subset_union_right.trans subset_union_left) v w e,
    same _ z.2.1 (subset_union_left.trans subset_union_right) v w e,
    same _ z.2.2 (subset_union_right.trans subset_union_right) v w e]

omit l in
private theorem fourth_abs (norm : energy u ≤ 1) (v w : A n) :
    (∑ z, |fourth (moved u v) z| * |fourth (moved u w) z|) ≤ 1 := by
  have e (v : A n) : energy (fun x => |moved u v x|) ≤ 1 := by
    simpa only [energy,sq_abs,moved] using! (energy_action u v).trans_le norm
  have b := (pairing_sq (fun x => |moved u v x|) (fun x => |moved u w x|)).trans
    ((mul_le_of_le_one_left (energy_nonneg _) (e v)).trans (e w))
  have h := pow_le_pow_left₀ (sq_nonneg _) b 2
  rw [← pow_mul, one_pow, pairing, ← gram_four] at h
  simpa only [fourth,abs_mul] using h

private theorem direct (P R : Tuples n p) (g : A n) (room : p+4*q ≤ k)
    (norm : energy u ≤ 1) :
    |μ.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4) -
      ν.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4)| ≤
        eps n k * (slots n p)⁻¹ := by
  let F (v : A n) (z : Quad n q) := fourth (moved u v) z
  have eq {A₀ : Finset (A n)} (η : Law A₀) :
      η.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4) =
      ∑ z, F g z * η.mean (fun v => bit (v • R = P) * F v z) := by
    rw [mean_full]
    simp_rw [pairing, ← gram_four, mean_full, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun v _ => by unfold F; ring
  rw [eq μ,eq ν, ← sum_sub_distrib]
  have ep : 0 ≤ eps n k := by unfold eps Six.MomentMarkers.precision; positivity
  calc
    _ ≤ ∑ z, |F g z| * (eps n k * ν.mean (fun v => bit (v • R = P) * |F v z|)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (fourth_entry l P R z room) (abs_nonneg _)
    _ = eps n k * ν.mean (fun v => bit (v • R = P) * ∑ z, |F v z| * |F g z|) := by
      simp_rw [mean_full,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
      rw [← prob l P R (by omega)]
      exact mul_le_mul_of_nonneg_left
        (ν.mono fun v _ => mul_le_of_le_one_right (bit_pos _) (fourth_abs norm v g)) ep

omit l in
private theorem pair_signed {s : Shape q b} (hs : Full s) (hu : Harmonic u) (norm : energy u ≤ 1) :
    |∑ z, tensor s u z| ≤ (b.factorial:ℝ) := by
  let a (j : Bool) (m : Fin q) := if j then s.1 m else s.2 m
  have cov : Incidence.covers a := by
    intro x
    rcases hs x with ⟨m,t⟩ | ⟨m,t⟩
    · exact ⟨true,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
    · exact ⟨false,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
  have e (z : Tuples n b) : tensor s u z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using Reading.Plain.signed a hu norm cov

private def loss (q : ℕ) := ((2*q).factorial:ℝ)*2^(2*q)

omit l in
private theorem count_loss (hq : 1 ≤ q) :
    countShapes q * loss q ≤ (8*(q:ℝ))^(4*q+2) := by
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have fac : ((2*q).factorial:ℝ) ≤ (2*(q:ℝ))^(2*q) := by exact_mod_cast Nat.factorial_le_pow _
  have cost : loss q ≤ (8*(q:ℝ))^(2*q+1) := by
    refine (mul_le_mul_of_nonneg_right fac (by positivity : 0 ≤ (2:ℝ)^(2*q))).trans ?_
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 2*(q:ℝ)*2 ≤ 8*q) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  rw [show 4*q+2 = (2*q+1)+(2*q+1) by omega, pow_add]
  exact mul_le_mul (Rates.count_price le_rfl le_rfl (by linarith)) cost
    (by unfold loss; positivity) (by positivity)

private theorem shape_cost (room : p+b ≤ k) (hb : b ≤ 2*q) :
    eps n k ≤ (b.factorial:ℝ) / slots (n-p) b ∧
    (b.factorial:ℝ) / slots (n-p) b ≤ loss q * (slots n b)⁻¹ := by
  have big := l.large
  have hk := l.room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have lo := slots_pos (show b ≤ n-p by omega)
  have hi := slots_pos (show b ≤ n by omega)
  have fac : 1 ≤ (b.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  constructor
  · unfold eps Six.MomentMarkers.precision
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_div_iff₀ lo,
        inv_mul_le_iff₀ (by positivity)]
    refine (slots_le _ _).trans ?_
    have sub : ((n-p:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
    exact ((pow_le_pow_left₀ (by positivity) sub _).trans
      (pow_le_pow_right₀ one (by omega : b ≤ k))).trans (le_mul_of_one_le_right (by positivity) fac)
  have ratio : slots n b ≤ 2^(2*q) * slots (n-p) b := by
    refine (slots_le n b).trans ?_
    have lower : ((n:ℝ)/2)^b ≤ slots (n-p) b := by
      refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial (n-p) b))
      rw [Nat.cast_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast (show n ≤ (n-p+1-b)*2 by omega)
    refine le_trans ?_ (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb) lower
      (by positivity) (by positivity))
    rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← div_eq_mul_inv, div_le_div_iff₀ lo hi,loss,mul_assoc]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hb)) ratio hi.le (by positivity)

private theorem pair_entry {s : Shape q b} (hs : Full s) (P R : Tuples n p)
    (room : p+2*q ≤ k) (hb : b ≤ 2*q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) (z : Tuples n b) :
    |μ.mean (fun v => bit (v • R = P) * tensor s u (v • z)) +
      ν.mean (fun v => bit (v • R = P) * tensor s u (v • z))| ≤
        (3 * (slots n p)⁻¹ * loss q) * (slots n b)⁻¹ := by
  have hp := slots_pos (show p ≤ n by have := l.large; omega)
  have c := shape_cost l (p:=p) (by omega) hb
  have e := prob l P R (by omega)
  have diff := compare_pin l P R (D:=labels z) (f:=fun v => tensor s u (v • z))
    (by rw [lab]; omega) (fun v w h => congrArg (tensor s u) (same _ z (Subset.refl _) v w h))
  have mn : ν.mean (fun v => bit (v • R = P) * |tensor s u (v • z)|) ≤ (slots n p)⁻¹ := by
    rw [← e]
    exact ν.mono fun v _ => mul_le_of_le_one_right (bit_pos _) (tensor_unit norm s _)
  have x := diff.trans (mul_le_mul c.1 mn
    (ν.lower _ 0 fun _ _ => mul_nonneg (bit_pos _) (abs_nonneg _))
    (by have := c.1; exact (show 0 ≤ eps n k by unfold eps Six.MomentMarkers.precision; positivity).trans this))
  have y := Reading.Arrow.uniform (exacts l) l.large P R z (tensor s u) (off.tensor hs) (by omega)
  rw [e] at y
  have y' := y.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pair_signed hs hu norm)
    (slots_pos (show b ≤ n-p by have := l.large; omega)).le) (by positivity))
  have a := mul_le_mul_of_nonneg_left c.2 (inv_nonneg.mpr hp.le)
  change |μ.mean (fun v => bit (v • R = P) * tensor s u (v • z)) -
      ν.mean (fun v => bit (v • R = P) * tensor s u (v • z))| ≤ _ at x
  rw [abs_le] at x y' ⊢
  constructor <;> linarith only [x.1,x.2,y'.1,y'.2,a]

private theorem square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    μ.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) +
    ν.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) ≤
      3 * (slots n p)⁻¹ * ((8*(q:ℝ))^(4*q+2) / slots (n-p) q) := by
  have big := l.large
  have hp := slots_pos (show p ≤ n by omega)
  have qpos := slots_pos (show q ≤ n by omega)
  have gn : energy (moved u g) ≤ 1 := (energy_action u g).trans_le norm
  let K (x : Tuples n q × Tuples n q) :=
    μ.mean (fun v => bit (v • R = P) * squareVec (moved u v) x) +
    ν.mean (fun v => bit (v • R = P) * squareVec (moved u v) x)
  let c := 3 * (slots n p)⁻¹ * loss q
  have nn : 0 ≤ c := by unfold c loss; positivity
  rw [weighted_square, weighted_square]
  have key : pairing K (squareVec (moved u g)) =
      pairing (fun z => μ.mean (fun v => bit (v • R = P) * squareVec (moved u v) z)) (squareVec (moved u g)) +
      pairing (fun z => ν.mean (fun v => bit (v • R = P) * squareVec (moved u v) z)) (squareVec (moved u g)) := by
    simp only [K,pairing,add_mul,sum_add_distrib]
  rw [← key]
  refine (pairing_abs K _).trans ?_
  refine le_trans (b:=countShapes q * (c * (slots n q)⁻¹)) ?_ ?_
  · refine shape_sum _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity) ?_
    intro b _ hb t ht
    have slot := slots_pos (show b ≤ n by omega)
    have ent (z : Tuples n b) : |K (pairAt t z)| ≤ c * (slots n b)⁻¹ :=
      pair_entry l ht P R room hb hu norm off z
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ent z)
      (abs_nonneg (squareVec (moved u g) (pairAt t z)))).trans ?_
    rw [← mul_sum,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ nn
    exact (inv_mul_le_iff₀ slot).mpr ((pair_energy (by omega) t (moved u g)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) gn) slot.le))
  · have sl : slots (n-p) q ≤ slots n q := Nat.cast_le.mpr (Nat.descFactorial_le q (Nat.sub_le _ _))
    have nonneg : 0 ≤ (8*(q:ℝ))^(4*q+2) := by positivity
    calc
      _ = 3 * (slots n p)⁻¹ * ((countShapes q * loss q) / slots n q) := by
        unfold c
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div₀ nonneg (count_loss hq) (slots_pos (by omega)) sl) (by positivity)

/-! ### A single prescription -/

def diff (μ : Law B) (ν : Law C) (v : A n) : ℝ := μ.weight v - ν.weight v

omit l in
private theorem prescribed (P R : Tuples n p) (μ : Law B) (f : A n → ℝ) :
    (∑ v with v⁻¹ • P = R, μ.weight v * f v) =
      μ.mean (fun v => bit (v • R = P) * f v) := by
  rw [mean_full, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  have eq : v⁻¹ • P = R ↔ v • R = P := eq_comm.trans eq_inv_smul_iff
  by_cases h : v • R = P <;> simp only [eq,h,bit,↓reduceIte,zero_mul,one_mul,mul_zero]

private theorem prescribed_mass (P R : Tuples n p) (hp : p ≤ k) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v|) ≤ 3 * (slots n p)⁻¹ := by
  have hk := l.room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he : Six.MomentMarkers.precision n k ≤ 1 := by
    unfold Six.MomentMarkers.precision
    exact Real.rpow_le_one_of_one_le_of_nonpos one (by simp)
  have pos := slots_pos (show p ≤ n by omega)
  have u := mix_point (marginal l.approx (by omega) hp) R P
  rw [slots_card] at u
  calc
    _ ≤ ∑ v with v⁻¹ • P = R, (μ.weight v * 1 + ν.weight v * 1) :=
      sum_le_sum fun v _ => by
        simpa only [mul_one, abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
          using! abs_sub (μ.weight v) (ν.weight v)
    _ = μ.prob (fun v => v • R = P) + ν.prob (fun v => v • R = P) := by
      rw [sum_add_distrib,prescribed,prescribed]
      simp only [mul_one,Law.prob]
    _ ≤ _ := by
      rw [prob l P R hp]
      have cmp := (abs_le.mp u).2.trans (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr pos.le))
      rw [one_mul] at cmp
      exact (add_le_add_left (sub_le_iff_le_add.mp cmp) _).trans_eq (by ring)

omit l in
private theorem corr_le (norm : energy u ≤ 1) (v w : A n) :
    pairing (moved u v) (moved u w)^2 ≤ 1 := by
  have a (x) : energy (moved u x) ≤ 1 := (energy_action u x).trans_le norm
  exact (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (a v)).trans (a w))

private theorem prescribed_direct (P R : Tuples n p) (g : A n) (room : p+4*q ≤ k)
    (norm : energy u ≤ 1) :
    |∑ v with v⁻¹ • P = R, diff μ ν v * pairing (moved u v) (moved u g)^4| ≤
      eps n k * (slots n p)⁻¹ := by
  simp only [diff, sub_mul, sum_sub_distrib, prescribed]
  exact direct l P R g room norm

private theorem prescribed_square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v * pairing (moved u v) (moved u g)^4|) ≤
      3 * (slots n p)⁻¹ * ((8*(q:ℝ))^(4*q+2) / slots (n-p) q) := by
  refine le_trans ?_ (square l P R g room hq hu norm off)
  rw [← prescribed, ← prescribed, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [abs_mul, show 4 = 2*2 by decide, pow_mul, abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2)), ← add_mul]
  have a : |diff μ ν v| ≤ μ.weight v + ν.weight v := by
    simpa only [abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
      using! abs_sub (μ.weight v) (ν.weight v)
  exact mul_le_mul a (by rw [sq]; exact mul_le_of_le_one_right (sq_nonneg _) (corr_le norm v g))
    (sq_nonneg _) (add_nonneg (μ.weight_nonneg _) (ν.weight_nonneg _))

/-! ### Selecting the first-block marks and retaining the full second block -/

omit l

private def idx (M : Finset (Fin i)) : Fin M.card ↪ Fin i :=
  M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private def pick (j : ℕ) (M : Finset (Fin i)) : Fin (M.card+j) ↪ Fin (i+j) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    ((idx M).sumMap (Function.Embedding.refl (Fin j)))).trans finSumFinEquiv.toEmbedding

private theorem cut_pick (P : Tuples n (i+j)) (M : Finset (Fin i)) :
    cut M.card j (face (pick j M) P) = (face (idx M) (cut i j P).1, (cut i j P).2) := by
  apply Prod.ext <;> apply Function.Embedding.ext <;> intro a <;> simp [cut,face,pick]

private def choices (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    Finset (Tuples n (b+j)) :=
  univ.filter fun R => inside (cut b j R).1 G ∧ (cut b j R).2 = ρ

private theorem choices_card (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    ((choices G ρ b).card:ℝ) ≤ (G.card:ℝ)^b := by
  refine le_trans ?_ (slots_le G.card b)
  rw [← trays_card b G]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun R => (cut b j R).1) ?_ ?_
  · exact fun R hR => (mem_trays _).mpr (mem_filter.mp hR).2.1
  intro R hR S hS e
  exact cut_inj _ _ (Prod.ext e ((mem_filter.mp hR).2.2.trans (mem_filter.mp hS).2.2.symm))

private theorem event (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (v : A n) :
    (M ⊆ shared (v⁻¹ • (cut i j P).1) Y ∧ v⁻¹ • (cut i j P).2 = ρ) ↔
      v⁻¹ • face (pick j M) P ∈ choices (labels Y) ρ M.card := by
  simp only [choices,mem_filter,mem_univ,true_and,cut_action,cut_pick,Prod.smul_mk]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h a
    exact (mem_filter.mp (h (show idx M a ∈ M from (M.equivFin.symm a).property))).2
  intro h a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have eq : idx M (M.equivFin ⟨a,ha⟩) = a := congrArg Subtype.val (M.equivFin.symm_apply_apply ⟨a,ha⟩)
  rw [← eq]
  exact h _

private theorem combine (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (d f : A n → ℝ) :
    (∑ v with M ⊆ shared (v⁻¹ • (cut i j P).1) Y,
        Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d v * f v) =
      slots n j * ∑ R ∈ choices (labels Y) ρ M.card,
        ∑ v with v⁻¹ • face (pick j M) P = R, d v * f v := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  have e := event P ρ Y M v
  by_cases a : M ⊆ shared (v⁻¹ • (cut i j P).1) Y <;>
    by_cases b : v⁻¹ • (cut i j P).2 = ρ <;>
    simp only [Six.MomentMarkers.restrict, ← e,a,b,↓reduceIte,true_and,false_and,
      slots,mul_zero,zero_mul,mul_assoc]

private theorem combine_abs (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (d f : A n → ℝ) :
    (∑ v with M ⊆ shared (v⁻¹ • (cut i j P).1) Y,
        |Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d v * f v|) =
      slots n j * ∑ R ∈ choices (labels Y) ρ M.card,
        ∑ v with v⁻¹ • face (pick j M) P = R, |d v * f v| := by
  simp_rw [abs_mul]
  rw [← combine P ρ Y M (fun v => |d v|) (fun v => |f v|)]
  refine sum_congr rfl fun v _ => ?_
  unfold Six.MomentMarkers.restrict
  split <;> simp [abs_mul]

private theorem split_slots (n j b : ℕ) :
    slots n (b+j) = slots n j * slots (n-j) b := by
  rw [Nat.add_comm]
  unfold slots
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,ih,Nat.sub_sub]
    ring

private theorem choices_cost (ρ : Tuples n j) (Y : Tuples n i)
    (room : 2*(b+j) ≤ n) :
    slots n j * ((choices (labels Y) ρ b).card * (slots n (b+j))⁻¹) ≤ (2*(i:ℝ)/n)^b := by
  have jp := slots_pos (show j ≤ n by omega)
  by_cases zero : n = 0
  · have : b = 0 := by omega
    have low := choices_card (labels Y) ρ b
    rw [this] at low ⊢
    simpa [slots,show j = 0 by omega] using low
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have lo : ((n:ℝ)/2)^b ≤ slots (n-j) b := by
    refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial (n-j) b))
    rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show n ≤ (n-j+1-b)*2 by omega)
  have h := choices_card (labels Y) ρ b
  rw [lab] at h
  rw [split_slots, mul_inv, mul_left_comm, ← mul_assoc (slots n j), mul_inv_cancel₀ jp.ne',
    one_mul, ← div_eq_mul_inv]
  refine (div_le_div₀ (by positivity) h (by positivity) lo).trans_eq ?_
  rw [← div_pow, div_div_eq_mul_div, mul_comm]

private theorem pack (ρ : Tuples n j) (Y : Tuples n i) (room : 2*(b+j) ≤ n)
    (f : Tuples n (b+j) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ R, f R ≤ (slots n (b+j))⁻¹ * c) :
    slots n j * (∑ R ∈ choices (labels Y) ρ b, f R) ≤ (2*(i:ℝ)/n)^b * c := by
  have jp := slots_pos (show j ≤ n by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (choices_cost ρ Y room) hc)
  rw [mul_assoc,mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => bound R) jp.le

include l

private theorem mass (P : Tuples n j) (ρ : Tuples n j) (hj : j ≤ k) :
    (∑ v, |Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • P) ρ (diff μ ν) v|) ≤ 3 := by
  have jp := slots_pos (show j ≤ n by have := l.large; omega)
  calc
    _ = slots n j * ∑ v with v⁻¹ • P = ρ, |diff μ ν v| := by
      rw [sum_filter,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : v⁻¹ • P = ρ <;> simp [Six.MomentMarkers.restrict,h,slots,abs_mul]
    _ ≤ slots n j * (3 * (slots n j)⁻¹) :=
      mul_le_mul_of_nonneg_left (prescribed_mass l P ρ hj) jp.le
    _ = _ := by rw [mul_left_comm, mul_inv_cancel₀ jp.ne',mul_one]

/-- Direct, square and pin estimates for the same marked first-block event. -/
theorem row (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i) (g : A n)
    (hj : h+j = k) (hi : i ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    Row n k h q (fun v : A n => shared (v⁻¹ • (cut i j P).1) Y)
      (fun v => Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ
        (diff μ ν) v * pairing (moved u v) (moved u g)^4) := by
  have large := l.large
  have jp := slots_pos (show j ≤ n by omega)
  have ep : 0 ≤ eps n k := by unfold eps Six.MomentMarkers.precision; positivity
  let Q (M : Finset (Fin i)) := face (pick j M) P
  constructor
  · intro M hM
    rw [combine,abs_mul,abs_of_pos jp]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) jp.le).trans ?_
    have ratio : (2*(i:ℝ)/n)^M.card ≤ 1 := by
      have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := l.room; omega)
      apply pow_le_one₀ (by positivity)
      rw [div_le_iff₀ np, one_mul]
      exact_mod_cast (show 2*i ≤ n by omega)
    refine le_trans ?_ (mul_le_of_le_one_left ep ratio)
    refine pack ρ Y (by omega) _ ep fun R => ?_
    rw [mul_comm]
    exact prescribed_direct l (Q M) R g (by omega) norm
  · intro M _ hM
    rw [combine_abs]
    let L := (8*(q:ℝ))^(4*q+2) / slots (n-(M.card+j)) q
    have nn : 0 ≤ L := by unfold L slots; positivity
    have e : n-(k-h)-M.card = n-(M.card+j) := by omega
    rw [e]
    calc
      _ ≤ (2*(i:ℝ)/n)^M.card * (3 * L) := by
        refine pack ρ Y (by omega) _ (by positivity) fun R => ?_
        rw [mul_left_comm, ← mul_assoc]
        exact prescribed_square l (Q M) R g (by omega) hq hu norm (off.fewer _)
      _ ≤ _ := by
        rw [mul_left_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ep) (by positivity)
  · intro M hM
    rw [combine_abs, mul_comm (3:ℝ)]
    refine pack ρ Y (by omega) _ (by norm_num) fun R => ?_
    rw [mul_comm]
    refine le_trans ?_ (prescribed_mass l (Q M) R (by omega))
    refine sum_le_sum fun v _ => ?_
    rw [abs_mul, show 4 = 2*2 by decide, pow_mul,
      abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2))]
    have b := corr_le norm v g
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (sq_nonneg _) b)

/-- The joint marker bound of paper lines 802–839. The only distributional
inputs are ordinary mixing of the original, reference and mask laws.
No conditional probability law or harmonic moment estimate is assumed. -/
theorem markers_of_laws (F : Finset (Fin n)) (s : Scale n F.card i k h q)
    (hj : h+j = k) (P : Tuples n (i+j))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    {E : Finset (A n)} (mask : Law E)
    (hm : mask.Mixes (Tuples n (2*i)) (Six.MomentMarkers.precision n k)) :
    ((∑ ρ : Tuples n j, ∑ t ∈ E, mask.weight t * ∑ z,
      delta (fun v : A n => if v⁻¹ • (cut i j P).2 = ρ then
        (μ.weight v - ν.weight v) * hit F (labels (v⁻¹ • (cut i j P).1)) t.val else 0)
        (moved u) z ^ 2) / (n.descFactorial j : ℝ)) ≤
      (((F.card:ℝ)/n)^i / n.descFactorial j)^2 * (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have hi := s.i_le
  have hk := l.room
  have hq : 1 ≤ q := by
    have : 1 ≤ (q:ℝ) := by linarith only [s.q_bounds.1]
    exact_mod_cast this
  exact markers F s hj E mask.weight (fun v : A n => v.val)
    (fun v : A n => v⁻¹ • (cut i j P).1) (fun v : A n => v⁻¹ • (cut i j P).2)
    (diff μ ν) (moved u) (accurate_of_mixes hm (by omega))
    (fun ρ => mass l _ ρ (by omega))
    (fun ρ w => row l P ρ (w⁻¹ • (cut i j P).1) w hj hi hq hu norm off)

end Six.MomentRow
