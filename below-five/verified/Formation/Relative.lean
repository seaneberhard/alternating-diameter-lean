import Formation.Step07

/-!
# The relative permutation in the marker estimate

Average over the second prescription first. The overlap of the first
prescriptions then depends only on the relative permutation. The same is
true of the fourth power of the inner product. This allows a graded estimate
on the square of the driving law throughout the proof.
-/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentMarkers Six.MomentCheapRow
open scoped Classical
namespace Six.Relative
variable {n p i j k q h b f : ℕ} {B C : Finset (A n)} {μ : Babai.Law B} {ν : Babai.Law C}
  {u : Tuples n q → ℝ}

def grade (n k p : ℕ) := (n:ℝ)^((p:ℝ)-1.105*k)

def Graded (μ : Babai.Law B) (k : ℕ) : Prop :=
  ∀ p ≤ k, μ.Mixes (Tuples n p) (grade n k p)

theorem Graded.top (m : Graded μ k) : μ.Mixes (Tuples n k) (eps n k) := by
  convert m k le_rfl using 1
  unfold grade eps
  congr 1
  ring

def both (μ : Babai.Law B) (ν : Babai.Law C) (v : A n) := μ.weight v + ν.weight v

def fix (P : Tuples n (i+j)) (d : A n → ℝ) :=
  Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) (cut i j P).2 d

def two (P : Tuples n (i+j)) (ρ : Tuples n j) (μ : Babai.Law B) (ν : Babai.Law C) :=
  Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ (both μ ν)

section Stronger
variable {δ : ℝ}
structure Strong (μ : Babai.Law B) (ν : Babai.Law C) (k : ℕ) (δ : ℝ) : Prop extends Laws μ ν k where
  tighter : μ.Mixes (Tuples n k) δ
  pos : 0 ≤ δ
variable (l : Strong μ ν k δ)
include l


theorem tightCompare_pos {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) (pos : ∀ g, 0 ≤ f g) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      δ * ν.mean (fun g => f g.val) := by
  have hk := l.room
  have e := query_diff l.exactLaw hk (show D.card ≤ 2*k by omega) hf pos
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at e
  rw [e]
  exact query_diff l.tighter (by omega) hd hf pos

theorem tightCompare {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      δ * ν.mean (fun g => |f g.val|) := by
  have a := tightCompare_pos l (f := fun g => |f g| + f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => by linarith only [neg_le_abs (f g)])
  have b := tightCompare_pos l (f := fun g => |f g| - f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => sub_nonneg.mpr (le_abs_self _))
  rw [μ.mean_add,ν.mean_add] at a
  rw [μ.mean_sub,ν.mean_sub] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem tightCompare_pin (P R : Tuples n p) {D : Finset (Fin n)} {f : Sym n → ℝ}
    (hd : p+D.card ≤ k) (hf : Queries D f) :
    |μ.mean (fun g => bit (g • R = P) * f g.val) -
      ν.mean (fun g => bit (g • R = P) * f g.val)| ≤
        δ * ν.mean (fun g => bit (g • R = P) * |f g.val|) := by
  have a := tightCompare l (D := labels R ∪ D) (f := fun g => bit (g • R = P) * f g)
    ((card_union_le _ _).trans (by rw [lab]; exact hd))
    (fun v w e => by
      simp only [same _ R subset_union_left v w e, hf v w (fun x hx => e _ (mem_union_right _ hx))])
  simp only [abs_mul,abs_of_nonneg (bit_pos _)] at a
  exact a

theorem tightEntry (P R : Tuples n p) (z : Quad n q) (room : p+4*q ≤ k) :
    |μ.mean (fun v => bit (v • R = P) * fourth (moved u v) z) -
      ν.mean (fun v => bit (v • R = P) * fourth (moved u v) z)| ≤
        δ * ν.mean (fun v => bit (v • R = P) * |fourth (moved u v) z|) := by
  let D (x : Tuples n q × Tuples n q) := labels x.1 ∪ labels x.2
  have size (x : Tuples n q × Tuples n q) : (D x).card ≤ 2*q :=
    (card_union_le _ _).trans (by rw [lab, lab]; omega)
  apply tightCompare_pin l P R (D := D z.1 ∪ D z.2) (f := fun v => fourth (fun y => u (v • y)) z)
    (by have := card_union_le (D z.1) (D z.2); have := size z.1; have := size z.2; omega)
  intro v w e
  simp only [fourth, same _ z.1.1 (subset_union_left.trans subset_union_left) v w e,
    same _ z.1.2 (subset_union_right.trans subset_union_left) v w e,
    same _ z.2.1 (subset_union_left.trans subset_union_right) v w e,
    same _ z.2.2 (subset_union_right.trans subset_union_right) v w e]

private theorem direct (P R : Tuples n p) (g : A n) (room : p+4*q ≤ k)
    (norm : energy u ≤ 1) :
    |μ.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4) -
      ν.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4)| ≤
        δ * (slots n p)⁻¹ := by
  let F (v : A n) (z : Quad n q) := fourth (moved u v) z
  have eq {A₀ : Finset (A n)} (η : Babai.Law A₀) :
      η.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4) =
      ∑ z, F g z * η.mean (fun v => bit (v • R = P) * F v z) := by
    rw [mean_full]
    simp_rw [pairing, ← gram_four, mean_full, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun v _ => by unfold F; ring
  rw [eq μ,eq ν, ← sum_sub_distrib]
  have ep : 0 ≤ δ := l.pos
  calc
    _ ≤ ∑ z, |F g z| * (δ * ν.mean (fun v => bit (v • R = P) * |F v z|)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (tightEntry l P R z room) (abs_nonneg _)
    _ = δ * ν.mean (fun v => bit (v • R = P) * ∑ z, |F v z| * |F g z|) := by
      simp_rw [mean_full,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
      rw [← prob l.toLaws P R (by omega)]
      exact mul_le_mul_of_nonneg_left
        (ν.mono fun v _ => mul_le_of_le_one_right (bit_pos _) (fourth_abs norm v g)) ep

private theorem prescribed_direct (P R : Tuples n p) (g : A n) (room : p+4*q ≤ k)
    (norm : energy u ≤ 1) :
    |∑ v with v⁻¹ • P = R, diff μ ν v * pairing (moved u v) (moved u g)^4| ≤
      δ * (slots n p)⁻¹ := by
  simp only [diff, sub_mul, sum_sub_distrib, prescribed]
  exact direct l P R g room norm

end Stronger

section Positive
variable (l : Laws μ ν k)
include l


private theorem square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (size : MomentWideArrow.Scale n p q) (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    μ.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) +
    ν.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) ≤
      3 * (slots n p)⁻¹ * saving n q := by
  let e (v : A n) := bit (v • R = P)
  let a (v : A n) (x : Tuples n q) := |moved u v x|
  have gn (v) : energy (moved u v) ≤ 1 := (energy_action u v).trans_le norm
  have an (v) : energy (a v) ≤ 1 := by simpa only [energy,a,sq_abs] using gn v
  let K {D : Finset (A n)} (η : Babai.Law D) (z : Tuples n q × Tuples n q) :=
    η.mean fun v => e v * squareVec (moved u v) z
  have point (z : Tuples n q × Tuples n q) :
      |K μ z - K ν z| ≤ eps n k * ν.mean (fun v => e v * squareVec (a v) z) := by
    have t := compare_pin l P R (D:=labels z.1 ∪ labels z.2)
      (f:=fun v => u (v • z.1) * u (v • z.2))
      (by have := card_union_le (labels z.1) (labels z.2); rw [lab,lab] at this; omega)
      (fun v w h => by simp only [same _ z.1 subset_union_left v w h,
        same _ z.2 subset_union_right v w h])
    simpa only [abs_mul] using! t
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  have cmp : μ.mean (fun v => e v * pairing (moved u v) (moved u g)^2) -
      ν.mean (fun v => e v * pairing (moved u v) (moved u g)^2) ≤
        eps n k * ν.mean (fun v => e v * pairing (a v) (a g)^2) := by
    rw [weighted_square,weighted_square,weighted_square,pairing,pairing,pairing,
      ← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun z _ => ?_
    change K μ z * _ - K ν z * _ ≤ _
    rw [← sub_mul,← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (point z) (abs_nonneg _)).trans_eq
      (by simp only [squareVec,a,abs_mul])
  have cost : eps n k ≤ saving n q :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr size.hn)
      (by linarith only [cap,Nat.cast_nonneg (α:=ℝ) k])
  have le : ν.mean (fun v => e v * pairing (a v) (a g)^2) ≤ (slots n p)⁻¹ := by
    rw [← prob l P R (by omega)]
    exact ν.mono fun v _ => mul_le_of_le_one_right (bit_pos _) ((pairing_sq _ _).trans
      ((mul_le_of_le_one_left (energy_nonneg _) (an v)).trans (an g)))
  have st := cmp.trans ((mul_le_mul_of_nonneg_left le ep).trans
    (mul_le_mul_of_nonneg_right cost (inv_nonneg.mpr
      (slots_pos (show p ≤ n by have := l.large; omega)).le)))
  have ref := MomentSquare.uniform size (exacts l) l.large P R room hq hu norm off (moved u g) (gn g)
  rw [prob l P R (by omega)] at ref
  unfold e MomentCheapRow.moved saving at *
  linarith only [st,ref]

theorem both_mass (P R : Tuples n p) (hp : p ≤ k) :
    (∑ v with v⁻¹ • P = R, |both μ ν v|) ≤ 3 * (slots n p)⁻¹ := by
  have hk := l.room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he : eps n k ≤ 1 := by
    unfold eps
    exact Real.rpow_le_one_of_one_le_of_nonpos one (by exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have pos := slots_pos (show p ≤ n by omega)
  have u := mix_point (marginal l.approx (by omega) hp) R P
  rw [slots_card] at u
  calc
    _ ≤ ∑ v with v⁻¹ • P = R, (μ.weight v * 1 + ν.weight v * 1) :=
      sum_le_sum fun v _ => by
        simpa only [both,mul_one, abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
          using! abs_add_le (μ.weight v) (ν.weight v)
    _ = μ.prob (fun v => v • R = P) + ν.prob (fun v => v • R = P) := by
      rw [sum_add_distrib,prescribed,prescribed]
      simp only [mul_one,Babai.Law.prob]
    _ ≤ _ := by
      rw [prob l P R hp]
      have cmp := (abs_le.mp u).2.trans (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr pos.le))
      rw [one_mul] at cmp
      exact (add_le_add_left (sub_le_iff_le_add.mp cmp) _).trans_eq (by ring)

theorem both_square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (size : MomentWideArrow.Scale n p q) (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (∑ v with v⁻¹ • P = R, |both μ ν v * pairing (moved u v) (moved u g)^4|) ≤
      3 * (slots n p)⁻¹ * saving n q := by
  refine le_trans ?_ (square l P R g room hq size cap hu norm off)
  rw [← prescribed, ← prescribed, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [abs_mul, show 4 = 2*2 by decide, pow_mul, abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2)), ← add_mul]
  have a : |both μ ν v| ≤ μ.weight v + ν.weight v := by
    simpa only [both,abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
      using! abs_add_le (μ.weight v) (ν.weight v)
  exact mul_le_mul a (by rw [sq]; exact mul_le_of_le_one_right (sq_nonneg _) (corr_le norm v g))
    (sq_nonneg _) (add_nonneg (μ.weight_nonneg _) (ν.weight_nonneg _))

theorem both_row (P : Tuples n (i+j)) (ρ : Tuples n j) (g : A n)
    (hj : h+j = k) (hq : 1 ≤ q) (size : MomentWideArrow.Scale n k q)
    (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    Absolute n h q (fun v => shared (X P v) (X P g))
      (fun v => two P ρ μ ν v * pairing (moved u v) (moved u g)^4) := by
  have large := l.large
  let Q (M : Finset (Fin i)) := face (pick j M) P
  unfold X two
  constructor
  · intro M hM
    rw [combine_abs]
    have sub : MomentWideArrow.Scale n (M.card+j) q :=
      { size with prefixSize := (Nat.cast_le.mpr (by omega : M.card+j ≤ k)).trans size.prefixSize }
    refine pack ρ _ (by omega) _ (by unfold saving; positivity) fun R => ?_
    rw [mul_left_comm, ← mul_assoc]
    exact both_square l (Q M) R g (by omega) hq sub cap hu norm (off.fewer _)
  · intro M hM
    rw [combine_abs]
    refine pack ρ _ (by omega) _ (by norm_num) fun R => ?_
    rw [mul_comm]
    refine le_trans ?_ (both_mass l (Q M) R (by omega))
    refine sum_le_sum fun v _ => ?_
    rw [abs_mul, show 4 = 2*2 by decide, pow_mul,
      abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2))]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (sq_nonneg _) (corr_le norm v g))

end Positive

open MomentRates (price)

theorem tight (l : Laws μ ν k) (m : Graded μ k) {t : ℕ} (ht : t ≤ k) :
    Strong μ ν t (grade n k t) := by
  have room := l.room
  have big := l.large
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  refine ⟨⟨by omega,by omega,(m t ht).weaken ?_,exacts l _ (by omega)⟩,
    m t ht,by unfold grade; positivity⟩
  exact rpow_le_rpow_of_exponent_le hn (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr ht])

theorem signed_cost (s : MomentRates.Scale n f i k h q) (hj : h+j=k)
    (small : b+4*q ≤ h) :
    ((n:ℝ)/f)^b * ((2*(i:ℝ)/n)^b * grade n k (b+j+4*q)) ≤ price n k q := by
  rw [← mul_assoc,← mul_pow,mul_comm ((n:ℝ)/f),div_mul_div_cancel₀ s.pos.ne']
  unfold grade price
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.ratios.1 b)
    (by positivity)).trans ?_
  rw [← rpow_mul_natCast s.pos.le,← rpow_add s.pos]
  apply rpow_le_rpow_of_exponent_le s.one
  have e : (h:ℝ)+j=k := by exact_mod_cast hj
  have r : (b:ℝ)+4*q ≤ h := by exact_mod_cast small
  push_cast
  linarith only [e,r,s.savings.1,s.q_bounds.2,Nat.cast_nonneg (α:=ℝ) k]

theorem single (s : MomentRates.Scale n f i k h q) (hj : h+j=k)
    (l : Laws μ ν k) (m : Graded μ k) (P : Tuples n (i+j))
    (norm : energy u ≤ 1) (M : Finset (Fin i)) (small : M.card+4*q ≤ h) :
    ((n:ℝ)/f)^M.card *
      |∑ v with M ⊆ shared (X P v) (X P 1),
        fix P (diff μ ν) v * pairing (moved u v) (moved u 1)^4| ≤ price n k q := by
  have room := l.large
  have jp := slots_pos (show j ≤ n by omega)
  have ep : 0 ≤ grade n k (M.card+j+4*q) := by unfold grade; positivity
  apply le_trans _ (signed_cost s hj small)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold X fix
  rw [combine,abs_mul,abs_of_pos jp]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) jp.le).trans ?_
  refine pack (cut i j P).2 _ (by omega) _ ep fun R => ?_
  rw [mul_comm]
  exact prescribed_direct (tight l m (show M.card+j+4*q ≤ k by omega))
    (face (pick j M) P) R 1 le_rfl norm


private lemma exchange {Ω : Type} [Fintype Ω] (hf : f ≤ n) (hi : 2*i ≤ n) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) :
    (∑ v, a v * kernel n f i (S v).card) =
      ∑ M : Finset (Fin i), coeff n f i M.card * ∑ v with M ⊆ S v, a v := by
  calc
    _ = ∑ v, ∑ M : Finset (Fin i), if M ⊆ S v then coeff n f i M.card * a v else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, expansion hf hi, mul_comm, sum_mul]
      have e : (S v).powerset = univ.filter (fun M => M ⊆ S v) := by ext; simp
      rw [e]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, mul_sum]


private theorem collect {Ω : Type} [Fintype Ω] (s : MomentRates.Scale n f i k h q)
    (S : Ω → Finset (Fin i)) (a : Ω → ℝ)
    (bound : ∀ M : Finset (Fin i), ((n:ℝ)/f)^M.card *
      |∑ v with M ⊆ S v, a v| ≤ 3 * price n k q) :
    (∑ v, a v * kernel n f i (S v).card) ≤
      2^i * ((((f:ℝ)/n)^i)^2 * (3 * price n k q)) := by
  have hi : 2*i ≤ n := by have := s.room; have := s.i_le; omega
  have card : ((univ : Finset (Finset (Fin i))).card : ℝ) = 2^i := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [exchange s.fit hi,← card,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun M _ => ?_
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (coeff_nonneg _ _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (coeff_scaled s.fit s.fpos hi M)
    (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound M) (sq_nonneg _)

def cap (n f i k q : ℕ) :=
  (2:ℝ)^i * ((((f:ℝ)/n)^i)^2 * (3 * price n k q))

def test (P : Tuples n (i+j)) (f : ℕ) (u : Tuples n q → ℝ) (v : A n) :=
  pairing (moved u v) (moved u 1)^4 * kernel n f i (shared (X P v) (X P 1)).card

theorem costs (s : MomentRates.Scale n f i k h q) (hj : h+j=k)
    (l : Laws μ ν k) (m : Graded μ k) (P : Tuples n (i+j))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (∑ v, fix P (diff μ ν) v * test P f u v) ≤ cap n f i k q ∧
    (∑ v, eps n k * fix P (both μ ν) v * test P f u v) ≤ cap n f i k q := by
  have hq : 1 ≤ q := Nat.one_le_cast (α:=ℝ) |>.mp (by linarith only [s.q_bounds.1])
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  have a := row l P (cut i j P).2 1 hj hq s.squareScale s.q_bounds.2 hu norm off
  have b := both_row l P (cut i j P).2 1 hj hq s.squareScale s.q_bounds.2 hu norm off
  unfold test
  simp only [← mul_assoc]
  constructor
  · apply collect s (fun v => shared (X P v) (X P 1))
    intro M
    rcases le_or_gt (M.card+4*q) h with low|high
    · exact (single s hj l m P norm M low).trans
        (le_mul_of_one_le_left (by unfold price; positivity) (by norm_num))
    have g := s.absolute_price a M (.inr ⟨rfl,high⟩)
    rw [one_mul] at g
    exact (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans g
  · apply collect s (fun v => shared (X P v) (X P 1))
    intro M
    refine le_trans ?_ (s.absolute_price b M (.inl rfl))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [mul_assoc, ← mul_sum, abs_mul,abs_of_nonneg ep]
    simp only [← abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ep

#print axioms costs



open Six.MomentTrace (uniform)

def form (d e F : A n → ℝ) : ℝ :=
  ∑ w, d w * ∑ v, e v * F (v * w⁻¹)

def Squared (μ : Babai.Law B) (σ : Babai.Law C) : Prop :=
  ∀ F, form μ.weight μ.weight F = ∑ v, σ.weight v * F v

def Input (μ : Babai.Law B) (k : ℕ) : Prop :=
  ∃ (C : Finset (A n)) (σ : Babai.Law C), Squared μ σ ∧ Graded σ k

private theorem uniform_avg (F : A n → ℝ) (e : A n ≃ A n) :
    (∑ v, (uniform n).weight v * F (e v)) = ∑ v, (uniform n).weight v * F v := by
  rw [← mean_full _ (fun v => F (e v)),← mean_full _ F]
  change ((univ : Finset (A n)).card:ℝ)⁻¹ * ∑ g, F (e g) =
    ((univ : Finset (A n)).card:ℝ)⁻¹ * ∑ g, F g
  rw [e.sum_comp F]

private theorem total (μ : Babai.Law B) : ∑ v, μ.weight v = 1 := by
  simpa only [mul_one, μ.const] using (mean_full μ (fun _ => 1)).symm

private theorem uniform_left (μ : Babai.Law B) (F : A n → ℝ) :
    form (uniform n).weight μ.weight F = ∑ v, (uniform n).weight v * F v := by
  unfold form
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ v, μ.weight v * ∑ w, (uniform n).weight w * F (v*w⁻¹) := by
      simp_rw [mul_sum]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
    _ = _ := by
      have t (v : A n) : (∑ w, (uniform n).weight w * F (v*w⁻¹)) =
          ∑ w, (uniform n).weight w * F w :=
        uniform_avg F ((Equiv.inv (A n)).trans (Equiv.mulLeft v))
      simp_rw [t,← sum_mul]
      rw [total,one_mul]

private theorem uniform_right (μ : Babai.Law B) (F : A n → ℝ) :
    form μ.weight (uniform n).weight F = ∑ v, (uniform n).weight v * F v := by
  have t (w : A n) : (∑ v, (uniform n).weight v * F (v*w⁻¹)) =
      ∑ v, (uniform n).weight v * F v :=
    uniform_avg F (Equiv.mulRight w⁻¹)
  unfold form
  simp_rw [t,← sum_mul,total,one_mul]

theorem signed {σ : Babai.Law C} (sq : Squared μ σ) (F : A n → ℝ) :
    form (diff μ (uniform n)) (diff μ (uniform n)) F =
      ∑ v, diff σ (uniform n) v * F v := by
  have eq : form (diff μ (uniform n)) (diff μ (uniform n)) F =
      form μ.weight μ.weight F - form μ.weight (uniform n).weight F -
      (form (uniform n).weight μ.weight F - form (uniform n).weight (uniform n).weight F) := by
    simp only [form,diff,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [eq,sq,uniform_right,uniform_left,uniform_left]
  simp only [diff,sub_mul,sum_sub_distrib,sub_self,sub_zero]

theorem positive {σ : Babai.Law C} (sq : Squared μ σ) (F : A n → ℝ) (pos : ∀ v, 0 ≤ F v) :
    form (both μ (uniform n)) (both μ (uniform n)) F ≤
      3 * ∑ v, both σ (uniform n) v * F v := by
  have eq : form (both μ (uniform n)) (both μ (uniform n)) F =
      form μ.weight μ.weight F + form μ.weight (uniform n).weight F +
      (form (uniform n).weight μ.weight F + form (uniform n).weight (uniform n).weight F) := by
    simp only [form,both,add_mul,mul_add,sum_add_distrib]
    ring
  rw [eq,sq,uniform_right,uniform_left,uniform_left]
  have non : 0 ≤ ∑ v, σ.weight v * F v :=
    sum_nonneg fun v _ => mul_nonneg (σ.weight_nonneg v) (pos v)
  simp only [both,add_mul,sum_add_distrib]
  linarith



def second (P : Tuples n (i+j)) (v : A n) := v⁻¹ • (cut i j P).2

def agree (P : Tuples n (i+j)) (v w : A n) := bit (second P w = second P v)

def term (P : Tuples n (i+j)) (u : Tuples n q → ℝ) (v w : A n) :=
  agree P v w * pairing (moved u v) (moved u w)^4

theorem term_pos (P : Tuples n (i+j)) (u : Tuples n q → ℝ) (v w : A n) :
    0 ≤ term P u v w :=
  mul_nonneg (bit_pos _) (by positivity)

theorem overlap (P : Tuples n (i+j)) (v w : A n) :
    shared (X P v) (X P w) = shared (X P (v*w⁻¹)) (X P 1) := by
  ext a
  simp only [shared,mem_filter,mem_univ,true_and,labels,mem_map,X,inv_one,
    mul_inv_rev,inv_inv]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    change w⁻¹ • (cut i j P).1 b = v⁻¹ • (cut i j P).1 a at hb
    exact (inv_smul_eq_iff.mp hb)
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    change w⁻¹ • (cut i j P).1 b = v⁻¹ • (cut i j P).1 a
    exact inv_smul_eq_iff.mpr hb

theorem term_relative (P : Tuples n (i+j)) (u : Tuples n q → ℝ) (v w : A n) :
    term P u v w = term P u (v*w⁻¹) 1 := by
  have e : agree P v w = agree P (v*w⁻¹) 1 := by
    unfold agree second
    have he : (1:A n) • (cut i j P).2 = (cut i j P).2 := one_smul (A n) _
    have hm : (w*v⁻¹) • (cut i j P).2 = w • v⁻¹ • (cut i j P).2 := mul_smul w v⁻¹ _
    rw [mul_inv_rev,inv_inv,inv_one,he,hm]
    exact congrArg bit (propext (show (w⁻¹ • (cut i j P).2 = v⁻¹ • (cut i j P).2) ↔ (cut i j P).2 = w • v⁻¹ • (cut i j P).2 from inv_smul_eq_iff))
  have p : pairing (moved u v) (moved u w) =
      pairing (moved u (v*w⁻¹)) (moved u 1) := by
    refine Fintype.sum_equiv (MulAction.toPerm w : Equiv.Perm (Tuples n q)) _ _ fun x => ?_
    change u (v • x) * u (w • x) = u ((v*w⁻¹) • (w • x)) * u ((1:A n) • (w • x))
    have a : (1:A n) • (w • x) = w • x := one_smul (A n) _
    have b : (v*w⁻¹) • (w • x) = v • x := by
      exact (mul_smul v w⁻¹ (w • x)).trans (congrArg (v • ·) (inv_smul_smul w x))
    rw [a,b]
  rw [term,term,p,e]

def rel (P : Tuples n (i+j)) (f : ℕ) (u : Tuples n q → ℝ) (g : A n) :=
  term P u g 1 * kernel n f i (shared (X P g) (X P 1)).card

theorem rel_pos (P : Tuples n (i+j)) (f : ℕ) (u : Tuples n q → ℝ) (g : A n) :
    0 ≤ rel P f u g :=
  mul_nonneg (term_pos _ _ _ _) (by unfold kernel; positivity)

theorem to_test (P : Tuples n (i+j)) (f : ℕ) (u : Tuples n q → ℝ) (d : A n → ℝ)
    (g : A n) :
    (n.descFactorial j:ℝ) * (d g * rel P f u g) = fix P d g * test P f u g := by
  unfold rel term agree second fix Six.MomentMarkers.restrict test
  have he : (1:A n) • (cut i j P).2 = (cut i j P).2 := one_smul (A n) _
  rw [inv_one,he]
  by_cases m : g⁻¹ • (cut i j P).2 = (cut i j P).2
  · simp only [bit,m,↓reduceIte]
    ring
  · simp only [bit,m,Ne.symm m,↓reduceIte,mul_zero,zero_mul]

theorem average {T : Type} (E : Finset T) (p : T → ℝ) (H : T → A n → ℝ)
    (P : Tuples n (i+j)) (u : Tuples n q → ℝ) (d : A n → ℝ) :
    (∑ R : Tuples n j, ∑ t ∈ E, p t * ∑ z,
       delta (fun v => if second P v = R then d v * H t v else 0) (moved u) z ^ 2) =
      ∑ w, d w * ∑ v, d v * term P u v w * joint E p H v w := by
  have atR (R : Tuples n j) :
      (∑ t ∈ E, p t * ∑ z,
       delta (fun v => if second P v = R then d v * H t v else 0) (moved u) z ^ 2) =
      ∑ w, (if second P w = R then d w else 0) *
        ∑ v, ((if second P v = R then d v else 0) *
         pairing (moved u v) (moved u w)^4) * joint E p H v w := by
    simpa only [ite_mul,zero_mul,pairing] using!
      (delta_expansion E p H (fun v => if second P v = R then d v else 0) (moved u))
  simp_rw [atR]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp_rw [ite_mul,zero_mul]
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases e : second P v = second P w
  · simp only [term,agree,bit,e,↓reduceIte,one_mul]
  · simp only [term,agree,bit,e,Ne.symm e,↓reduceIte,zero_mul,mul_zero]



theorem bound {T : Type} (E : Finset T) (p : T → ℝ) (H : T → A n → ℝ)
    (P : Tuples n (i+j)) (u : Tuples n q → ℝ) (μ : Babai.Law B)
    (mix : ∀ v w, |joint E p H v w - kernel n f i (shared (X P v) (X P w)).card| ≤
      eps n k * kernel n f i (shared (X P v) (X P w)).card) :
    let d := diff μ (uniform n)
    let a := both μ (uniform n)
    (∑ w, d w * ∑ v, d v * term P u v w * joint E p H v w) ≤
      form d d (rel P f u) + eps n k * form a a (rel P f u) := by
  intro d a
  have le (v : A n) : |d v| ≤ a v :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (μ.weight_nonneg _),
      abs_of_nonneg ((uniform n).weight_nonneg _)];exact le_rfl)
  unfold form
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  let K := kernel n f i (shared (X P v) (X P w)).card
  have sub : rel P f u (v*w⁻¹) = term P u v w * K := by
    unfold rel K
    rw [overlap P v w,term_relative P u v w]
  rw [sub]
  have big : (d w * d v * term P u v w) * (joint E p H v w-K) ≤
      a w * a v * term P u v w * (eps n k * K) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (term_pos _ _ _ _)]
    refine mul_le_mul ?_ (mix v w) (abs_nonneg _) ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (le w) (le v) (abs_nonneg _)
        ((abs_nonneg _).trans (le w))) (term_pos _ _ _ _)
    exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (le w))
      ((abs_nonneg _).trans (le v))) (term_pos _ _ _ _)
  linarith only [big]

theorem markers {T : Type} (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q)
    (hj : h+j=k) (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n))
    (P : Tuples n (i+j)) (μ : Babai.Law B)
    (input : Input μ k) (mix : Soft k i E p V)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    ((∑ R : Tuples n j, ∑ t ∈ E, p t * ∑ z,
      delta (fun v => if second P v = R then
        diff μ (uniform n) v * hit F (labels (X P v)) (V t) else 0) (moved u) z ^ 2)
        / (n.descFactorial j : ℝ)) ≤
      (((F.card:ℝ)/n)^i / n.descFactorial j)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  obtain ⟨C,σ,sq,m⟩ := input
  have room : 2*k+2 ≤ n := by have := s.big; have := s.room; omega
  have l : Laws σ (uniform n) k :=
    ⟨s.room,room,m.top,MomentSharp.exact_unif room _ le_rfl⟩
  have hn : 0 < (n.descFactorial j:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  let H := fun t v => hit F (labels (X P v)) (V t)
  rw [average E p H]
  apply le_trans (div_le_div_of_nonneg_right (bound E p H P u μ (mix.joint_kernel F (X P))) hn.le)
  rw [signed sq]
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  refine le_trans (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (positive sq (rel P F.card u) (rel_pos _ _ _)) ep)) hn.le) ?_
  obtain ⟨one,two⟩ := costs s hj l m P hu norm off
  have d (a : A n → ℝ) :
      (n.descFactorial j:ℝ) * (∑ v, a v * rel P F.card u v) =
        ∑ v, fix P a v * test P F.card u v := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => to_test P F.card u a v
  simp_rw [mul_assoc (eps n k), ← mul_sum] at two
  rw [← d] at one two
  rw [div_pow,div_mul_eq_mul_div,div_le_div_iff₀ hn (sq_pos_of_pos hn)]
  have z : 4 * cap n F.card i k q ≤ (((F.card:ℝ)/n)^i)^2 *
      (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s.absorb (sq_nonneg _))
    unfold cap
    linarith only [show 0 ≤ (2:ℝ)^i * ((((F.card:ℝ)/n)^i)^2 * price n k q) by
      unfold price; positivity]
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [mul_le_mul_of_nonneg_right one (sq_nonneg (n.descFactorial j:ℝ)),
    mul_le_mul_of_nonneg_right two (sq_nonneg (n.descFactorial j:ℝ)),
    mul_le_mul_of_nonneg_right z (sq_nonneg (n.descFactorial j:ℝ))]

theorem cheap {E : Finset (A n)} (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q)
    (hj : h+j=k) (μ : Babai.Law B) (mask : Babai.Law E) (mix : Input μ k)
    (hm : mask.Mixes (Tuples n (2*i)) (eps n k))
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    MomentWideTrace.Cheap k F P u μ mask := by
  exact markers F s hj E mask.weight (fun v : A n => v.val) P μ mix
    (accurate_of_mixes hm (by have := s.big; have := s.room;have := s.i_le; omega)) hu norm off

#print axioms cheap


end Six.Relative
end