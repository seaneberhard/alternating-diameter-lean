import Six.MomentSquare
import Six.MomentMarkers

/-!
# The absolute marked row estimates at precision n^(-.105 k)

This adapts the prescription argument of MomentRow.lean, replacing its
factorial loss by the absolute row sums in MomentSquare.lean. We retain
all first-block pin factors even in the short range.
-/
noncomputable section
open Finset Babai Babai.Alt
open scoped Classical
namespace Six.MomentCheapRow
open Six.MomentMarkers
variable {n p i j k q h b : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
variable {T Ω : Type}

def eps (n k : ℕ) := (n:ℝ)^(-0.105*(k:ℝ))
def saving (n q : ℕ) := (n:ℝ)^(-0.9837*(q:ℝ))
def Soft (k i : ℕ) (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n)) : Prop :=
  ∀ (A : Finset (Fin n)), A.card ≤ 2*i → ∀ y : A ↪ Fin n,
    |(∑ t ∈ E, p t * assignment A y (V t)) - (n.descFactorial A.card : ℝ)⁻¹| ≤
      eps n k * (n.descFactorial A.card : ℝ)⁻¹

private theorem hit_sum (F A : Finset (Fin n)) (g : Equiv.Perm (Fin n)) :
    hit F A g = ∑ y : A ↪ F, assignment A (y.trans (Function.Embedding.subtype _)) g := by
  classical
  unfold hit
  split
  next h =>
    let z : A ↪ F := ⟨fun x => ⟨g.symm x,h x x.property⟩,
      fun x y e => Subtype.ext (g.symm.injective (congrArg Subtype.val e))⟩
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · exact (ite_eq_left (show ∀ x : A, g.symm x = (z x : Fin n) from fun _ => rfl)).symm
    intro y _ hy
    refine ite_eq_right fun h' => hy ?_
    exact Function.Embedding.ext fun x => Subtype.ext (h' x).symm
  next h =>
    symm
    refine sum_eq_zero fun y _ => ite_eq_right fun h' => h ?_
    intro x hx
    rw [show g.symm x = (y ⟨x,hx⟩ : Fin n) from h' ⟨x,hx⟩]
    exact (y ⟨x,hx⟩).property

theorem Soft.contains {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Soft k i E p V) (F A : Finset (Fin n)) (ha : A.card ≤ 2*i) :
    |(∑ t ∈ E, p t * hit F A (V t)) -
       (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card| ≤
      eps n k * ((F.card.descFactorial A.card : ℝ) / n.descFactorial A.card) := by
  classical
  have card : Fintype.card (A ↪ F) = F.card.descFactorial A.card := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  have scale : (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card =
      ∑ _y : A ↪ F, (n.descFactorial A.card : ℝ)⁻¹ := by
    rw [sum_const, card_univ, card, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [hit_sum, mul_sum]
  rw [sum_comm, scale, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => mix A ha _)


theorem Soft.joint_kernel {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Soft k i E p V) (F : Finset (Fin n)) (x : Ω → Fin i ↪ Fin n) (v w : Ω) :
    |joint E p (fun t a => hit F (labels (x a)) (V t)) v w -
        kernel n F.card i (shared (x v) (x w)).card| ≤
      eps n k * kernel n F.card i (shared (x v) (x w)).card := by
  have e (t : T) :
      hit F (labels (x v)) (V t) * hit F (labels (x w)) (V t) =
      hit F (labels (x v) ∪ labels (x w)) (V t) := by
    unfold hit
    simp only [forall_mem_union]
    split_ifs <;> simp_all
  have h := mix.contains F (labels (x v) ∪ labels (x w)) (by rw [union_card]; omega)
  rw [union_card] at h
  simpa only [joint,e,kernel] using h

structure Laws (μ : Law B) (ν : Law C) (k : ℕ) : Prop where
  large : 4*k ≤ n
  room : 2*k+2 ≤ n
  approx : μ.Mixes (Tuples n k) (eps n k)
  exactLaw : ν.Mixes (Tuples n (2*k)) 0

variable (l : Laws μ ν k)

lemma mean_full (μ : Law B) (f : A n → ℝ) :
    μ.mean f = ∑ v, μ.weight v * f v := by
  rw [μ.weighted]
  exact sum_subset (subset_univ B) fun v _ hv => by rw [μ.weight_off hv, zero_mul]

theorem accurate_of_mixes (hy : μ.Mixes (Tuples n (2*i)) (eps n k))
    (hi : 2*i+2 ≤ n) :
    Soft k i B μ.weight (fun v : A n => v.val) := by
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

theorem exacts : ∀ m ≤ 2*k, ν.Mixes (Tuples n m) 0 :=
  fun _ hm => marginal l.exactLaw l.room hm

theorem prob (P R : Tuples n p) (hp : p ≤ k) :
    ν.prob (fun v => v • R = P) = (slots n p)⁻¹ := by
  have e := mix_point (exacts l p (by omega)) R P
  rwa [slots_card, zero_mul, abs_nonpos_iff, sub_eq_zero] at e

theorem compare_pos {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) (pos : ∀ g, 0 ≤ f g) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      eps n k * ν.mean (fun g => f g.val) := by
  have hk := l.room
  have e := query_diff l.exactLaw hk (show D.card ≤ 2*k by omega) hf pos
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at e
  rw [e]
  exact query_diff l.approx (by omega) hd hf pos

theorem compare {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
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
lemma same (U : Finset (Fin n)) (z : Tuples n q)
    (hz : labels z ⊆ U) (v w : Sym n) (e : ∀ x ∈ U, v x = w x) :
    v • z = w • z := by
  refine Function.Embedding.ext fun i => ?_
  exact e _ (hz (mem_map.mpr ⟨i,mem_univ _,rfl⟩))

omit l in
lemma lab (z : Tuples n q) : (labels z).card = q := by simp [labels]

theorem compare_pin (P R : Tuples n p) {D : Finset (Fin n)} {f : Sym n → ℝ}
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

theorem fourth_entry (P R : Tuples n p) (z : Quad n q) (room : p+4*q ≤ k) :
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
theorem fourth_abs (norm : energy u ≤ 1) (v w : A n) :
    (∑ z, |fourth (moved u v) z| * |fourth (moved u w) z|) ≤ 1 := by
  have e (v : A n) : energy (fun x => |moved u v x|) ≤ 1 := by
    simpa only [energy,sq_abs,moved] using! (energy_action u v).trans_le norm
  have b := (pairing_sq (fun x => |moved u v x|) (fun x => |moved u w x|)).trans
    ((mul_le_of_le_one_left (energy_nonneg _) (e v)).trans (e w))
  have h := pow_le_pow_left₀ (sq_nonneg _) b 2
  rw [← pow_mul, one_pow, pairing, ← gram_four] at h
  simpa only [fourth,abs_mul] using h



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
  let K {D : Finset (A n)} (η : Law D) (z : Tuples n q × Tuples n q) :=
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
  unfold e moved saving at *
  linarith only [st,ref]


/-! ### A single prescription -/

def diff (μ : Law B) (ν : Law C) (v : A n) : ℝ := μ.weight v - ν.weight v

omit l in
theorem prescribed (P R : Tuples n p) (μ : Law B) (f : A n → ℝ) :
    (∑ v with v⁻¹ • P = R, μ.weight v * f v) =
      μ.mean (fun v => bit (v • R = P) * f v) := by
  rw [mean_full, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  have eq : v⁻¹ • P = R ↔ v • R = P := eq_comm.trans eq_inv_smul_iff
  by_cases h : v • R = P <;> simp only [eq,h,bit,↓reduceIte,zero_mul,one_mul,mul_zero]

theorem prescribed_mass (P R : Tuples n p) (hp : p ≤ k) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v|) ≤ 3 * (slots n p)⁻¹ := by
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
theorem corr_le (norm : energy u ≤ 1) (v w : A n) :
    pairing (moved u v) (moved u w)^2 ≤ 1 := by
  have a (x) : energy (moved u x) ≤ 1 := (energy_action u x).trans_le norm
  exact (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (a v)).trans (a w))

theorem prescribed_square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (size : MomentWideArrow.Scale n p q) (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v * pairing (moved u v) (moved u g)^4|) ≤
      3 * (slots n p)⁻¹ * saving n q := by
  refine le_trans ?_ (square l P R g room hq size cap hu norm off)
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

def idx (M : Finset (Fin i)) : Fin M.card ↪ Fin i :=
  M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

def pick (j : ℕ) (M : Finset (Fin i)) : Fin (M.card+j) ↪ Fin (i+j) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    ((idx M).sumMap (Function.Embedding.refl (Fin j)))).trans finSumFinEquiv.toEmbedding

theorem cut_pick (P : Tuples n (i+j)) (M : Finset (Fin i)) :
    cut M.card j (face (pick j M) P) = (face (idx M) (cut i j P).1, (cut i j P).2) := by
  apply Prod.ext <;> apply Function.Embedding.ext <;> intro a <;> simp [cut,face,pick]

def choices (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    Finset (Tuples n (b+j)) :=
  univ.filter fun R => inside (cut b j R).1 G ∧ (cut b j R).2 = ρ

theorem choices_card (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    ((choices G ρ b).card:ℝ) ≤ (G.card:ℝ)^b := by
  refine le_trans ?_ (slots_le G.card b)
  rw [← trays_card b G]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun R => (cut b j R).1) ?_ ?_
  · exact fun R hR => (mem_trays _).mpr (mem_filter.mp hR).2.1
  intro R hR S hS e
  exact cut_inj _ _ (Prod.ext e ((mem_filter.mp hR).2.2.trans (mem_filter.mp hS).2.2.symm))

theorem event (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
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

theorem combine (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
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

theorem combine_abs (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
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

theorem split_slots (n j b : ℕ) :
    slots n (b+j) = slots n j * slots (n-j) b := by
  rw [Nat.add_comm]
  unfold slots
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,ih,Nat.sub_sub]
    ring

theorem choices_cost (ρ : Tuples n j) (Y : Tuples n i)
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

theorem pack (ρ : Tuples n j) (Y : Tuples n i) (room : 2*(b+j) ≤ n)
    (f : Tuples n (b+j) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ R, f R ≤ (slots n (b+j))⁻¹ * c) :
    slots n j * (∑ R ∈ choices (labels Y) ρ b, f R) ≤ (2*(i:ℝ)/n)^b * c := by
  have jp := slots_pos (show j ≤ n by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (choices_cost ρ Y room) hc)
  rw [mul_assoc,mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => bound R) jp.le

include l

theorem mass (P : Tuples n j) (ρ : Tuples n j) (hj : j ≤ k) :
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



omit l

def X (P : Tuples n (i+j)) (v : A n) := v⁻¹ • (cut i j P).1
def D (P : Tuples n (i+j)) (ρ : Tuples n j) (μ : Law B) (ν : Law C) :=
  Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ (diff μ ν)

structure Absolute [Fintype Ω] (n h q : ℕ) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) : Prop where
  square : ∀ M : Finset (Fin i), M.card+2*q ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ (2*(i:ℝ)/n)^M.card * (3 * saving n q)
  pins : ∀ M : Finset (Fin i), M.card ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ (2*(i:ℝ)/n)^M.card * 3

include l

theorem row (P : Tuples n (i+j)) (ρ : Tuples n j) (g : A n)
    (hj : h+j = k) (hq : 1 ≤ q) (size : MomentWideArrow.Scale n k q)
    (cap : (q:ℝ) ≤ 0.0975 * k)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    Absolute n h q (fun v => shared (X P v) (X P g))
      (fun v => D P ρ μ ν v * pairing (moved u v) (moved u g)^4) := by
  have large := l.large
  let Q (M : Finset (Fin i)) := face (pick j M) P
  unfold X D
  constructor
  · intro M hM
    rw [combine_abs]
    have sub : MomentWideArrow.Scale n (M.card+j) q :=
      { size with prefixSize := (Nat.cast_le.mpr (by omega : M.card+j ≤ k)).trans size.prefixSize }
    refine pack ρ _ (by omega) _ (by unfold saving; positivity) fun R => ?_
    rw [mul_left_comm, ← mul_assoc]
    exact prescribed_square l (Q M) R g (by omega) hq sub cap hu norm (off.fewer _)
  · intro M hM
    rw [combine_abs]
    refine pack ρ _ (by omega) _ (by norm_num) fun R => ?_
    rw [mul_comm]
    refine le_trans ?_ (prescribed_mass l (Q M) R (by omega))
    refine sum_le_sum fun v _ => ?_
    rw [abs_mul, show 4 = 2*2 by decide, pow_mul,
      abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2))]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (sq_nonneg _) (corr_le norm v g))

#print axioms row
end Six.MomentCheapRow
end
