import Reduction.ReadSmooth

/-! Lemma 2.5 for laws on arbitrary subsets of the symmetric group.
A mixed marking need not admit a law on its even part at the given radius.
We project the actual distribution onto the queried coordinates. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Reading.MixedSmooth
open Classical Cube Nest
open Smooth (ms)

variable {n k a b d m : ℕ} {B : Finset (Sym n)} {μ : Law B}
  {U : Finset (Fin n)} {F : Finset (Fin n) → Sym n → ℝ}
  {f g : Finset (Fin n) → ℝ} {ε L : ℝ}

/-- The projection to fewer coordinates is equivariant even with odd generators. -/
lemma marginal (law : μ.Mixes (Tuples n k) ε) (hk : k ≤ n) (hd : d ≤ k) :
    μ.Mixes (Tuples n d) ε := by
  let : Nonempty (Tuples n k) := ⟨Fin.castLEEmb hk⟩
  let : MulAction.IsPretransitive (Sym n) (Tuples n d) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) d
  let p := MulActionHom.embMap (Sym n) (Fin n) (Fin.castLEEmb hd)
  exact law.quotient p p.map_smul

lemma query_diff {φ : Sym n → ℝ} (law : μ.Mixes (Tuples n k) ε)
    (hk : k ≤ n) (hu : U.card ≤ k) (hf : Queries U φ) (pos : ∀ v, 0 ≤ φ v) :
    |μ.mean φ - (randomPerm n).mean φ| ≤ ε * (randomPerm n).mean φ := by
  let e := U.equivFin.symm
  let P : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let : MulAction.IsPretransitive (Sym n) (Tuples n U.card) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) U.card
  choose w hw using (fun y : Tuples n U.card => MulAction.exists_smul_eq (Sym n) P y)
  let G (y : Tuples n U.card) := φ (w y)
  have q (v : Sym n) : φ v = G (v • P) := by
    apply hf
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have a : P j = i := congrArg Subtype.val hj
    rw [← a]
    exact DFunLike.congr_fun (hw (v • P)).symm j
  have a : φ = fun v => G (v • P) := funext q
  rw [randomPerm_mean,a,unif_orbit]
  exact (marginal law hk hu) G (fun _ => pos _) P

lemma query_error {φ : Sym n → ℝ} (law : μ.Mixes (Tuples n k) ε)
    (hk : k ≤ n) (hu : U.card ≤ k) (hf : Queries U φ) (he : 0 ≤ ε)
    (size : ∀ v, |φ v| ≤ L) :
    |μ.mean φ - (randomPerm n).mean φ| ≤ ε * (2*L) := by
  have e := query_diff (φ:=fun v => φ v+L) law hk hu
    (fun v w eq => congrArg (·+L) (hf v w eq)) (fun v => by linarith [(abs_le.mp (size v)).1])
  have c := (randomPerm n).cap φ L (fun v _ => (abs_le.mp (size v)).2)
  rw [μ.mean_add,(randomPerm n).mean_add,μ.const,(randomPerm n).const,add_sub_add_right_eq_sub] at e
  exact e.trans (mul_le_mul_of_nonneg_left (by linarith) he)

def discrepancy (μ : Law B) (F : Finset (Fin n) → Sym n → ℝ) (D : Finset (Fin n)) :=
  μ.mean (fun v => F (rename v D) v) -
    (randomPerm n).mean (fun v => F (rename v D) v)

lemma magnitude (μ : Law B) (size : ∀ D v, |F D v| ≤ L) (D : Finset (Fin n)) :
    |discrepancy μ F D| ≤ 2*L := by
  have u := μ.cap (fun v => F (rename v D) v) L
    (fun _ _ => (abs_le.mp (size _ _)).2)
  have v := μ.lower (fun v => F (rename v D) v) (-L)
    (fun _ _ => (abs_le.mp (size _ _)).1)
  have w := (randomPerm n).cap (fun v => F (rename v D) v) L
    (fun _ _ => (abs_le.mp (size _ _)).2)
  have z := (randomPerm n).lower (fun v => F (rename v D) v) (-L)
    (fun _ _ => (abs_le.mp (size _ _)).1)
  unfold discrepancy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma low_queries (h : μ.Mixes (Tuples n k) ε) (hk : k ≤ n)
    (ha : 0 < a) (han : a < n) (he : 0 ≤ ε) (hu : d ≤ k+1-U.card)
    (hd : 1 ≤ d) (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ L) :
    tiny a d (ε*(2*L)) (discrepancy μ F) := by
  intro I hi
  let p := (a:ℝ)/Fintype.card (Fin n)
  let f (v : Sym n) (D : Finset (Fin n)) := F (rename v D) v
  let φ (v : Sym n) := coeff p (onSize a (f v)) I
  have c : (I ∪ U).card ≤ k := (card_union_le _ _).trans (by omega)
  have b : Bias p := by unfold p;rw [Fintype.card_fin];exact probability ha han
  have t := query_error (φ:=φ) h hk c (depends p a hf I) he
    (fun v => coeff_le b (keep_bound a (fun D => size (rename v D) v)) I)
  have e : coeff p (onSize a (discrepancy μ F)) I =
      μ.mean (fun v => φ v) - (randomPerm n).mean φ := by
    unfold φ
    rw [← exchange μ p a (fun v => f v),← exchange (randomPerm n)]
    unfold coeff discrepancy onSize f
    simp only [mul_sub,sum_sub_distrib]
  rw [e]
  exact t

/- The slice lemmas in ReadSmooth are private. Reproduce the same Parseval
and Cauchy--Schwarz argument using the public Cube interface. -/
private abbrev wave (m : ℕ) (f : Finset (Fin n) → ℝ) :=
  coeff ((m:ℝ)/n) (onSize m f)

private lemma ms_nonneg (m : ℕ) (f : Finset (Fin n) → ℝ) : 0 ≤ ms m f :=
  mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))

/-- Restricting the output test to its slice costs at most its conditional energy. -/
private lemma slice_energy (hm : 0 < m) (hmn : m < n) (g : Finset (Fin n) → ℝ) :
    ∑ I, wave m g I ^ 2 ≤ ms m g := by
  let p := (m:ℝ)/n
  let D := layer (Fin n) m
  let c := p^m * (1-p)^(Fintype.card (Fin n)-m)
  have hp : Bias p := probability hm hmn
  have constW (x : Finset (Fin n)) (hx : x ∈ D) : weight p x = c := by
    rw [weight_eq,layer_mem.mp hx]
  have cD : (D.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr (layer_ready hmn.le)).ne'
  have tot : (∑ x ∈ D, weight p x) ≤ 1 := by
    refine le_trans ?_ (weight_total (α:=Fin n) p).le
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (weight_pos hp x).le)
  change ∑ I, coeff p (onSize m g) I ^ 2 ≤ _
  rw [parseval hp]
  calc
    _ = ∑ x ∈ D, weight p x * g x ^ 2 := by
      unfold D
      rw [← sum_level m (fun x => weight p x * g x ^ 2)]
      exact sum_congr rfl fun x _ => by
        by_cases hx : x.card = m <;> simp [onSize,hx]
    _ = (∑ x ∈ D, weight p x) * ms m g := by
      rw [sum_congr rfl constW,sum_const,nsmul_eq_mul]
      have eq : (∑ x ∈ D, weight p x * g x ^ 2) = c * ∑ x ∈ D, g x ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun x hx => by rw [constW x hx]
      rw [eq]
      change _ = (D.card:ℝ)*c*((D.card:ℝ)⁻¹ * ∑ x ∈ D, g x ^ 2)
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (ms_nonneg m g) tot

private lemma count_cost (hn : 16 ≤ n) (hk : 1 ≤ k) (hd : d ≤ k+1) :
    ((n:ℝ)+1)*(n:ℝ)^d*precision n k ≤ 1 := by
  have x : (16:ℝ) ≤ n := by exact_mod_cast hn
  have y : (1:ℝ) ≤ n := by linarith
  rw [precision,← div_eq_mul_inv,div_le_one (by positivity)]
  calc
    _ ≤ (n:ℝ)^2*(n:ℝ)^d :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ y (by omega)

/-- Put the full correlation factor on the discrepancy side of Cauchy--Schwarz. -/
private lemma noisy_energy (hn : 16 ≤ n) (hk : 1 ≤ k) (hd : d ≤ k+1)
    (ha : 0 < a) (hab : a < b) (hb : b < n) (hm : 0 < m) (hmn : m < n)
    (size : ∀ D, |f D| ≤ 2*1)
    (low : tiny m d (precision n k * (2*1)) f) :
    ∑ I : Finset (Fin n), (corr ((a:ℝ)/n) ((b:ℝ)/n) ^ I.card * wave m f I)^2 ≤
      4*(precision n k + ((a:ℝ)/b)^d) := by
  let c := corr ((a:ℝ)/n) ((b:ℝ)/n)
  let T := (precision n k * (2*1))^2
  let R := ((a:ℝ)/b)^d
  have cp : 0 ≤ c :=
    ((probability ha (hab.trans hb)).cpos (probability (ha.trans hab) hb)).le
  obtain ⟨c1,c2⟩ := corr_estimate ha hab hb
  have ci : c ≤ 1 := c1.trans c2
  have step (I : Finset (Fin n)) (_ : I ∈ univ) :
      (c ^ I.card * wave m f I)^2 ≤
      T * bit (I.card < d) + R * wave m f I ^ 2 := by
    rw [mul_pow]
    by_cases hi : I.card < d
    · rw [bit_yes hi,mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right (by unfold R; positivity))
      have lo : |wave m f I| ≤ precision n k * (2*1) := by
        simpa only [wave,Fintype.card_fin] using low I hi
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg cp _)
        (pow_le_one₀ cp ci))).trans (sq_le_sq.mpr (lo.trans (le_abs_self _)))
    rw [bit_no hi,mul_zero,zero_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have eq : R = ((√((a:ℝ)/b))^d)^2 := by
      rw [pow_right_comm,Real.sq_sqrt (by positivity)]
    rw [eq]
    exact pow_le_pow_left₀ (pow_nonneg cp _)
      ((pow_le_pow_of_le_one cp ci (le_of_not_gt hi)).trans (pow_le_pow_left₀ cp c1 d)) 2
  have cnt := low_count (α:=Fin n) (by rw [Fintype.card_fin]; omega) d
  rw [Fintype.card_fin] at cnt
  have en : ∑ I, wave m f I ^ 2 ≤ (2*(1:ℝ))^2 :=
    energy (probability hm hmn) (keep_bound m size)
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left cnt (by unfold T; positivity))
    (mul_le_mul_of_nonneg_left en (by unfold R; positivity))).trans ?_
  have hp : 0 ≤ precision n k := by unfold precision; positivity
  unfold T R
  linarith only [mul_le_mul_of_nonneg_right (count_cost hn hk hd) hp]

/-- The joint slice mass is at least (n+1)⁻². Duality squares this
loss, which still leaves room in n⁵. -/
private lemma recover (hn : 16 ≤ n) (ha : 0 < a) (hab : a < b) (hb : b < n)
    {D Q : ℝ} (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hyp : (pairMass n a b * D)^2 ≤ 4*Q*D) :
    D ≤ (n:ℝ)^5 * Q := by
  rcases hD.eq_or_lt with e|pos
  · rw [← e]; positivity
  have p := pair_mass ha hab hb
  have u : D ≤ ((n:ℝ)+1)^2 * (pairMass n a b * D) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hD p
  have x : (16:ℝ) ≤ n := by exact_mod_cast hn
  have price : (((n:ℝ)+1)^2)^2 * 4 ≤ (n:ℝ)^5 := by
    have w : (n:ℝ)+1 ≤ (5/4)*(n:ℝ) := by linarith
    calc
      _ ≤ (((5/4)*(n:ℝ))^2)^2 * 4 := by gcongr
      _ ≤ 16*(n:ℝ)^4 := by
        linarith only [show 0 ≤ (n:ℝ)^4 by positivity]
      _ ≤ _ := by rw [pow_succ (n:ℝ) 4,mul_comm (16:ℝ)]; gcongr
  apply le_of_mul_le_mul_right _ pos
  rw [← sq]
  refine (pow_le_pow_left₀ hD u 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hyp (sq_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price hQ) hD

private lemma expand_slice (ha : 0 < a) (hab : a < b) (hb : b < n)
    (f g : Finset (Fin n) → ℝ) :
    pairMass n a b * meanJoint a b f g =
      ∑ I : Finset (Fin n), corr ((a:ℝ)/n) ((b:ℝ)/n) ^ I.card * wave a f I * wave b g I := by
  have eq := uncondition ha hab (show b < Fintype.card (Fin n) by simpa using hb) f g
  rw [Fintype.card_fin] at eq
  exact eq.trans (expand (probability ha (hab.trans hb)) (probability (ha.trans hab) hb) _ _)

private lemma up_square (hn : 16 ≤ n) (hk : 1 ≤ k) (hd : d ≤ k+1)
    (ha : 0 < a) (hab : a < b) (hb : b < n)
    (size : ∀ D, |f D| ≤ 2*1) (low : tiny a d (precision n k * (2*1)) f) :
    ms b (fun x => avg (powersetCard a x) f) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) := by
  let g (x : Finset (Fin n)) := avg (powersetCard a x) f
  have eq : ms b g = meanJoint a b f g := by
    simpa only [ms,meanJoint,g,sq] using up a b f g
  have hp : 0 ≤ precision n k := by unfold precision; positivity
  refine recover hn ha hab hb (ms_nonneg b g) (by positivity) ?_
  conv_lhs => rw [eq,expand_slice ha hab hb]
  have u := noisy_energy hn hk hd ha hab hb ha (hab.trans hb) size low
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul u (slice_energy (ha.trans hab) hb g)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private lemma down_square (hn : 16 ≤ n) (hk : 1 ≤ k) (hd : d ≤ k+1)
    (ha : 0 < a) (hab : a < b) (hb : b < n)
    (size : ∀ D, |f D| ≤ 2*1) (low : tiny b d (precision n k * (2*1)) f) :
    ms a (fun x => avg (above b x) f) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) := by
  let g (x : Finset (Fin n)) := avg (above b x) f
  have eq : ms a g = meanJoint a b g f := by
    simpa only [ms,meanJoint,g,sq] using down hab.le g f
  have hp : 0 ≤ precision n k := by unfold precision; positivity
  refine recover hn ha hab hb (ms_nonneg a g) (by positivity) ?_
  have reord (I : Finset (Fin n)) :
      corr ((a:ℝ)/n) ((b:ℝ)/n) ^ I.card * wave a g I * wave b f I =
      corr ((a:ℝ)/n) ((b:ℝ)/n) ^ I.card * wave b f I * wave a g I :=
    mul_right_comm _ _ _
  conv_lhs =>
    rw [eq,expand_slice ha hab hb]
    simp only [reord]
  have u := noisy_energy hn hk hd ha hab hb (ha.trans hab) hb size low
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul u (slice_energy ha (hab.trans hb) g)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- The degenerate smaller layer does not require a Bernoulli law of bias zero.
After averaging over a whole layer only the extra queries remain. -/
private lemma whole_layer (hn : 16 ≤ n) (hk : k ≤ n) (hk' : 1 ≤ k)
    (hm : m ≤ n) (h : μ.Mixes (Tuples n k) (precision n k))
    (hu : U.card ≤ k) (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ 1) :
    (avg (layer (Fin n) m) (discrepancy μ F))^2 ≤ (n:ℝ)^5 * precision n k := by
  let ν := Law.uniform (layer_ready hm)
  let φ (v : Sym n) := ν.mean (fun D => F D v)
  have query : Queries U φ :=
    fun v w e => ν.congr (fun D _ => hf D v w e)
  have cap (v : Sym n) : |φ v| ≤ 1 := abs_le.mpr
    ⟨ν.lower _ _ (fun D _ => (abs_le.mp (size D v)).1),
     ν.cap _ _ (fun D _ => (abs_le.mp (size D v)).2)⟩
  have perm (v : Sym n) : ν.mean (fun D => F (rename v D) v) = φ v :=
    Law.reindex_uniform (layer_ready hm) (onSets v)
      (fun _ hx => layer_mem.mpr ((renamed_card v _).trans (layer_mem.mp hx)))
      (onSets v).injective.injOn (fun D => F D v)
  have eq : avg (layer (Fin n) m) (discrepancy μ F) =
      μ.mean (fun v => φ v) - (randomPerm n).mean φ := by
    rw [as_law (layer_ready hm)]
    change ν.mean (discrepancy μ F) = _
    unfold discrepancy
    rw [ν.mean_sub,ν.swap μ (fun D v => F (rename v D) v),
      ν.swap (randomPerm n) (fun D v => F (rename v D) v)]
    simp_rw [perm]
  have hp : 0 ≤ precision n k := by unfold precision; positivity
  rw [eq]
  refine (sq_le_sq.mpr ((query_error h hk hu query hp cap).trans (le_abs_self _))).trans ?_
  have small : precision n k ≤ 1 := (precision_lt hk' (by omega)).le
  have x : (16:ℝ) ≤ n := by exact_mod_cast hn
  have big : (4:ℝ) ≤ (n:ℝ)^5 := (show (4:ℝ) ≤ n by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  linarith only [mul_le_mul_of_nonneg_right small hp, mul_le_mul_of_nonneg_right big hp]

/-- The two conditional mean squares using Sean's discrepancy and query notation.
The same law need only be accurate through degree k. -/
theorem nested_square_all (hn : 16 ≤ n) (hk : k ≤ n) (hk' : 1 ≤ k)
    (hab : a < b) (hb : b < n) (hd : 1 ≤ d) (hu : d ≤ k+1-U.card)
    (h : μ.Mixes (Tuples n k) (precision n k))
    (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ 1) :
    ms b (fun T => avg (powersetCard a T) (discrepancy μ F)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) ∧
    ms a (fun T => avg (above b T) (discrepancy μ F)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) := by
  have hp : 0 ≤ precision n k := by unfold precision; positivity
  by_cases ha : a = 0
  · subst a
    rw [Nat.cast_zero,zero_div,zero_pow (by omega : d ≠ 0),add_zero]
    constructor
    · rw [ms,as_law (layer_ready hb.le)]
      apply Law.cap
      intro x _
      have eq : powersetCard 0 x = layer (Fin n) 0 := by
        ext y
        rw [mem_powersetCard,layer_mem]
        exact ⟨fun z => z.2,fun z => ⟨by rw [card_eq_zero.mp z]; exact empty_subset _,z⟩⟩
      rw [eq]
      exact whole_layer hn hk hk' (Nat.zero_le n) h (by omega) hf size
    rw [ms,as_law (layer_ready (Nat.zero_le n))]
    apply Law.cap
    intro x hx
    have eq : above b x = layer (Fin n) b := by
      rw [card_eq_zero.mp (layer_mem.mp hx)]
      ext y
      simp
    rw [eq]
    exact whole_layer hn hk hk' hb.le h (by omega) hf size
  have pos : 0 < a := Nat.pos_of_ne_zero ha
  have hd' : d ≤ k+1 := by omega
  exact ⟨up_square hn hk' hd' pos hab hb (magnitude μ size)
      (low_queries h hk pos (hab.trans hb) hp hu hd hf size),
    down_square hn hk' hd' pos hab hb (magnitude μ size)
      (low_queries h hk (pos.trans hab) hb hp hu hd hf size)⟩

lemma inverse_mix (h : μ.Mixes (Tuples n k) (precision n k)) :
    (μ.imageLaw (fun v => v⁻¹)).Mixes (Tuples n k) (precision n k) := by
  apply Law.mixes_iff.mpr
  intro x y
  have e : (fun v : Sym n => if v⁻¹ • x = y then (1:ℝ) else 0) =
      (fun v : Sym n => if v • y = x then (1:ℝ) else 0) := by
    funext v
    exact if_congr (inv_smul_eq_iff.trans eq_comm) rfl rfl
  change |μ.mean (fun v => if v⁻¹ • x = y then (1:ℝ) else 0) - _| ≤ _
  rw [e]
  exact Law.mixes_iff.mp h y x

/-- A list may have repeats. The relabelling acts by inverse images on both
the set and the list, as in Lemma 2.5. -/
def inverseError {w : ℕ} (μ : Law B) (z : Fin w → Fin n)
    (G : Finset (Fin n) → (Fin w → Fin n) → ℝ) (D : Finset (Fin n)) :=
  μ.mean (fun v => G (rename v⁻¹ D) (fun i => (v⁻¹) (z i))) -
    (randomPerm n).mean (fun v => G (rename v⁻¹ D) (fun i => (v⁻¹) (z i)))

theorem nested_smoothing_all {w : ℕ} (hn : 16 ≤ n) (hk : k ≤ n) (hk' : 1 ≤ k)
    (hab : a < b) (hb : b < n) (hd : 1 ≤ d) (hu : d + w ≤ k+1)
    (h : μ.Mixes (Tuples n k) (precision n k))
    (z : Fin w → Fin n) (G : Finset (Fin n) → (Fin w → Fin n) → ℝ)
    (size : ∀ D x, |G D x| ≤ 1) :
    ms b (fun T => avg (powersetCard a T) (inverseError μ z G)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) ∧
    ms a (fun T => avg (above b T) (inverseError μ z G)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) := by
  let test (D : Finset (Fin n)) (v : Sym n) := G D (fun i => v (z i))
  let Z := univ.image z
  have count : Z.card ≤ w := card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  have q (D : Finset (Fin n)) : Queries Z (test D) :=
    fun _ _ hv => congrArg (G D) (funext fun i => hv _ (mem_image_of_mem z (mem_univ i)))
  have eq : inverseError μ z G = discrepancy (μ.imageLaw (fun v => v⁻¹)) test := by
    funext D
    have perm := Law.reindex_uniform (univ_nonempty (α:=Sym n)) (fun v => v⁻¹)
      (fun _ _ => mem_univ _) (fun x _ y _ e => by simpa using congrArg Inv.inv e)
      (fun v => test (rename v D) v)
    exact congrArg (fun c => μ.mean (fun v => test (rename v⁻¹ D) v⁻¹) - c) perm
  rw [eq]
  exact nested_square_all hn hk hk' hab hb hd (by omega : d ≤ k+1-Z.card)
    (inverse_mix h) q (fun D v => size D _)


/-- Interface with the same degree assumption as the preceding even case. -/
theorem nested_square (hn : 16 ≤ n) (hk : k+2 ≤ n) (hk' : 1 ≤ k)
    (hab : a < b) (hb : b < n) (hd : 1 ≤ d) (hu : d ≤ k+1-U.card)
    (h : μ.Mixes (Tuples n k) (precision n k))
    (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ 1) :
    ms b (fun T => avg (powersetCard a T) (discrepancy μ F)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) ∧
    ms a (fun T => avg (above b T) (discrepancy μ F)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) :=
  nested_square_all hn (by omega) hk' hab hb hd hu h hf size

theorem nested_smoothing {w : ℕ} (hn : 16 ≤ n) (hk : k+2 ≤ n) (hk' : 1 ≤ k)
    (hab : a < b) (hb : b < n) (hd : 1 ≤ d) (hu : d + w ≤ k+1)
    (h : μ.Mixes (Tuples n k) (precision n k))
    (z : Fin w → Fin n) (G : Finset (Fin n) → (Fin w → Fin n) → ℝ)
    (size : ∀ D x, |G D x| ≤ 1) :
    ms b (fun T => avg (powersetCard a T) (inverseError μ z G)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) ∧
    ms a (fun T => avg (above b T) (inverseError μ z G)) ≤
      (n:ℝ)^5*(precision n k + ((a:ℝ)/b)^d) :=
  nested_smoothing_all hn (by omega) hk' hab hb hd hu h z G size

#print axioms nested_smoothing_all
end Babai.Alt.Reading.MixedSmooth
end

