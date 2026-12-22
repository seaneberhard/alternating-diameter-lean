import Reduction.ReadSurprise

/-! Section 7. Each voter sees a restriction to a random training set and
one test input. The same opening law randomises these and the rival input. -/
noncomputable section
open Real Finset Classical
namespace Babai.Alt.Reading
open Vtlean.NonVN Nest Cube Finish

variable {n k t q m j : ℕ} {ε : ℝ} {I T : Finset (Fin n)}
  {x y z : Fin n} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  (D : (P : Finset (Fin n)) → Fin n → (↥P → Fin n) → Finset (Fin n))

/-- The second member of the auxiliary pair denotes the input relabelling,
so that the word being tested is X composed with this permutation. -/
def prompt (x z : Fin n) (a : Aux n × A n) : Prop :=
  a.2.val (a.1.2.val z) ∈ D (rename a.1.2.val a.1.1) (a.1.2.val x)
    (viewAt (rename a.1.2.val a.1.1) a.2)

def voteTrial (ν : Law C) (x z : Fin n) (I : Finset (Fin n)) (v : Sym n) : ℝ :=
  ν.prob (fun g => g.val (v z) ∈ D I (v x) (viewAt I g))

def voteMean (ν : Law C) (I : Finset (Fin n)) (x z : Fin n) : ℝ :=
  (randomPerm n).mean (fun v => voteTrial D ν x z (rename v I) v)

private lemma vote_queries (ν : Law C) (x z : Fin n) (I : Finset (Fin n)) :
    Queries {x,z} (voteTrial D ν x z I) := by
  intro v w h
  rw [voteTrial, voteTrial, h x (by simp), h z (by simp)]

private lemma vote_size (ν : Law C) (x z : Fin n) (I : Finset (Fin n)) (v : Sym n) :
    |voteTrial D ν x z I v| ≤ (n:ℝ) := by
  refine le_trans ((abs_of_nonneg (ν.prob_nonneg _)).le.trans (ν.prob_le_one _)) ?_
  exact Nat.one_le_cast.mpr (Nat.zero_lt_of_lt x.isLt)

/-- All rival inputs outside the training set and distinct from the test
input have equal hit probability in the uniform comparison. -/
private lemma rival_eq (ν : Law C) (b : z ∉ I) (c : y ∉ I) (e : x ≠ z) (f : x ≠ y) :
    voteMean D ν I x z = voteMean D ν I x y := by
  refine Eq.trans (perm_right (Equiv.swap z y)
    (fun u => voteTrial D ν x z (rename u I) u)).symm ?_
  apply Law.congr
  intro u _
  rw [rename_mul,swap_off b c,voteTrial,voteTrial,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne e f]

private lemma rival_sum (ν : Law C) (I : Finset (Fin n)) (x : Fin n)
    (size : ∀ P y a, (D P y a).card = ⌊(n:ℝ)^(1-ε)⌋₊) :
    ∑ z, voteMean D ν I x z ≤ (n:ℝ)^(1-ε) := by
  unfold voteMean
  rw [← Law.linear_sum _ _ (fun z v => voteTrial D ν x z (rename v I) v)]
  apply Law.cap
  intro v _
  unfold voteTrial Law.prob
  rw [← ν.linear_sum _ (fun z g =>
    bit (g.val (v z) ∈ D (rename v I) (v x) (viewAt (rename v I) g)))]
  apply ν.cap
  intro g _
  rw [bit_sum]
  let P := rename v I
  refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(1-ε)))
  rw [← size P (v x) (viewAt P g)]
  exact Nat.cast_le.mpr (card_le_card_of_injOn (fun i => g.val (v i))
    (fun _ hz => (mem_filter.mp hz).2) (g.val.injective.comp v.injective).injOn)

private lemma rival_bound (ν : Law C)
    (size : ∀ P y a, (D P y a).card = ⌊(n:ℝ)^(1-ε)⌋₊)
    (a : x ∉ I) (b : z ∉ I) (e : x ≠ z) :
    ((n:ℝ)-I.card-1)*voteMean D ν I x z ≤ (n:ℝ)^(1-ε) := by
  have c : (((insert x I)ᶜ.card:ℕ):ℝ) = (n:ℝ)-I.card-1 := by
    have h := card_le_univ (insert x I)
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa only [Fintype.card_fin] using h),
      card_insert_of_notMem a,Nat.cast_add,Nat.cast_one]
    ring
  rw [← c,← nsmul_eq_mul]
  refine le_trans ?_ (rival_sum D ν I x size)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (insert x I)ᶜ)
    (fun y _ _ => (randomPerm n).lower _ _ (fun _ _ => ν.prob_nonneg _)))
  apply card_nsmul_le_sum
  intro y hy
  simp only [mem_compl,mem_insert,not_or] at hy
  exact (rival_eq D ν b hy.2 e (Ne.symm hy.1)).le

/-- Transfer the two single-voter probabilities to the actual sample.
The training set is drawn inside T. Both tested inputs stay outside it. -/
theorem voter_bounds (ht : (powersetCard t T).Nonempty) (hc : C.Nonempty)
    (hn : 1 < n) (he1 : ε ≤ 1) (tiny : (n:ℝ)⁻¹ ≤ ε/2)
    (space : 5*(t+1) ≤ 4*n)
    (size : ∀ P y a, (D P y a).card = ⌊(n:ℝ)^(1-ε)⌋₊)
    (predict : ∀ I : Finset (Fin n), I.card = t → ∀ x ∉ I,
      ε ≤ voteMean D (Law.uniform hc) I x x)
    (acc : ∀ x z, |Cube.avg (powersetCard t T)
      (Nest.discrepancy μ (voteTrial D (Law.uniform hc) x z))| ≤ (n:ℝ)⁻¹)
    (hx : x ∉ T) :
    ε/2 ≤ ((sample ht μ).independent (Law.uniform hc)).prob (prompt D x x) ∧
    ∀ z ∉ T, x ≠ z →
      ((sample ht μ).independent (Law.uniform hc)).prob (prompt D x z) ≤
      6*(n:ℝ)^(-ε) := by
  let ξ := Law.uniform hc
  have bias (z : Fin n) :
      |((sample ht μ).independent ξ).prob (prompt D x z) -
        (Law.uniform ht).mean (fun I => voteMean D ξ I x z)| ≤ (n:ℝ)⁻¹ := by
    have h := acc x z
    have eq : Cube.avg (powersetCard t T) (Nest.discrepancy μ (voteTrial D ξ x z)) =
        ((sample ht μ).independent ξ).prob (prompt D x z) -
          (Law.uniform ht).mean (fun I => voteMean D ξ I x z) :=
      (Law.uniform ht).mean_sub
        (fun I => μ.mean (fun v => voteTrial D ξ x z (rename v.val I) v.val))
        (fun I => voteMean D ξ I x z)
    rw [← eq]
    exact h
  constructor
  · have lo : ε ≤ (Law.uniform ht).mean (fun I => voteMean D ξ I x x) := by
      apply Law.lower
      intro I hI
      obtain ⟨sub,eq⟩ := mem_powersetCard.mp hI
      exact predict I eq x (fun e => hx (sub e))
    change ε/2 ≤ ((sample ht μ).independent ξ).prob (prompt D x x)
    linarith only [lo,(abs_le.mp (bias x)).1,tiny]
  intro z hz ne
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn.le
  have pos : 0 < (n:ℝ) := zero_lt_one.trans_le one
  have r : (n:ℝ)^(1-ε) = (n:ℝ)*(n:ℝ)^(-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add pos, Real.rpow_one]
  have room : (n:ℝ)/5 ≤ (n:ℝ)-t-1 := by
    have e : (5:ℝ)*((t:ℝ)+1) ≤ 4*(n:ℝ) := by exact_mod_cast space
    linarith only [e]
  have upper : (Law.uniform ht).mean (fun I => voteMean D ξ I x z) ≤
      5*(n:ℝ)^(-ε) := by
    apply Law.cap
    intro I hI
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hI
    have b := rival_bound D ξ size (fun m => hx (sub m)) (fun m => hz (sub m)) ne
    rw [eq,r] at b
    have nn : 0 ≤ voteMean D ξ I x z :=
      (randomPerm n).lower _ _ (fun _ _ => ξ.prob_nonneg _)
    apply le_of_mul_le_mul_left _ pos
    linarith only [b,mul_le_mul_of_nonneg_right room nn]
  have small : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le one (by linarith only [he1])
  change ((sample ht μ).independent ξ).prob (prompt D x z) ≤ _
  linarith only [upper, (abs_le.mp (bias z)).2, small]

open Tails

def located (j : ℕ) (T : Finset (Fin n))
    (V : Inputs n m) (Y : ArrayG n m) (x : Fin n) :=
  x ∈ T ∨ (Law.frequent (prompt D x x) j (V,Y) ∧
    ∀ z ∉ T, Law.frequent (prompt D x z) j (V,Y) → x = z)

def recovered (j : ℕ) (T : Finset (Fin n)) (w : Inputs n m × ArrayG n m) :=
  ∑ x, bit (located D j T w.1 w.2 x)

/-- The variance of the number of true votes is at most m. Using the
real threshold before rounding gives the paper's exact Chebyshev price. -/
theorem true_shortfall {G Y : Type*} {A : Finset G} {F : Finset Y}
    (ξ : Law A) (hF : F.Nonempty) {P : G × Y → Prop} (hm : 0 < m)
    (he : 0 < ε) (h : ε/2 ≤ (ξ.independent (Law.uniform hF)).prob P) :
    (ξ.batch hF m).prob (fun z => ¬ Law.frequent P ⌈(m:ℝ)*ε/4⌉₊ z) ≤
      16/((m:ℝ)*ε^2) := by
  let ρ := ξ.batch hF m
  let p := (ξ.independent (Law.uniform hF)).prob P
  let f := fun z : (Fin m → G) × (Fin m → Y) =>
    ((univ.filter fun i => Law.testAt P i z).card:ℝ)
  have avg : ρ.mean f = m*p := by
    unfold f ρ
    rw [Law.mean_count _ univ (Law.testAt P)]
    simp only [Law.batch_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,p]
  have sec := ρ.second_count univ (Law.testAt P) (sq_nonneg p)
    (fun _ _ _ _ e => (ξ.batch_two hF P e).le)
  rw [card_univ,Fintype.card_fin] at sec
  change ρ.mean (fun z => f z^2) ≤ ρ.mean f + (m:ℝ)^2*p^2 at sec
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have upper : p ≤ 1 := (ξ.independent (Law.uniform hF)).prob_le_one P
  have var : ρ.mean (fun z => (f z-m*p)^2) ≤ (m:ℝ) := by
    rw [ρ.deviation,avg]
    rw [avg] at sec
    linarith only [sec,mul_le_mul_of_nonneg_left upper hmp.le]
  have ch : ((m:ℝ)*ε/4)^2 * ρ.prob (fun z => ¬ Law.frequent P ⌈(m:ℝ)*ε/4⌉₊ z)
      ≤ ρ.mean (fun z => (f z-m*p)^2) := by
    apply ρ.markov (fun _ _ => sq_nonneg _)
    intro z _ fail
    have low : f z < (m:ℝ)*ε/4 := lt_of_not_ge (fun e => fail (Nat.ceil_le.mpr e))
    have high : ε/2 ≤ p := h
    rw [← neg_sq (f z-m*p)]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [low,mul_le_mul_of_nonneg_left high hmp.le]) _
  apply le_of_mul_le_mul_left _ (show 0 < ((m:ℝ)*ε/4)^2 by positivity)
  exact (ch.trans var).trans_eq (by field_simp; ring)


/-- Reindex rivals as z in the original input set. For each fixed rival,
Law.frequent_up sums over subsets of independent successful tests. -/
theorem tally_lower (ht : (powersetCard t T).Nonempty) (hc : C.Nonempty)
    (he : 0 < ε) (count : 10^6 ≤ (m:ℝ)*ε^2)
    (no : (n:ℝ)*(2^m*(6*(n:ℝ)^(-ε))^⌈(m:ℝ)*ε/4⌉₊) ≤ 1/100)
    (single : ∀ x ∉ T,
      ε/2 ≤ ((sample ht μ).independent (Law.uniform hc)).prob (prompt D x x) ∧
      ∀ z ∉ T, x ≠ z →
        ((sample ht μ).independent (Law.uniform hc)).prob (prompt D x z) ≤
          6*(n:ℝ)^(-ε)) :
    n*(98/100) ≤ ((sample ht μ).batch hc m).mean (recovered D ⌈(m:ℝ)*ε/4⌉₊ T) := by
  let ρ := (sample ht μ).batch hc m
  let j := ⌈(m:ℝ)*ε/4⌉₊
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h] at count; norm_num at count)
  have point (x : Fin n) : 98/100 ≤ ρ.prob (fun w => located D j T w.1 w.2 x) := by
    let pass (z : Fin n) := Law.frequent (m:=m) (prompt D x z) j
    by_cases hx : x ∈ T
    · exact ρ.lower _ _ (fun w _ => by simp [located,hx];norm_num)
    have d : ρ.prob (fun w => ¬pass x w) ≤ 1/100 := by
      refine (true_shortfall (sample ht μ) hc hm he (single x hx).1).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [count]
    let Bad := fun w => ∃ z ∉ T, x ≠ z ∧ pass z w
    have f : ρ.prob Bad ≤ 1/100 := by
      conv at no => lhs;lhs;rw [←Fintype.card_fin n,←card_univ]
      refine le_trans (ρ.union_bound univ (fun z w => z ∉ T ∧ x ≠ z ∧ pass z w) ?_ ?_) no
      · rintro w _ ⟨z,hz,e⟩
        exact ⟨z,mem_univ _,hz,e⟩
      intro z _
      by_cases k : z ∉ T ∧ x ≠ z
      · apply le_trans _ ((sample ht μ).frequent_up hc ((single x hx).2 z k.1 k.2) j m)
        exact ρ.prob_mono (fun _ _ e => e.2.2)
      apply ρ.cap
      intro w _
      rw [bit_no (fun v => k ⟨v.1,v.2.1⟩)]
      positivity
    have w : ρ.prob (fun y => ¬located D j T y.1 y.2 x) ≤ 1/100+1/100 := by
      refine le_trans (ρ.split_le ?_) (add_le_add d f)
      intro y _ fail
      by_cases h : pass x y
      · right
        by_contra bad
        exact fail (Or.inr ⟨h,fun z hz h' => of_not_not fun ne => bad ⟨z,hz,ne,h'⟩⟩)
      exact Or.inl h
    rw [ρ.complement] at w
    linarith only [w]
  have l := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  change _ ≤ ρ.mean (recovered D j T)
  unfold recovered
  rw [ρ.linear_sum univ (fun x w => bit (located D j T w.1 w.2 x))]
  exact l

/-- Given few restrictions, choose the common q-set by smoothing. All
remaining randomness is in the two independent arrays of the batch. -/
theorem choose_tally (μ : Law B) (hc : C.Nonempty)
    (D : (P : Finset (Fin n)) → Fin n → (↥P → Fin n) → Finset (Fin n))
    (hn : 1 < n) (he : 0 < ε) (he1 : ε ≤ 1) (tiny : (n:ℝ)⁻¹ ≤ ε/2)
    (space : 5*(t+1) ≤ 4*n) (tq : t ≤ q)
    (train : t = ⌊(1-ε)*log (C.card:ℝ)/log (n:ℝ)⌋₊)
    (large : log (n:ℝ) < ε^2*log (C.card:ℝ))
    (few : 1/2 ≤ (Law.uniform (layer_ready (show t ≤ n by omega))).prob (fun P =>
      ((C.image (viewAt P)).card:ℝ) ≤ exp ((1-6*ε)*log (C.card:ℝ))))
    (size : ∀ P y a, (D P y a).card = ⌊(n:ℝ)^(1-ε)⌋₊)
    (rank : ∀ P y a, ∀ w ∈ D P y a, ∀ z ∉ D P y a,
      (Law.uniform hc).posterior (viewAt P) (atLabel y) a z ≤
      (Law.uniform hc).posterior (viewAt P) (atLabel y) a w)
    (smooth : ∀ trial : Fin n → Fin n → Finset (Fin n) → Sym n → ℝ,
      (∀ x z I, Queries {x,z} (trial x z I)) →
      (∀ x z I v, |trial x z I v| ≤ (n:ℝ)) →
      ∃ T : Finset (Fin n), T.card = q ∧ ∀ x z,
        |Cube.avg (powersetCard t T) (Nest.discrepancy μ (trial x z))| ≤ (n:ℝ)⁻¹)
    (count : 10^6 ≤ (m:ℝ)*ε^2)
    (no : (n:ℝ)*(2^m*(6*(n:ℝ)^(-ε))^⌈(m:ℝ)*ε/4⌉₊) ≤ 1/100) :
    ∃ T : Finset (Fin n), T.card = q ∧ ∃ ht : (powersetCard t T).Nonempty,
      n*(98/100) ≤ ((sample ht μ).batch hc m).mean (recovered D ⌈(m:ℝ)*ε/4⌉₊ T) := by
  obtain ⟨T,card,acc⟩ := smooth (voteTrial D (Law.uniform hc))
    (vote_queries D _) (vote_size D _)
  have ht : (powersetCard t T).Nonempty := powersetCard_nonempty.mpr (by omega)
  have predict (I : Finset (Fin n)) (h : I.card = t) (x : Fin n) (hx : x ∉ I) :
      ε ≤ voteMean D (Law.uniform hc) I x x := by
    subst h
    exact (top_predictable hc (by omega) hx he.le he1 hn train large few D size rank).le
  refine ⟨T,card,ht,tally_lower D ht hc he count no ?_⟩
  intro x hx
  exact voter_bounds D ht hc hn he1 tiny space size predict acc hx


/-- A finite form of the o(1) false-vote bound. The last two size
conditions hold for all sufficiently large n at fixed m and ε. -/
theorem false_votes_small (hn : 1 < n) (he : 0 < ε)
    (count : 10^6 ≤ (m:ℝ)*ε^2)
    (lg : (m:ℝ)+100 ≤ log (n:ℝ)) (six : 2*log 6 ≤ ε*log (n:ℝ)) :
    (n:ℝ)*(2^m*(6*(n:ℝ)^(-ε))^⌈(m:ℝ)*ε/4⌉₊) ≤ 1/100 := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn.le
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le one
  have lp := Real.log_nonneg one
  let r := ⌈(m:ℝ)*ε/4⌉₊
  have rc : (m:ℝ)*ε/4 ≤ (r:ℝ) := Nat.le_ceil _
  have base : log (6*(n:ℝ)^(-ε)) ≤ -(ε*log (n:ℝ))/2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow np]
    linarith only [six]
  have two : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change (n:ℝ)*(2^m*(6*(n:ℝ)^(-ε))^r) ≤ 1/100
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul np.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, one_div, Real.log_inv]
  linarith only [mul_le_mul_of_nonneg_left base (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right rc (mul_nonneg he.le lp),
    mul_le_mul_of_nonneg_right count lp, lp, lg,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

end Babai.Alt.Reading
end
