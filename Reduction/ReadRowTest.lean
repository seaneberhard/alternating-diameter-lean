import Reduction.ReadPool
import Reduction.ReadRow
import Reduction.ReadClosure
import Reduction.ReadVariance
import Reduction.ReadPinned

/-! §4. A hit in just one row. First integrate over the independent list,
so the row and four tested columns suffice for each fourth moment.
The product test itself only uses four extra labels in each summand. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Row
open Classical Slot Slot.Pair

variable {n a k : ℕ} {S : Finset (A n)} {r R p : ℝ}
    {ν : Law (ball S r)} {W T : Finset (Fin n)}
    {G H : Rel n (a+2)} {x y : Fin n}

/-- The first factor counts minus hits, the second rules out a plus hit. -/
def singleHit (G H : Rel n (a+2)) (W : Finset (Fin n)) (x y : Fin n) : Test n a :=
  fun P σ => Slot.Pair.hits G W x P σ * (1 - Slot.Pair.hits H W y P σ)

private def summand (G H : Rel n (a+2)) (x y : Fin n) (i : Fin n × Fin n) : Test n a :=
  fun P σ => (if i.2 = i.1 then flag G P x i.1 σ else 0) -
    flag G P x i.1 σ * flag H P y i.2 σ

private lemma expand (G H : Rel n (a+2)) (W : Finset (Fin n)) (x y : Fin n) :
    singleHit G H W x y =
      fun P σ => ∑ i ∈ W ×ˢ W, summand G H x y i P σ := by
  funext P σ
  rw [sum_product]
  unfold singleHit Slot.Pair.hits
  rw [sum_mul]
  apply sum_congr rfl
  intro z hz
  simp only [summand, sum_sub_distrib, ← mul_sum, sum_ite_eq', ite_eq_left hz,
    mul_sub, mul_one]

private lemma four_labels (G H : Rel n (a+2)) (x y : Fin n) (i : Fin n × Fin n) :
    Uses (summand G H x y i) {x,y,i.1,i.2} := by
  intro P Q σ τ eq h
  unfold summand flag
  rw [show move σ P = move τ Q from funext eq,
    h x (by simp), h y (by simp), h i.1 (by simp), h i.2 (by simp)]

private lemma unit_bound (G H : Rel n (a+2)) (x y : Fin n) (i : Fin n × Fin n)
    (P : Listing n a) (σ : Sym n) : |summand G H x y i P σ| ≤ 1 := by
  have l := flag_pos G P x i.1 σ
  have u := flag_le G P x i.1 σ
  have lo := mul_nonneg l (flag_pos H P y i.2 σ)
  have hi := mul_le_of_le_one_right l (flag_le H P y i.2 σ)
  unfold summand
  split <;> apply abs_le.mpr <;> constructor <;> linarith only [l,u,lo,hi]

private lemma compare_arena (h : Arena S R r k ν) : Compare ν Subtype.val := by
  intro U l F q b
  have c := h.low
  have m := h.room
  have d := (abs_le.mp (query_diff h.mix m (by omega : U.card ≤ k) q b)).2
  have u := mul_le_mul_of_nonneg_right (precision_lt (by omega : 1 ≤ k) (by omega : 2 ≤ n)).le
    ((randomPerm n).lower F 0 (fun v _ => b v))
  linarith only [d,u]

variable [NeZero n] {X : Type} {B : Finset X} {μ : Law B} {V : X → Sym n}

/-- The list is averaged *before* the row is exposed. For each fixed image
of this list, Compare.fourth tests the row and at most four columns, using
the available bound on the row size without a regularity assumption. -/
theorem row_fourth (cmp : Compare μ V) (hn : 10 ≤ n) (hp : 0 ≤ p)
    (cap : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (small : (W.card:ℝ)*p ≤ 1/10^10) (x : Fin n) :
    (lists n a).mean (fun P => μ.mean (fun u => Slot.Pair.hits H W x P (V u)^4)) ≤ 2*6^4 := by
  let f (P : Listing n a) (u : X) := tally W (target H P x) (V u) ^ 4
  have relabel (u : X) : (lists n a).mean (fun P => Slot.Pair.hits H W x P (V u)^4) =
      (lists n a).mean (fun P => f P u) := by
    simp_rw [hits_relabel]
    exact flat_shift _ (move_inj (V u)) (fun P => f P u)
  rw [Law.swap]
  simp_rw [relabel]
  rw [Law.swap]
  apply Law.cap
  intro P _
  have size (σ : Sym n) : ((target H P x σ).card : ℝ) ≤ 2*(15*p)*n :=
    (cap P (σ x)).trans_eq (by ring)
  refine (cmp.fourth hn (by positivity : 0 ≤ 15*p) W size (target_reads H P x)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold roomCost; positivity)
    (show roomCost W (15*p) ≤ 6 by unfold roomCost; linarith only [small]) 4) (by norm_num)

private lemma point_bound (u v : ℝ) :
    (u * (1-v))^2 ≤ u^4 + 4*(1+v^4) := by
  have b := fourth_add 1 (-v)
  linarith only [b, sq_nonneg (u^2 - (1-v)^2), sq_nonneg (u^2)]

theorem product_second (cmp : Compare μ V) (hn : 10 ≤ n) (hp : 0 ≤ p)
    (capG : ∀ Q z, ((row G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (small : (W.card:ℝ)*p ≤ 1/10^10) (x y : Fin n) :
    cost2 (singleHit G H W x y) μ V ≤ 10^14 := by
  let f (P : Listing n a) (u : X) :=
    Slot.Pair.hits G W x P (V u)^4 + 4*(1 + Slot.Pair.hits H W y P (V u)^4)
  refine (Law.mono _ (g:=fun P => μ.mean (f P)) (fun P _ =>
    μ.mono (fun u _ => point_bound (Slot.Pair.hits G W x P (V u)) (Slot.Pair.hits H W y P (V u))))).trans ?_
  unfold f
  simp only [Law.scale, Law.mean_add, Law.const]
  linarith only [row_fourth cmp hn hp capG small x, row_fourth cmp hn hp capH small y]

/-- Four-column comparison with both costs bounded using the fourth moments. -/
theorem row_pool (h : Arena S R r k ν) (ha : 100000*a ≤ 100001*k)
    (hp : 0 ≤ p) (capG : ∀ Q z, ((row G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (small : (W.card:ℝ)*p ≤ 1/10^10) (x y : Fin n) :
    (flat (Grid (Fin n) a 4)).mean (fun Q =>
      ((flat (Pick a 4)).mean (fun I => gap ν (singleHit G H W x y) (view I Q)))^2) ≤
    ((n:ℝ)^(6*k))⁻¹ + 2*exp (-(69/100 : ℝ)*k) * (10^14+10^14) := by
  have hn : 10 ≤ n := by have := h.room; have := h.low; omega
  have cost : ∑ _i ∈ W ×ˢ W, (1:ℝ) ≤ (n:ℝ)^10 := by
    rw [sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul, ← sq]
    have w : (W.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ W)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) w 2).trans
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by decide))
  have d (i : Fin n × Fin n) : ({x,y,i.1,i.2} : Finset _).card ≤ 4 := by
    have h1 := card_insert_le x {y,i.1,i.2}
    have h2 := card_insert_le y {i.1,i.2}
    have h3 := card_insert_le i.1 {i.2}
    rw [card_singleton] at h3
    omega
  have b := ReadPool.four_column_pool (W ×ˢ W) (summand G H x y)
    (fun i => {x,y,i.1,i.2}) (fun _ => 1) (fun i _ => four_labels G H x y i)
    (fun i _ => d i) (fun i _ => unit_bound G H x y i) cost h.mix h.room
    (by have := h.low; omega) ha
  dsimp only at b
  rw [← expand G H W x y] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (product_second (compare_arena h) hn hp capG capH small x y)
      (product_second (compare_perm n) hn hp capG capH small x y)) (by positivity)))

/- The lower bound on z from the size grid pays for the lower bound
required by the single-grid comparison. -/
omit [NeZero n] in
private lemma sufficient_signal (hk : 10000 ≤ k)
    (lower : exp (-(k:ℝ)/1000) ≤ (W.card:ℝ)*p) :
    exp (-(k:ℝ)/100) ≤ 1/10 * ((W.card:ℝ)*p) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ) ≤ 1/10))
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, Real.log_exp]
  have l : (10000:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [l, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

/-- The two-relation contradiction, with the same pinned set for every
ordered pair. Only the larger relation needs row and column bounds. -/
theorem pair_impossible (h : Arena S R r k ν)
    (ha : a ≤ Boot.first n) (stride : 100000*a ≤ 100001*k) (room : 2*(a+3) ≤ n)
    (hp : 0 ≤ p) (valid : ∀ Q, G Q → Function.Injective Q)
    (mass : p ≤ (lists n (a+2)).prob G)
    (rows : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (cols : ∀ Q z, ((col H Q z).card : ℝ) ≤ 30*p*n)
    (carry : Carries S r G H) (preserve : Preserved S R T W)
    (lower : exp (-(k:ℝ)/1000) ≤ (W.card:ℝ)*p) (small : (W.card:ℝ)*p ≤ 1/10^10)
    (few : 10*W.card ≤ n) (cost : (T.card:ℝ) ≤ 10^36*log (n:ℝ)) : False := by
  have rowsG (Q : Listing n a) (z : Fin n) : ((row G Q z).card : ℝ) ≤ 30*p*n :=
    (Nat.cast_le.mpr (card_le_card (rows_mono carry.sub Q z))).trans (rows Q z)
  have colsG (Q : Listing n a) (z : Fin n) : ((col G Q z).card : ℝ) ≤ 30*p*n := by
    have sub : col G Q z ⊆ col H Q z :=
      fun _ m => mem_col.mpr (carry.sub _ (mem_col.mp m))
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (cols Q z)
  refine impossible_of_pools (a:=a) h (by omega) few cost ?_
  intro x hx y hy d
  refine single_grid (F:=singleHit G H W x y) (W:=W) h ha
    (row_pool h stride hp rowsG rows small x y) ?_ ?_
  · intro P good
    exact (sufficient_signal (by have := h.low; omega) lower).trans
      (good_signal room hp valid mass colsG cols small good hx hy d)
  intro g hg fixed image P pinned v hv
  have e : Edge S R (T ∪ univ.image P) x y := by
    refine ⟨g, hg, ?_, image⟩
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact fixed z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact pinned i
  exact Closure.product_nonpos (zero_le_one.trans h.rad) (zero_le_one.trans h.base)
    h.start carry preserve e hv

/-- Direct interface to the sizes produced by the cyclic size grid.
Here d/n is the actual density of the inner relation. -/
theorem grid_impossible {d height : ℝ} (h : Arena S R r k ν)
    (ha : a ≤ Boot.first n) (stride : 100000*a ≤ 100001*k) (room : 2*(a+3) ≤ n)
    (hd : 1/30 ≤ d) (valid : ∀ Q, G Q → Function.Injective Q)
    (dens : (lists n (a+2)).prob G = d/n)
    (fibre : ∀ i Q, ((univ.filter fun z => H (Function.update Q i z)).card : ℝ) ≤ 30*d)
    (carry : Carries S r G H) (budget : 100000*height ≤ (k:ℝ))
    (preserve : Preserved S R T W) (few : (W.card:ℝ) ≤ n/10)
    (lower : exp (-4*height) ≤ W.card*(d/n)) (small : W.card*(d/n) ≤ 1/10^10)
    (cost : (T.card:ℝ) ≤ 10^36 * log (n:ℝ)) : False := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have reduce : 30*(d/n)*(n:ℝ) = 30*d := by rw [mul_assoc, div_mul_cancel₀ _ hn.ne']
  have rows (Q : Listing n a) (x : Fin n) : ((row H Q x).card:ℝ) ≤ 30*(d/n)*n := by
    rw [reduce]
    simpa only [row, arc, put, Fin.update_cons_zero] using fibre 0 (put x (put x Q))
  have cols (Q : Listing n a) (z : Fin n) : ((col H Q z).card:ℝ) ≤ 30*(d/n)*n := by
    rw [reduce]
    simpa only [col, arc, put, ← Fin.cons_update, Fin.update_cons_zero] using
      fibre (Fin.succ 0) (put z (put z Q))
  have low : exp (-(k:ℝ)/1000) ≤ (W.card:ℝ)*(d/n) := by
    refine le_trans (exp_le_exp.mpr ?_) lower
    linarith only [budget, Nat.cast_nonneg (α:=ℝ) k]
  have few' : 10*W.card ≤ n := by
    exact_mod_cast (show 10*(W.card:ℝ) ≤ n by linarith only [few])
  exact pair_impossible h ha stride room (div_nonneg (by linarith only [hd]) hn.le)
    valid dens.ge rows cols carry preserve low small few' cost

end Babai.Alt.Reading.Row
end
