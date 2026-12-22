import Reduction.ReadRowTest
import Reduction.ReadPlainPool
import Reduction.ReadPlainCompare
import Reduction.ReadPlainClosure
import Reduction.ReadPlainVariance
import Reduction.ReadPlainPinned

/-! §4. Distinguish two rows with the same pool for all moves. A
first hit in an unpinned column costs 60p under uniform relabelling.
For the other three factors we can afford the coarse moment estimate,
keeping the fourth moment below one as in the reading proof. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.Row
open Classical Slot Slot.Pair
open Babai.Alt.Reading.Row

variable {n a k : ℕ} {S : Finset (Perms n)} {r R p : ℝ}
    {ν : Law (ball S r)} {W T : Finset (Fin n)}
    {G H : Rel n (a+2)} {x y : Fin n}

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


variable {X : Type} {B : Finset X} {μ : Law B} {V : X → Sym n}

private lemma marked_fourth (cmp : Compare μ V) (hn : 10 ≤ n) (hp : 0 ≤ p)
    (cap : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (small : (W.card:ℝ)*p ≤ 1/10^10) (hx : x ∉ W) (P : Listing n a) :
    μ.mean (fun u => tally W (target H P x) (V u)^4) ≤ 1 := by
  let D := target H P x
  let marked (i : Fin n) (σ : Sym n) := bit (σ i ∈ D σ)
  have size (σ : Sym n) : ((D σ).card : ℝ) ≤ 2*(15*p)*n :=
    (cap P (σ x)).trans_eq (by ring)
  have first (i : Fin n) (hi : i ∈ W) : (randomPerm n).mean (marked i) ≤ 60*p := by
    have outside : i ∉ ({x} : Finset (Fin n)) := by
      intro eq
      exact hx ((mem_singleton.mp eq) ▸ hi)
    have m := Slot.Pair.extra (F:=fun _ => 1) (by rw [card_singleton]; omega)
      outside (fun _ _ _ => rfl) (fun _ => zero_le_one) (target_reads H P x) size
    simp only [one_mul,Law.const,mul_one] at m
    exact m.trans_eq (by ring)
  have cost : 2 * roomCost W (15*p) ^ 3 ≤ 2 * 6^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold roomCost; positivity)
      (show roomCost W (15*p) ≤ 6 by unfold roomCost; linarith only [small]) 3) (by norm_num)
  have term (i : Fin n) (hi : i ∈ W) :
      μ.mean (fun u => marked i (V u) * tally W D (V u)^3) ≤ 2 * 6^3 * (60*p) := by
    have r : Reads {i,x} D := fun σ τ e =>
      target_reads H P x σ τ (fun z h => e z (mem_insert_of_mem h))
    have q : Queries {i,x} (marked i) := by
      intro σ τ e
      unfold marked
      rw [r σ τ e,e i (mem_insert_self _ _)]
    have s : ({i,x} : Finset _).card + 3 ≤ 5 := by
      have u := card_insert_le i {x}
      rw [card_singleton] at u
      omega
    refine (cmp.moments hn (by positivity : 0 ≤ 15*p) W size q (fun _ => bit_pos _) r s).trans ?_
    exact mul_le_mul cost (first i hi) (Law.lower _ _ _ (fun _ _ => bit_pos _)) (by norm_num)
  have split (σ : Sym n) : tally W D σ ^ 4 = ∑ i ∈ W, marked i σ * tally W D σ ^ 3 := by
    rw [pow_succ', ←sum_mul]
    rfl
  change μ.mean (fun u => tally W D (V u)^4) ≤ 1
  simp_rw [split]
  rw [μ.linear_sum W (fun i u => marked i (V u) * tally W D (V u)^3)]
  refine (sum_le_sum term).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [small]

variable [NeZero n]

/-- Average the list before exposing the row and the four columns. -/
theorem row_fourth (cmp : Compare μ V) (hn : 10 ≤ n) (hp : 0 ≤ p)
    (cap : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (small : (W.card:ℝ)*p ≤ 1/10^10) (hx : x ∉ W) :
    (lists n a).mean (fun P => μ.mean (fun u => Slot.Pair.hits H W x P (V u)^4)) ≤ 1 := by
  let f (P : Listing n a) (u : X) := tally W (target H P x) (V u) ^ 4
  have relabel (u : X) : (lists n a).mean (fun P => Slot.Pair.hits H W x P (V u)^4) =
      (lists n a).mean (fun P => f P u) := by
    simp_rw [hits_relabel]
    exact flat_shift _ (move_inj (V u)) (fun P => f P u)
  rw [Law.swap]
  simp_rw [relabel]
  rw [Law.swap]
  exact Law.cap _ _ _ (fun P _ => marked_fourth cmp hn hp cap small hx P)

private lemma point_bound (u v : ℝ) (hv : 0 ≤ v) :
    (u * (1-v))^2 ≤ u^4 + 1 + v^4 := by
  have b : (1-v)^4 ≤ 1+v^4 := by
    rcases le_total v 1 with a|a
    · exact (pow_le_one₀ (sub_nonneg.mpr a) (by linarith only [hv]) :
        (1-v)^4 ≤ 1).trans (le_add_of_nonneg_right (by positivity))
    have c := pow_le_pow_left₀ (sub_nonneg.mpr a) (show v-1 ≤ v by linarith) 4
    linarith only [c]
  linarith only [b,sq_nonneg (u^2 - (1-v)^2),sq_nonneg (u^2),sq_nonneg (v^2)]

theorem product_second (cmp : Compare μ V) (hn : 10 ≤ n) (hp : 0 ≤ p)
    (capG : ∀ Q z, ((row G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (small : (W.card:ℝ)*p ≤ 1/10^10) (hx : x ∉ W) (hy : y ∉ W) :
    cost2 (singleHit G H W x y) μ V ≤ 4 := by
  let f (P : Listing n a) (u : X) :=
    Slot.Pair.hits G W x P (V u)^4 + 1 + Slot.Pair.hits H W y P (V u)^4
  refine (Law.mono _ (g:=fun P => μ.mean (f P)) (fun P _ =>
    μ.mono (fun u _ => point_bound (Slot.Pair.hits G W x P (V u)) (Slot.Pair.hits H W y P (V u))
      (Slot.Pair.hits_pos H W y P (V u))))).trans ?_
  unfold f
  simp only [Law.mean_add, Law.const]
  linarith only [row_fourth cmp hn hp capG small hx, row_fourth cmp hn hp capH small hy]

/-- Four-column comparison with both costs bounded using the fourth moments. -/
theorem row_pool (h : Plain.Arena S R r k ν) (ha : 100000*a ≤ 100001*k)
    (hp : 0 ≤ p) (capG : ∀ Q z, ((row G Q z).card : ℝ) ≤ 30*p*n)
    (capH : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (small : (W.card:ℝ)*p ≤ 1/10^10) (hx : x ∉ W) (hy : y ∉ W) :
    (flat (Slot.Grid (Fin n) a 4)).mean (fun Q =>
      ((flat (Pick a 4)).mean (fun I => Plain.gap ν (singleHit G H W x y) (view I Q)))^2) ≤
    ((n:ℝ)^(6*k))⁻¹ + 2*exp (-(69/100 : ℝ)*k) * (4+4) := by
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
  have b := Plain.ReadPool.four_column_pool (W ×ˢ W) (summand G H x y)
    (fun i => {x,y,i.1,i.2}) (fun _ => 1) (fun i _ => four_labels G H x y i)
    (fun i _ => d i) (fun i _ => unit_bound G H x y i) cost h.mix h.room
    (by have := h.low; omega) ha
  dsimp only at b
  rw [← expand G H W x y] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (product_second (Plain.Pair.compare_arena h) hn hp capG capH small hx hy)
      (product_second (compare_perm n) hn hp capG capH small hx hy)) (by positivity)))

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
theorem pair_impossible (h : Plain.Arena S R r k ν)
    (ha : a ≤ Boot.first n) (stride : 100000*a ≤ 100001*k) (room : 2*(a+3) ≤ n)
    (hp : 0 ≤ p) (valid : ∀ Q, G Q → Function.Injective Q)
    (mass : p ≤ (lists n (a+2)).prob G)
    (rows : ∀ Q z, ((row H Q z).card : ℝ) ≤ 30*p*n)
    (cols : ∀ Q z, ((col H Q z).card : ℝ) ≤ 30*p*n)
    (carry : Plain.Carries S r G H) (preserve : Plain.Preserved S R T W)
    (lower : exp (-(k:ℝ)/1000) ≤ (W.card:ℝ)*p) (small : (W.card:ℝ)*p ≤ 1/10^10)
    (few : 10*W.card ≤ n) (cost : (T.card:ℝ) ≤ 10^36*log (n:ℝ)) : False := by
  have rowsG (Q : Listing n a) (z : Fin n) : ((row G Q z).card : ℝ) ≤ 30*p*n :=
    (Nat.cast_le.mpr (card_le_card (rows_mono carry.sub Q z))).trans (rows Q z)
  have colsG (Q : Listing n a) (z : Fin n) : ((col G Q z).card : ℝ) ≤ 30*p*n := by
    have sub : col G Q z ⊆ col H Q z :=
      fun _ m => mem_col.mpr (carry.sub _ (mem_col.mp m))
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (cols Q z)
  refine Plain.impossible_of_pools (a:=a) h (by omega) few cost ?_
  intro x hx y hy d
  let F := singleHit G H W x y
  let e (Q : Slot.Grid (Fin n) a 4) := (flat (Pick a 4)).mean fun I => Plain.gap ν F (view I Q)
  have sig : exp (-(k:ℝ)/100) ≤ 8/10 * ((W.card:ℝ)*p) := by
    linarith only [sufficient_signal (by have := h.low; omega) lower,
      show 0 ≤ (W.card:ℝ)*p by positivity]
  have pbad : (flat (Slot.Grid (Fin n) a 4)).prob
      (fun Q => 8/10 * ((W.card:ℝ)*p) ≤ |e Q|) ≤ exp (-(k:ℝ)/2) := by
    apply le_of_mul_le_mul_left _ (show 0 < exp (-(k:ℝ)/100)^2 by positivity)
    have sq := row_pool h stride hp rowsG rows small hx hy
    refine le_trans ?_ (sq.trans (le_trans ?_ (Plain.grid_price h)))
    · apply Law.markov _ (fun _ _ => sq_nonneg _)
      intro Q _ q
      exact (pow_le_pow_left₀ (exp_pos _).le (sig.trans q) 2).trans_eq (sq_abs _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  refine (Law.split_le _ ?_).trans (add_le_add pbad (pool_exception h.toLarge ha x y W))
  intro Q _ q
  by_cases good : GoodPool Q x y W
  · left
    apply le_abs.mpr
    right
    rw [le_neg]
    have ref := pool_signal room hp valid mass colsG cols small good hx hy d
    have bad : (flat (Pick a 4)).mean (fun I => ν.mean (F (view I Q))) ≤ 0 := by
      apply Law.cap
      intro I _
      apply Law.cap
      intro v hv
      obtain ⟨g,hg,hpins,he⟩ := q
      have pin : Plain.Edge S R (T ∪ univ.image (view I Q)) x y := by
        refine ⟨g,hg,?_,he⟩
        intro z hz
        rcases mem_union.mp hz with hz|hz
        · exact hpins z (mem_union_left _ hz)
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact hpins _ (mem_union_right _ (mem_image_of_mem _ (mem_univ (i,I i))))
      exact Plain.Closure.product_nonpos (zero_le_one.trans h.rad) (zero_le_one.trans h.base)
        h.start carry preserve pin hv
    unfold e Plain.gap
    rw [Law.mean_sub]
    change 8/10 * ((W.card:ℝ)*p) ≤ (flat (Pick a 4)).mean
      (fun I => (randomPerm n).mean (F (view I Q))) at ref
    linarith only [ref,bad]
  exact Or.inr good

/-- Direct interface to the sizes produced by the cyclic size grid.
Here d/n is the actual density of the inner relation. -/
theorem grid_impossible {d height : ℝ} (h : Plain.Arena S R r k ν)
    (ha : a ≤ Boot.first n) (stride : 100000*a ≤ 100001*k) (room : 2*(a+3) ≤ n)
    (hd : 1/30 ≤ d) (valid : ∀ Q, G Q → Function.Injective Q)
    (dens : (lists n (a+2)).prob G = d/n)
    (fibre : ∀ i Q, ((univ.filter fun z => H (Function.update Q i z)).card : ℝ) ≤ 30*d)
    (carry : Plain.Carries S r G H) (budget : 100000*height ≤ (k:ℝ))
    (preserve : Plain.Preserved S R T W) (few : (W.card:ℝ) ≤ n/10)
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

#print axioms grid_impossible

end Babai.Alt.Reading.Plain.Row
end


