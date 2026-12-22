import Reduction.ReadBridge
import Reduction.ReadPlainPool
import Reduction.ReadPlainPinned

/-! §3. Small variance for arbitrary permutation generators. We use the same
probability estimate for an absolute difference here and two rows in §4.
The conjugated move belongs to the ball in the original alphabet. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
open Classical Slot
variable {n k a s : ℕ} {R r H : ℝ} {S : Finset (Perms n)}
  {μ : Law (ball S r)} {T W : Finset (Fin n)} {x y : Fin n}

lemma grid_price (h : Plain.Arena S R r k μ) :
    ((n:ℝ)^(6*k))⁻¹ + 2*exp (-(69/100 : ℝ)*k)*(10^14+10^14) ≤
      exp (-(k:ℝ)/100)^2 * exp (-(k:ℝ)/2) := by
  have kk : (1000000:ℝ) ≤ k := by exact_mod_cast h.low
  have np := h.toLarge.pos
  have low : ((n:ℝ)^(6*k))⁻¹ ≤ exp (-(69/100 : ℝ)*k) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_inv,log_pow,log_exp,
      Nat.cast_mul,Nat.cast_ofNat]
    linarith only [kk,mul_le_mul_of_nonneg_left h.toLarge.L (Nat.cast_nonneg (α:=ℝ) k)]
  have huge : (1:ℝ)+2*(10^14+10^14) ≤ exp ((17/100:ℝ)*k) := by
    have u : (101:ℝ) ≤ exp 100 := by linarith only [add_one_le_exp 100]
    have v := pow_le_pow_left₀ (show (0:ℝ) ≤ 101 by norm_num) u 8
    rw [← exp_nat_mul] at v
    exact le_trans (by norm_num : (1:ℝ)+2*(10^14+10^14) ≤ 101^8)
      (v.trans (exp_le_exp.mpr (by norm_num; linarith only [kk])))
  calc
    _ ≤ exp (-(69/100 : ℝ)*k) * (1+2*(10^14+10^14)) := by linarith only [low]
    _ ≤ exp (-(69/100 : ℝ)*k) * exp ((17/100:ℝ)*k) :=
      mul_le_mul_of_nonneg_left huge (exp_pos _).le
    _ = _ := by rw [sq,← exp_add,← exp_add,← exp_add];congr 1;ring

variable [NeZero n]

private lemma four_collisions (h : Plain.Arena S R r k μ) (ha : a ≤ Boot.first n)
    (x y : Fin n) (W : Finset (Fin n)) :
    (flat (Slot.Grid (Fin n) a 4)).prob
      (fun Q => ¬Slot.Good (fun i : Fin a × Fin 4 => Q i.1 i.2) x y W) ≤
      exp (-log (n:ℝ)/2) := by
  have cmp : (Fintype.card (Fin a × Fin 4):ℝ) ≤ Fintype.card (Site a) := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Slots,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  refine (flat_change (Equiv.curry _ _ _).symm (fun P => bit (¬ Slot.Good P x y W))).le.trans
    ((good_bound (Fin a × Fin 4) x y W).trans (le_trans ?_ (collision_rate h.toLarge ha)))
  exact mul_le_mul_of_nonneg_right
    (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) cmp 2)
      (mul_le_mul_of_nonneg_left cmp (by norm_num))) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- A common one-grid estimate for both uses of the pinning argument. -/
theorem single_grid_at {F : Test n a} {D : ℝ}
    (h : Plain.Arena S R r k μ) (ha : a ≤ Boot.first n)
    (hD : 0 < D)
    (sq : (flat (Slot.Grid (Fin n) a 4)).mean (fun Q =>
      ((flat (Pick a 4)).mean (fun I => Plain.gap μ F (view I Q)))^2) ≤
      D^2 * exp (-(k:ℝ)/2))
    (ref : ∀ P, Slot.Good P x y W → (randomPerm n).mean (F P) ≥ D)
    (nonpos : ∀ g ∈ ball S (2*R), Plain.Pins g T → g x = y →
      ∀ P : Listing n a, (∀ i, g (P i) = P i) → ∀ v ∈ ball S r, F P v ≤ 0) :
    (flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
      Plain.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y) ≤
      exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2) := by
  let e (Q : Slot.Grid (Fin n) a 4) := (flat (Pick a 4)).mean fun I => Plain.gap μ F (view I Q)
  have p : (flat (Slot.Grid (Fin n) a 4)).prob
      (fun Q => D ≤ |e Q|) ≤ exp (-(k:ℝ)/2) := by
    apply le_of_mul_le_mul_left _ (show 0 < D^2 by positivity)
    refine le_trans ?_ sq
    apply Law.markov _ (fun _ _ => sq_nonneg _)
    intro Q _ q
    exact (pow_le_pow_left₀ hD.le q 2).trans_eq (sq_abs _)
  refine (Law.split_le _ ?_).trans (add_le_add p (four_collisions h ha x y W))
  intro Q _ q
  by_cases d : Slot.Good (fun i : Fin a × Fin 4 => Q i.1 i.2) x y W
  · left
    apply le_abs.mpr
    right
    rw [le_neg]
    apply Law.cap
    intro I _
    have good : Slot.Good (view I Q) x y W :=
      d.pull (fun i => (i,I i)) fun _ _ c => congrArg Prod.fst c
    obtain ⟨g,hg,hpins,he⟩ := q
    have hp : Plain.Pins g T := fun z hz => hpins _ (mem_union_left _ hz)
    have fix (i : Fin a) : g (view I Q i) = view I Q i :=
      hpins _ (mem_union_right _ (mem_image_of_mem _ (mem_univ (i,I i))))
    have b := μ.cap (fun v => F (view I Q) v) 0 (nonpos g hg hp he _ fix)
    unfold Plain.gap
    linarith only [ref _ good,b]
  exact Or.inr d

/-- A uniform threshold for other pinning tests with bounded moments. -/
theorem single_grid {F : Test n a}
    (h : Plain.Arena S R r k μ) (ha : a ≤ Boot.first n)
    (sq : (flat (Slot.Grid (Fin n) a 4)).mean (fun Q =>
      ((flat (Pick a 4)).mean (fun I => Plain.gap μ F (view I Q)))^2) ≤
      ((n:ℝ)^(6*k))⁻¹ + 2*exp (-(69/100 : ℝ)*k) * (10^14+10^14))
    (ref : ∀ P, Slot.Good P x y W → (randomPerm n).mean (F P) ≥ exp (-(k:ℝ)/100))
    (nonpos : ∀ g ∈ ball S (2*R), Plain.Pins g T → g x = y →
      ∀ P : Listing n a, (∀ i, g (P i) = P i) → ∀ v ∈ ball S r, F P v ≤ 0) :
    (flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
      Plain.Edge S R (T ∪ univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y) ≤
      exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2) := by
  exact single_grid_at h ha (exp_pos _) (sq.trans (grid_price h)) ref nonpos

namespace Variance

omit [NeZero n] in
/-- The numerical margin for the mean absolute difference test. -/
lemma price (h : Plain.Arena S R r k μ) (budget : 100000*H ≤ (k:ℝ)) :
    ((n:ℝ)^(6*k))⁻¹ + 4*exp (-(69/100 : ℝ)*k) ≤
      exp (-101*H)^2 * exp (-(k:ℝ)/2) := by
  have d : -(k:ℝ)/100 ≤ -101*H := by
    linarith only [budget,Nat.cast_nonneg (α:=ℝ) k]
  refine le_trans ?_ ((grid_price h).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr d) 2) (exp_pos _).le))
  linarith only [exp_pos (-(69/100 : ℝ)*k)]

def fill (i : Fin (a+1)) (x : Fin n) (P : Listing n a) : Listing n (a+1) :=
  put x P ∘ Equiv.swap i 0

omit [NeZero n] in
private lemma fill_inj {P : Listing n a} (i : Fin (a+1)) (inj : Function.Injective P)
    (hx : x ∉ univ.image P) : Function.Injective (fill i x P) :=
  ((put_inj x P).mpr ⟨hx,inj⟩).comp (Equiv.swap i 0).injective

omit [NeZero n] in
private lemma fill_move (i : Fin (a+1)) (P : Listing n a) (x : Fin n) (v : Sym n) :
    move v (fill i x P) = fill i (v x) (move v P) := by
  change (move v (put x P)) ∘ Equiv.swap i 0 = _
  rw [put_move]
  rfl

def extend (g : Tuples n s → ℝ) (P : Listing n s) :=
  if h : Function.Injective P then g ⟨P,h⟩ else 0

omit [NeZero n] in
private lemma extend_move (g : Tuples n s → ℝ) (P : Listing n s)
    (hp : Function.Injective P) (v : Sym n) :
    extend g (move v P) = g (v • (⟨P,hp⟩ : Tuples n s)) := by
  rw [extend,dite_eq_left ((move_inj_iff v P).mpr hp)]
  rfl

def test (g : Tuples n (a+1) → ℝ) (i : Fin (a+1)) (H : ℝ) (x y : Fin n) : Test n a :=
  fun P v => |extend g (move v (fill i x P)) - extend g (move v (fill i y P))| - exp (-200*H)

omit [NeZero n] in
private lemma uses_test (g : Tuples n (a+1) → ℝ) (i : Fin (a+1)) (H : ℝ) (x y : Fin n) :
    Uses (test g i H x y) {x,y} := by
  intro P Q v w h e
  have eq : move v P = move w Q := funext h
  unfold test
  rw [fill_move,fill_move,fill_move,fill_move,eq,e x (by simp),e y (by simp)]

omit [NeZero n] in
private lemma test_unit (g : Tuples n (a+1) → ℝ) (unit : ∀ X, g X ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (a+1)) (hh : 10^4 ≤ H) (x y : Fin n) (P : Listing n a) (v : Sym n) :
    |test g i H x y P v| ≤ 1 := by
  have u (Q : Listing n (a+1)) : extend g Q ∈ Set.Icc (0:ℝ) 1 := by
    unfold extend
    split
    · exact unit _
    exact ⟨le_rfl,zero_le_one⟩
  let A := move v (fill i x P)
  let B := move v (fill i y P)
  have le : |extend g A-extend g B| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [(u A).1,(u B).2],by linarith only [(u A).2,(u B).1]⟩
  have ep : exp (-200*H) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hh])
  change |(|extend g A-extend g B|)-exp (-200*H)| ≤ 1
  exact abs_le.mpr ⟨by linarith only [ep,abs_nonneg (extend g A-extend g B)],
    by linarith only [le,exp_pos (-200*H)]⟩

omit [NeZero n] in
private lemma test_ref (g : Tuples n (a+1) → ℝ) (i : Fin (a+1))
    (signal : ∀ X Y : Tuples n (a+1), Replacement i X Y →
       exp (-101*H) ≤ (randomPerm n).mean
         (fun v => |g (v • X)-g (v • Y)| - exp (-200*H)))
    (xy : x ≠ y) (P : Listing n a) (h : Slot.Good P x y ∅) :
    exp (-101*H) ≤ (randomPerm n).mean (test g i H x y P) := by
  have p := fill_inj i h.inj h.left
  have q := fill_inj i h.inj h.right
  let X : Tuples n (a+1) := ⟨fill i x P,p⟩
  let Y : Tuples n (a+1) := ⟨fill i y P,q⟩
  have e : Replacement i X Y := by
    constructor
    · change fill i x P i ≠ fill i y P i
      simpa [fill,put] using xy
    intro j ne
    change put x P (Equiv.swap i 0 j) = put y P (Equiv.swap i 0 j)
    have nz : Equiv.swap i 0 j ≠ 0 := by
      intro eq
      exact ne ((Equiv.swap i 0).injective (eq.trans (Equiv.swap_apply_left i 0).symm))
    generalize u : Equiv.swap i 0 j = l at nz ⊢
    cases l using Fin.cases
    · exact (nz rfl).elim
    simp [put]
  refine (signal X Y e).trans_eq ?_
  apply Law.congr
  intro v _
  unfold test
  rw [extend_move _ _ p,extend_move _ _ q]

omit [NeZero n] in
private lemma test_nonpos (h : Plain.Arena S R r k μ) (g : Tuples n (a+1) → ℝ)
    (stable : ∀ w ∈ ball S (3*r), ∀ X, |g X - g (w • X)| ≤ exp (-200*H))
    (i : Fin (a+1)) (w : Perms n) (hw : w ∈ ball S (2*R)) (xy : w x = y)
    (P : Listing n a) (fixed : ∀ j, w (P j) = P j)
    (v : Perms n) (hv : v ∈ ball S r) : test g i H x y P v ≤ 0 := by
  let d := v*w*v⁻¹
  have dr : d ∈ ball S (3*r) :=
    ball_mono (by linarith only [h.start] : 2*R+2*r ≤ 3*r)
      (Plain.conjugate_length (by linarith only [h.base]) (by linarith only [h.rad]) hw hv)
  have act : move d (move v (fill i x P)) = move v (fill i y P) := by
    have u : move w (fill i x P) = fill i y P := by
      rw [fill_move,xy,show move w P = P from funext fixed]
    funext j
    change v (w (v.symm (v (fill i x P j)))) = v (fill i y P j)
    rw [Equiv.symm_apply_apply]
    exact congrArg v (congrFun u j)
  unfold test
  rw [← act]
  apply sub_nonpos.mpr
  let Z := move v (fill i x P)
  change |extend g Z - extend g (move d Z)| ≤ _
  by_cases p : Function.Injective Z
  · rw [extend_move _ _ p,extend,dite_eq_left p]
    exact stable d dr _
  rw [extend,dite_eq_right p,extend,dite_eq_right (mt (move_inj_iff d Z).mp p),sub_self,abs_zero]
  exact (exp_pos _).le

/-- The unit bound gives the exact second moment estimate in §3. -/
lemma second_moment (h : Plain.Arena S R r k μ) (ha : 100000*a ≤ 100001*k)
    (g : Tuples n (a+1) → ℝ) (unit : ∀ X, g X ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (a+1)) (hh : 10^4 ≤ H) (x y : Fin n) :
    (flat (Slot.Grid (Fin n) a 4)).mean (fun Q =>
      ((flat (Pick a 4)).mean (fun I => Plain.gap μ (test g i H x y) (view I Q)))^2) ≤
      ((n:ℝ)^(6*k))⁻¹ + 4*exp (-(69/100 : ℝ)*k) := by
  let F := test g i H x y
  have u : ∀ P v, |F P v| ≤ 1 := test_unit g unit i hh x y
  have c {U : Type} {D : Finset U} (ν : Law D) (p : U → Sym n) :
      cost2 F ν p ≤ 1 := by
    apply Law.cap
    intro P _
    apply Law.cap
    intro v _
    have l := pow_le_pow_left₀ (abs_nonneg _) (u P (p v)) 2
    rw [sq_abs,one_pow] at l
    exact l
  have extra : ({x,y} : Finset _).card ≤ 4 :=
    (card_insert_le x {y}).trans (by simp)
  have b : (1:ℝ) ≤ (n:ℝ)^10 := one_le_pow₀ h.toLarge.one.le
  have z := Plain.ReadPool.four_column_pool ({()} : Finset Unit)
    (fun _ => F) (fun _ => {x,y}) (fun _ => (1:ℝ))
    (fun _ _ => uses_test g i H x y) (fun _ _ => extra) (fun _ _ => u)
    (by simpa only [sum_singleton] using b) h.mix h.room (by have := h.low; omega) ha
  simp only [sum_singleton] at z
  rw [show 4*exp (-(69/100 : ℝ)*k) = 2*exp (-(69/100 : ℝ)*k)*(1+1) by ring]
  exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (c μ id) (c (randomPerm n) id)) (by positivity)) _)

/-- Assuming large variance, every pair is obstructed by a common set of
pins with the error needed for the four-column amplification. -/
theorem obstruction (h : Plain.Arena S R r k μ) (top : a+1 ≤ Boot.first n)
    (hh : 10^4 ≤ H) (budget : 100000*H ≤ (k:ℝ))
    (stride : 100000*(a+1) ≤ 100001*k) (size : ((a+1:ℕ):ℝ) ≤ exp (H/10))
    (g : Tuples n (a+1) → ℝ) (unit : ∀ X, g X ∈ Set.Icc (0:ℝ) 1)
    (stable : ∀ w ∈ ball S (3*r), ∀ X, |g X - g (w • X)| ≤ exp (-200*H))
    (large : exp (-100*H) < unif (fun X => (g X - unif g)^2))
    (x y : Fin n) (xy : x ≠ y) :
    (flat (Slot.Grid (Fin n) a 4)).prob (fun Q =>
      Plain.Edge S R (univ.image (fun i : Fin a × Fin 4 => Q i.1 i.2)) x y) ≤
      exp (-(k:ℝ)/2) + exp (-log (n:ℝ)/2) := by
  have room := (Nat.mul_le_mul_left 3 (top.trans (Boot.first_stage h.toLarge).top)).trans
    h.toLarge.spare
  obtain ⟨i,_,signal⟩ := variance_signal hh room size g unit large
  have q := single_grid_at (F:=test g i H x y) (T:=∅) h (by omega : a ≤ Boot.first n)
    (exp_pos (-101*H)) ((second_moment h (by omega) g unit i hh x y).trans (price h budget))
    (test_ref g i signal xy)
    (fun w hw _ he => test_nonpos h g stable i w hw he)
  simpa only [empty_union] using q

end Variance

/-- Lemma 3.6, lines 333–354. This proves the small variance of every
bounded almost invariant function on the injective tuples. -/
theorem variance_small (h : Plain.Arena S R r k μ) (top : s ≤ Boot.first n)
    (height : 10^4 ≤ H) (budget : 100000*H ≤ (k:ℝ))
    (stride : 100000*s ≤ 100001*k) (size : (s:ℝ) ≤ exp (H/10))
    (g : Tuples n s → ℝ) (unit : ∀ X, g X ∈ Set.Icc (0:ℝ) 1)
    (stable : ∀ w ∈ ball S (3*r), ∀ X, |g X - g (w • X)| ≤ exp (-200*H)) :
    unif (fun X => (g X - unif g)^2) ≤ exp (-100*H) := by
  cases s with
  | zero =>
    have b := variance_bridge (c:=0) (by omega) g unit (fun i => Fin.elim0 i)
    rw [mul_zero] at b
    exact b.trans (exp_pos _).le
  | succ a =>
    by_contra! large
    exact impossible_of_pools_empty (a:=a) h (by omega)
      (Variance.obstruction h top height budget stride size g unit stable large)

#print axioms single_grid_at
#print axioms single_grid
#print axioms variance_small
end Babai.Alt.Reading.Plain
end

