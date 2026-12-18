import Reduction.Groups

noncomputable section -- Babai.SlotRate
/-! Amplification and total number of independent labels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot

def trials (n k : ℕ) := 20 + ⌈10*log (n:ℝ) / k⌉₊

variable (hn : Large n)
include hn

lemma small_power (h : a ≤ 100000000) : log (n:ℝ)^a ≤ n := by
  have l := hn.plus
  rw [← log_le_log_iff (by positivity) hn.pos,Real.log_pow]
  exact (mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ 10^8 by
    exact_mod_cast (by norm_num;omega : a ≤ 10^8)) (zero_le_one.trans hn.ll)).trans hn.small

lemma first_bound (h : a ≤ first n) : (a:ℝ) ≤ 10^27*log (n:ℝ) := by
  refine (Nat.cast_le.mpr h).trans ?_
  have l := hn.plus
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10^26*log (n:ℝ))).le.trans
    (by linarith only [hn.L])

variable (hk : 100 ≤ k)
include hk

omit hn in
lemma trial_number : 10*log (n:ℝ) ≤ (trials n k:ℝ)*k := by
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [← div_le_iff₀ hp]
  apply (Nat.le_ceil _).trans
  exact Nat.cast_le.mpr (Nat.le_add_left _ _)

lemma trial_cost (ht : k ≤ first n) (ha : a ≤ 2*k) :
    (trials n k:ℝ)*a*65536 ≤ 10^36 * log (n:ℝ) := by
  have kn := first_bound hn ht
  have l := hn.plus
  have p : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h : (trials n k:ℝ) ≤ 10*log (n:ℝ)/k+21 := by
    rw [trials,Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*log (n:ℝ)/k)]
  rw [←sub_le_iff_le_add,le_div_iff₀ p] at h
  linarith only [h,kn,l,mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ 2*k by exact_mod_cast ha)
    (Nat.cast_nonneg (α:=ℝ) (trials n k))]

lemma boosted {p : ℝ} (hp : 0 ≤ p)
    (ha : p ≤ ((2:ℝ)^k)⁻¹ + exp (-(log (n:ℝ))/2)) :
    (n:ℝ)^2 * p^(trials n k) < 1 := by
  have kk : 100 ≤ (k:ℝ) := by exact_mod_cast hk
  have m := min_le_left (k:ℝ) (log (n:ℝ))
  have r := min_le_right (k:ℝ) (log (n:ℝ))
  let u := min (k:ℝ) (log (n:ℝ))
  have c : 100 ≤ u := le_min kk (by linarith only [hn.L])
  have e : ((2:ℝ)^k)⁻¹ ≤ exp (-u/2) := by
    rw [← Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_inv,Real.log_pow,log_exp]
    linarith only [m,mul_le_mul_of_nonneg_left Lengths.log_two_low (Nat.cast_nonneg (α:=ℝ) k)]
  have f : p ≤ exp (-u/3) := by
    refine (ha.trans (add_le_add e (Real.exp_le_exp.mpr (show -log (n:ℝ)/2 ≤ -u/2 by linarith only [r])))).trans ?_
    rw [←two_mul,← Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_mul
      (by norm_num) (exp_pos _).ne',log_exp,log_exp]
    linarith only [c,Lengths.log_two_high]
  have q : 10*log (n:ℝ) ≤ (trials n k:ℝ)*u := by
    unfold u
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min (trial_number hk) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 10 ≤ trials n k by unfold trials;omega)) hn.plus.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp f (trials n k)) (sq_nonneg (n:ℝ))) ?_
  rw [← Real.exp_nat_mul,← Real.log_lt_log_iff (by have := hn.pos;positivity) one_pos,
    Real.log_one,Real.log_mul (by have := hn.pos;positivity) (exp_pos _).ne',
    log_pow,log_exp,Nat.cast_ofNat]
  linarith only [q,hn.plus]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotFlat
/-! Uniform averages on finite types and exchange of independent inputs. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

abbrev flat (X : Type) [Fintype X] [Nonempty X] : Law (univ : Finset X) :=
  Law.uniform univ_nonempty

lemma flat_mean (f : X → ℝ) : (flat X).mean f = unif f := by
  change ((univ : Finset X).card:ℝ)⁻¹ * ∑ x, f x = _
  rw [card_univ]
  rfl

lemma flat_count (p : X → Prop) [DecidablePred p] :
    (flat X).prob p = ((univ.filter p).card:ℝ) / Fintype.card X := by
  rw [Law.prob,flat_mean,unif,bit_sum,div_eq_inv_mul]

lemma flat_point (x : X) : (flat X).prob (fun y => y = x) = (Fintype.card X:ℝ)⁻¹ := by
  rw [flat_count,show univ.filter (fun y => y = x) = {x} by ext;simp,card_singleton,Nat.cast_one,one_div]

lemma flat_shift (v : X → X) (h : Function.Injective v) (f : X → ℝ) :
    (flat X).mean (fun x => f (v x)) = (flat X).mean f :=
  Law.reindex_uniform univ_nonempty v (fun _ _ => mem_univ _) h.injOn _

lemma flat_pair (v : X × Y → X × Y) (h : Function.Injective v) (f : X → Y → ℝ) :
    (flat X).mean (fun x => (flat Y).mean fun y => f (v (x,y)).1 (v (x,y)).2) =
      (flat X).mean (fun x => (flat Y).mean (f x)) := by
  have e := Law.reindex_uniform ((univ_nonempty (α:=X)).product (univ_nonempty (α:=Y))) v
    (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) h.injOn
    (fun p => f p.1 p.2)
  rw [Law.uniform_pair,Law.uniform_pair] at e
  exact e

lemma flat_product (f : Fin a → X → ℝ) :
    (flat (Fin a → X)).mean (fun u => ∏ i, f i (u i)) = ∏ i, (flat X).mean (f i) := by
  have e : Babai.pool (univ : Finset X) a = univ := by ext;simp [pool_mem]
  have h := Law.uniform_product univ_nonempty f
  change ((pool (univ : Finset X) a).card:ℝ)⁻¹ *
    (∑ u ∈ pool (univ : Finset X) a, ∏ i, f i (u i)) = _ at h
  rw [e] at h
  exact h

lemma flat_iid (p : Fin a → X → Prop) :
    (flat (Fin a → X)).prob (fun u => ∀ i, p i (u i)) = ∏ i, (flat X).prob (p i) := by
  simp_rw [Law.prob,bit_all]
  exact flat_product (fun i x => bit (p i x))

lemma sq_mean {U : Type} {D : Finset U} (ν : Law D) (f : U → ℝ) :
    (ν.mean f)^2 = ν.mean (fun x => ν.mean (fun y => f x*f y)) := by
  simp_rw [Law.scale]
  simp_rw [mul_comm _ (ν.mean f)]
  rw [Law.scale,sq]

lemma square {U : Type} {D : Finset U} (ν : Law D) (f : U → ℝ) :
    (ν.mean f)^2 ≤ ν.mean (fun x => (f x)^2) := by
  have p := ν.lower (fun x => (f x)^2-2*(ν.mean f)*f x+(ν.mean f)^2) 0
    (fun x _ => by linarith only [sq_nonneg (f x-ν.mean f)])
  rw [ν.mean_add,ν.mean_sub,ν.scale,ν.const] at p
  linarith only [p]

lemma abs_cap {U : Type} {D : Finset U} (ν : Law D) {f : U → ℝ}
    (h : ∀ x ∈ D, |f x| ≤ L) : |ν.mean f| ≤ L :=
  abs_le.mpr ⟨ν.lower f _ (fun _ hx => (abs_le.mp (h _ hx)).1),
    ν.cap f _ (fun _ hx => (abs_le.mp (h _ hx)).2)⟩

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotCoin
/-! Independent-label collisions and encounters with a distinguished set. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable {I : Type} [Fintype I] [DecidableEq I] [NeZero n]

lemma flat_fresh (i : I) (f : (I → Fin n) → ℝ) :
    (flat (I → Fin n)).mean (fun P => (flat (Fin n)).mean fun x =>
      f (Function.update P i x)) = (flat (I → Fin n)).mean f := by
  let v (u : (I → Fin n) × Fin n) := (Function.update u.1 i u.2,u.1 i)
  have e : Function.Involutive v := by rintro ⟨p,x⟩;simp [v]
  have z := flat_pair v e.injective (fun P _ => f P)
  simp only [v,Law.const] at z
  exact z

lemma flat_coordinate (i : I) (f : Fin n → ℝ) :
    (flat (I → Fin n)).mean (fun P => f (P i)) = (flat (Fin n)).mean f := by
  rw [← flat_fresh i]
  simp only [Function.update_self,Law.const]

lemma collision (i j : I) :
    (flat (I → Fin n)).prob (fun P => P i = P j ∧ i ≠ j) ≤ (n:ℝ)⁻¹ := by
  by_cases e : i = j
  · simp only [e,ne_eq,not_true_eq_false,and_false,Law.prob,bit_no (show ¬ False from id),
      Law.const]
    positivity
  rw [Law.prob,← flat_fresh i]
  apply Law.cap
  intro P _
  simp only [Function.update_self,Function.update_of_ne (Ne.symm e),e,ne_eq,not_false_eq_true,and_true]
  exact (flat_point (P j)).le.trans_eq (by rw [Fintype.card_fin])

lemma noninjective (n : ℕ) [NeZero n] (I : Type) [Fintype I] [DecidableEq I] :
    (flat (I → Fin n)).prob (fun P => ¬Function.Injective P) ≤
    (Fintype.card I:ℝ)^2 * (n:ℝ)⁻¹ := by
  refine ((flat (I → Fin n)).union_bound univ
    (fun p : I × I => fun P => P p.1 = P p.2 ∧ p.1 ≠ p.2) ?_
    (fun i _ => collision _ _)).trans_eq ?_
  · intro P _ h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨x,y,e,c⟩ := h
    exact ⟨(x,y),mem_univ _,e,c⟩
  rw [card_univ,Fintype.card_prod,Nat.cast_mul,sq]

lemma hit_label (I : Type) [Fintype I] [DecidableEq I] (x : Fin n) :
    (flat (I → Fin n)).prob (fun P => x ∈ univ.image P) ≤
      Fintype.card I * (n:ℝ)⁻¹ := by
  rw [←card_univ]
  refine Law.union_bound _ univ (fun i P => P i = x) (fun _ _ h => mem_image.mp h) ?_
  intro i _
  rw [Law.prob,flat_coordinate i (fun y => bit (y=x))]
  exact (flat_point x).le.trans_eq (by rw [Fintype.card_fin])

lemma cross_labels (I : Type) [Fintype I] [DecidableEq I] (W : Finset (Fin n)) :
    (flat (I → Fin n)).prob (fun P => W.card < 2*(W ∩ univ.image P).card) ≤
      2*(Fintype.card I:ℝ)*(n:ℝ)⁻¹ := by
  let ν := flat (I → Fin n)
  rcases W.eq_empty_or_nonempty with e|ne
  · rw [e]
    simp only [card_empty,empty_inter,mul_zero,lt_self_iff_false,Law.prob,bit_no
      (show ¬ False from id),Law.const]
    positivity
  have p : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  have h := ν.markov (f:=fun P => 2*((W.filter fun x => x ∈ univ.image P).card:ℝ))
    (P:=fun P => W.card < 2*(W ∩ univ.image P).card) (r:=W.card)
    (fun _ _ => by positivity) (fun P _ c => by
      rw [show W.filter (fun x => x ∈ univ.image P) = W ∩ univ.image P by ext;simp]
      exact_mod_cast c.le)
  rw [ν.scale,ν.mean_count W (fun x P => x ∈ univ.image P)] at h
  have b := sum_le_card_nsmul W _ _ (fun x _ => hit_label I x)
  rw [nsmul_eq_mul] at b
  apply le_of_mul_le_mul_left _ p
  exact h.trans ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotGrid
/-! A grid of independent labels, one slot sampled in each row. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable {X : Type} [Fintype X] [Nonempty X]
abbrev Grid (X : Type) (a b : ℕ) := Fin a → Fin b → X
abbrev Pick (a b : ℕ) := Fin a → Fin b

def view (I : Pick a b) (Q : Grid X a b) := fun i => Q i (I i)
def splice (J : Finset (Fin a)) (x y : Fin a → X) : Fin a → X :=
  fun i => if i ∈ J then x i else y i
def shared (I J : Pick a b) := univ.filter fun i => I i = J i

def exchange (I : Pick a b) (D : Finset (Fin a))
    (u : Grid X a b × (Fin a → X)) : Grid X a b × (Fin a → X) :=
  (fun i j => if i ∉ D ∧ I i = j then u.2 i else u.1 i j,splice D u.2 (view I u.1))

omit [Fintype X] [Nonempty X] in
lemma exchange_inj (I : Pick a b) (D : Finset (Fin a)) :
    Function.Injective (exchange (X:=X) I D) := by
  suffices Function.Involutive (exchange (X:=X) I D) from this.injective
  rintro ⟨x,y⟩
  refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_)
  · by_cases h : i ∈ D
    · simp [exchange,h]
    by_cases e : I i = j
    · subst j;simp [exchange,splice,h,view]
    simp [exchange,h,e]
  by_cases h : i ∈ D <;> simp [exchange,splice,view,h]

lemma marginal_view (I : Pick a b) (f : (Fin a → X) → ℝ) :
    (flat (Grid X a b)).mean (fun Q => f (view I Q)) = (flat (Fin a → X)).mean f := by
  have e := flat_pair _ (exchange_inj I ∅) (fun Q (_ : Fin a → X) => f (view I Q))
  have h (Q : Grid X a b) (P : Fin a → X) : view I (exchange I ∅ (Q,P)).1 = P := by
    funext i
    simp [view,exchange]
  simp_rw [h,Law.const] at e
  exact e.symm

lemma joint_view (I J : Pick a b) (f g : (Fin a → X) → ℝ) :
    (flat (Grid X a b)).mean (fun Q => f (view I Q)*g (view J Q)) =
      (flat (Grid X a b)).mean (fun Q => f (view I Q)*
        (flat (Fin a → X)).mean (fun P => g (splice (shared I J) (view I Q) P))) := by
  have e := flat_pair _ (exchange_inj J (shared I J))
    (fun Q (_ : Fin a → X) => f (view I Q)*g (view J Q))
  have h (Q : Grid X a b) (P : Fin a → X) :
      view I (exchange J (shared I J) (Q,P)).1 = view I Q := by
    funext i
    by_cases a : I i = J i
    · simp [exchange,view,shared,a]
    simp [exchange,view,shared,a,Ne.symm a]
  have p (Q : Grid X a b) (P : Fin a → X) :
      view J (exchange J (shared I J) (Q,P)).1 = splice (shared I J) (view I Q) P := by
    funext i
    by_cases a : I i = J i <;> simp [exchange,view,splice,shared,a]
  simp_rw [h,p,Law.scale,Law.const] at e
  exact e.symm

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotTerms
/-! After averaging the unused slots, only the shared images and a bounded number of other images remain. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

abbrev Listing (n a : ℕ) := Fin a → Fin n
abbrev Test (n a : ℕ) := Listing n a → Sym n → ℝ

def Uses (F : Test n a) (T : Finset (Fin n)) :=
  ∀ (P Q : Listing n a) (v w : Sym n), (∀ i, v (P i) = w (Q i)) → (∀ x ∈ T, v x = w x) → F P v = F Q w

variable [NeZero n]
def averaged (F : Test n a) (D : Finset (Fin a)) (x : Listing n a) (v : Sym n) :=
  (flat (Listing n a)).mean fun y => F (splice D x y) v

lemma Uses.query {F : Test n a} (h : Uses F T) (D : Finset (Fin a)) (x : Listing n a) :
    Queries (D.image x ∪ T) (averaged F D x) := by
  intro v w eq
  let s (P : Listing n a) := fun i => w.symm (v (P i))
  have inj : Function.Injective s := by
    intro P Q e
    exact funext fun i => v.injective (w.symm.injective (congrFun e i))
  unfold averaged
  refine Eq.trans ?_ (flat_shift s inj (fun P => F (splice D x P) w))
  apply Law.congr
  intro P _
  apply h
  · intro i
    by_cases a : i ∈ D
    · simp only [splice,a,↓reduceIte]
      exact eq _ (mem_union_left _ (mem_image_of_mem _ a))
    simp [splice,s,a]
  exact fun y hy => eq _ (mem_union_right _ hy)

def gap (μ : Law B) (F : Test n a) (P : Listing n a) :=
  μ.mean (fun g => F P g.val) - (randomPerm n).mean (F P)

def Controlled (μ : Law B) (F : Test n a) (k : ℕ) (M : ℝ) : Prop :=
  (∀ P, |gap μ F P| ≤ 2*M) ∧ ∀ D : Finset (Fin a), D.card < k-6 → ∀ P,
    |(flat (Listing n a)).mean (fun Q => gap μ F (splice D P Q))| ≤ precision n k * (2*M)

lemma Uses.control {F : Test n a} (h : Uses F T) (c : T.card ≤ 6)
    (hn : k+2 ≤ n) (law : μ.Mixes (Tuples n k) (precision n k)) (l : ∀ P v, |F P v| ≤ L) :
    Controlled μ F k L := by
  constructor
  · intro P
    unfold gap
    exact (abs_sub _ _).trans ((add_le_add (abs_cap μ (fun x _ => l P x.val))
      (abs_cap (randomPerm n) (fun x _ => l P x))).trans_eq (two_mul _).symm)
  intro D d P
  simp only [gap,Law.mean_sub]
  rw [Law.swap _ μ,Law.swap _ (randomPerm n)]
  have size : (D.image P ∪ T).card ≤ k := by
    have b := card_union_le (D.image P) T
    have y : (D.image P).card ≤ D.card := card_image_le
    omega
  exact query_error law hn size (h.query D P) (by unfold precision;positivity)
    (fun v => abs_cap _ (fun Q _ => l _ v))

lemma Controlled.weaken {F : Test n a} (h : Controlled μ F k L) (le : L ≤ R) :
    Controlled μ F k R := by
  have q : 0 ≤ precision n k := by unfold precision;positivity
  exact ⟨fun P => (h.1 P).trans (by gcongr),
    fun D d P => (h.2 D d P).trans (by gcongr)⟩

lemma Controlled.sum {I : Type} (U : Finset I) (f : I → Test n a)
    (h : ∀ i ∈ U, Controlled μ (f i) k L) :
    Controlled μ (fun P v => ∑ i ∈ U, f i P v) k (U.card*L) := by
  have eq (P : Listing n a) :
      gap μ (fun P v => ∑ i ∈ U, f i P v) P = ∑ i ∈ U, gap μ (f i) P := by
    unfold gap
    rw [μ.linear_sum U (fun i g => f i P g.val),(randomPerm n).linear_sum U (fun i v => f i P v),
      sum_sub_distrib]
  constructor
  · intro P
    rw [eq]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun i hi =>
      (h i hi).1 P)).trans_eq (by rw [nsmul_eq_mul];ring))
  intro D d P
  simp_rw [eq]
  rw [Law.linear_sum _ U (fun i Q => gap μ (f i) (splice D P Q))]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun i hi =>
    (h i hi).2 D d P)).trans_eq (by rw [nsmul_eq_mul];ring))

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotOverlap
/-! Overlaps in two samples from the same grid have an exponential tail. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable [NeZero b]

lemma match_count (I : Pick a b) (D : Finset (Fin a)) :
    (flat (Pick a b)).prob (fun J => D ⊆ shared I J) = ((b:ℝ)^D.card)⁻¹ := by
  let f (i : Fin a) (j : Fin b) := i ∈ D → j = I i
  have eq : (fun J => D ⊆ shared I J) = (fun J : Pick a b => ∀ i, f i (J i)) := by
    ext J
    exact ⟨fun h i hi => (mem_filter.mp (h hi)).2.symm,
      fun h i hi => mem_filter.mpr ⟨mem_univ _,(h i hi).symm⟩⟩
  rw [eq,flat_iid f]
  have p : ∏ i, (flat (Fin b)).prob (f i) = ∏ i ∈ D, (flat (Fin b)).prob (f i) := by
    symm
    apply prod_subset (subset_univ _)
    intro i _ hi
    have e : f i = fun _ => True := by ext;simp [f,hi]
    rw [e,Law.prob]
    simp only [bit_yes trivial,Law.const]
  rw [p,show ((b:ℝ)^D.card)⁻¹ = ∏ _ ∈ D, (b:ℝ)⁻¹ by rw [prod_const,inv_pow]]
  refine prod_congr rfl fun i hi => ?_
  rw [show f i = fun j => j = I i by ext;simp [f,hi],flat_point,Fintype.card_fin]

lemma overlap_tail (I : Pick a b) (d : ℕ) :
    (flat (Pick a b)).prob (fun J => d ≤ (shared I J).card) ≤
      (2:ℝ)^a * ((b:ℝ)^d)⁻¹ := by
  let V := (univ : Finset (Fin a)).powersetCard d
  have c : V.card ≤ 2^a := by
    rw [show V = powersetCard d (univ : Finset (Fin a)) from rfl,card_powersetCard,
      card_univ,Fintype.card_fin]
    exact Nat.choose_le_two_pow _ _
  refine ((flat (Pick a b)).union_bound V (fun D J => D ⊆ shared I J) ?_
    (r:=((b:ℝ)^d)⁻¹) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity))
  · intro J _ h
    obtain ⟨D,s,g⟩ := exists_subset_card_eq h
    exact ⟨D,mem_powersetCard.mpr ⟨subset_univ _,g⟩,s⟩
  intro D h
  rw [match_count,(mem_powersetCard.mp h).2]

abbrev Slots := 65536

lemma few_shared (hk : 100 ≤ k) (ha : a ≤ 2*k) (I : Pick a Slots) :
    (flat (Pick a Slots)).prob (fun J => k-6 ≤ (shared I J).card) ≤ ((2:ℝ)^(10*k))⁻¹ := by
  apply (overlap_tail _ _).trans
  rw [show (Slots:ℝ) = 2^16 by norm_num [Slots],← pow_mul,←div_eq_mul_inv,
    div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotMoment
/-! A sampling bound for functions with small low-coordinate averages. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable {X : Type} [Fintype X] [Nonempty X] {f : (Fin a → X) → ℝ} {M : ℝ}

def statistic (f : (Fin a → X) → ℝ) (Q : Grid X a Slots) :=
  (flat (Pick a Slots)).mean (fun I => f (view I Q))

lemma joint_upper (I J : Pick a b)
    (sq : (flat (Fin a → X)).mean (fun P => (f P)^2) ≤ M) :
    (flat (Grid X a b)).mean (fun Q => f (view I Q)*f (view J Q)) ≤ M := by
  let ν := flat (Grid X a b)
  have x : ν.mean (fun Q => (f (view I Q))^2) ≤ M :=
    (marginal_view I (fun P => (f P)^2)).le.trans sq
  have y : ν.mean (fun Q => (f (view J Q))^2) ≤ M :=
    (marginal_view J (fun P => (f P)^2)).le.trans sq
  have h := ν.mono (f:=fun Q => 2*(f (view I Q)*f (view J Q)))
    (g:=fun Q => (f (view I Q))^2+(f (view J Q))^2)
    (fun Q _ => by linarith only [sq_nonneg (f (view I Q)-f (view J Q))])
  rw [ν.scale,ν.mean_add] at h
  change ν.mean _ ≤ _
  linarith only [h,x,y]

lemma joint_lower_overlap (I J : Pick a b)
    (hf : ∀ P, |f P| ≤ L)
    (low : ∀ P, |(flat (Fin a → X)).mean (fun x => f (splice (shared I J) P x))| ≤ δ) :
    (flat (Grid X a b)).mean (fun Q => f (view I Q)*f (view J Q)) ≤ L*δ := by
  rw [joint_view]
  apply Law.cap
  intro Q _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (hf _) (low _) (abs_nonneg _) ((abs_nonneg _).trans (hf (view I Q)))

lemma grid_square (hk : 100 ≤ k) (ha : a ≤ 2*k) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hm : 0 ≤ M)
    (hf : ∀ P, |f P| ≤ L)
    (low : ∀ D : Finset (Fin a), D.card < k-6 → ∀ P,
      |(flat (Fin a → X)).mean (fun x => f (splice D P x))| ≤ δ)
    (sq : (flat (Fin a → X)).mean (fun P => (f P)^2) ≤ M) :
    (flat (Grid X a Slots)).mean (fun Q => (statistic f Q)^2) ≤
      L*δ + M*((2:ℝ)^(10*k))⁻¹ := by
  let ν := flat (Pick a Slots)
  let τ := flat (Grid X a Slots)
  unfold statistic
  simp_rw [sq_mean]
  rw [τ.swap ν]
  apply ν.cap
  intro I _
  rw [τ.swap ν]
  have q := few_shared hk ha I
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left q hm) (L*δ))
  rw [Law.prob,← ν.scale,← ν.const (L*δ),← ν.mean_add]
  apply ν.mono
  intro J _
  by_cases g : k-6 ≤ (shared I J).card
  · rw [bit_yes g,mul_one]
    exact (joint_upper _ _ sq).trans (le_add_of_nonneg_left (by positivity))
  rw [bit_no g,mul_zero,add_zero]
  exact joint_lower_overlap _ _ hf (low _ (lt_of_not_ge g))

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotProbe
/-! Numerical costs of testing a unary or pair statistic on one grid. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

lemma probe_rate (hn : 2 ≤ n) (hk : 100 ≤ k) :
    (2*(n:ℝ)^10)*(precision n k*(2*(n:ℝ)^10)) + (2:ℝ)^(2*k)*((2:ℝ)^(10*k))⁻¹ ≤
    (((2:ℝ)^k)⁻¹)^2 * ((2:ℝ)^k)⁻¹ := by
  have p : (2:ℝ) ≤ n := by exact_mod_cast hn
  have r : (0:ℝ) < n := by linarith
  have e : (2:ℝ)^(8*k)*2*(n:ℝ)^10*(2*(n:ℝ)^10) ≤ (n:ℝ)^(10*k) := by
    calc
      _ ≤ (n:ℝ)^(8*k)*n*n^10*(n*n^10) := by gcongr
      _ = (n:ℝ)^(8*k+1+10+(1+10)) := by simp only [pow_add,pow_one]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have c : (2*(n:ℝ)^10)*(precision n k*(2*(n:ℝ)^10)) ≤ ((2:ℝ)^(8*k))⁻¹ := by
    unfold precision
    rw [←div_eq_inv_mul,←mul_div_assoc,div_le_iff₀ (by positivity),←div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring)).trans e
  have d : (2:ℝ)^(2*k)*((2:ℝ)^(10*k))⁻¹ = ((2:ℝ)^(8*k))⁻¹ := by
    rw [show 10*k = 8*k+2*k by omega,pow_add,mul_inv]
    field_simp
  rw [d,inv_pow,←mul_inv,←pow_mul,←pow_add]
  refine (add_le_add_left c _).trans ?_
  rw [←two_mul,←div_eq_mul_inv,div_le_iff₀ (by positivity),←div_eq_inv_mul,
    le_div_iff₀ (by positivity),←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable [NeZero n] {F : Test n a}

def cost2 (F : Test n a) {U : Type} {D : Finset U} (ν : Law D) (V : U → Sym n) :=
  (flat (Listing n a)).mean fun P => ν.mean (fun u => (F P (V u))^2)

structure Probe (μ : Law B) (k : ℕ) (F : Test n a) : Prop where
  terms : Controlled μ F k ((n:ℝ)^10)
  main : cost2 F μ Subtype.val ≤ (2:ℝ)^k
  ref : cost2 F (randomPerm n) id ≤ (2:ℝ)^k

lemma Probe.norm (h : Probe μ k F) (hk : 100 ≤ k) :
    (flat (Listing n a)).mean (fun P => (gap μ F P)^2) ≤ (2:ℝ)^(2*k) := by
  have e : (flat (Listing n a)).mean (fun P => (gap μ F P)^2) ≤
      2*cost2 F μ Subtype.val + 2*cost2 F (randomPerm n) id := by
    unfold gap cost2
    rw [←Law.scale,←Law.scale,←Law.mean_add]
    apply Law.mono
    intro P _
    simp only [id]
    linarith only [square μ (fun g => F P g.val),square (randomPerm n) (F P),
      sq_nonneg (μ.mean (fun g => F P g.val)+(randomPerm n).mean (F P))]
  apply e.trans
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2+k ≤ 2*k by omega)
  rw [pow_add] at u
  linarith only [h.main,h.ref,u]

lemma Probe.test (h : Probe μ k F) (hn : 2 ≤ n) (hk : 100 ≤ k) (ha : a ≤ 2*k) :
    (flat (Grid (Fin n) a Slots)).prob
      (fun Q => ((2:ℝ)^k)⁻¹ ≤ |statistic (gap μ F) Q|) ≤ ((2:ℝ)^k)⁻¹ := by
  apply le_of_mul_le_mul_left _ (show 0 < (((2:ℝ)^k)⁻¹)^2 by positivity)
  have s := grid_square hk ha (by positivity) (by unfold precision;positivity) (by positivity)
    h.terms.1 h.terms.2 (h.norm hk)
  refine le_trans ?_ (s.trans (probe_rate hn hk))
  apply Law.markov _ (fun _ _ => sq_nonneg _)
  intro Q _ w
  exact (pow_le_pow_left₀ (by positivity) w 2).trans_eq (sq_abs _)

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotSafe
/-! Good samples and their quantitative probability. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

structure Good {I : Type} [Fintype I] (P : I → Fin n) (x y : Fin n)
    (W : Finset (Fin n)) : Prop where
  inj : Function.Injective P
  left : x ∉ univ.image P
  right : y ∉ univ.image P
  few : 2*(W ∩ univ.image P).card ≤ W.card

variable {I J : Type} [Fintype I] [Fintype J]
lemma Good.pull {P : I → Fin n} (h : Good P x y W)
    (f : J → I) (hf : Function.Injective f) : Good (fun j => P (f j)) x y W := by
  have sub : univ.image (fun j => P (f j)) ⊆ univ.image P := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ (f j))
  exact ⟨h.inj.comp hf,fun q => h.left (sub q),fun q => h.right (sub q),
    (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left sub (s:=W)))).trans h.few⟩

abbrev Site (a : ℕ) := Fin a × Fin Slots
def entries {X : Type} (Q : Grid X a Slots) (i : Site a) : X := Q i.1 i.2

lemma Good.sample {Q : Grid (Fin n) a Slots} (h : Good (entries Q) x y W)
    (I : Pick a Slots) : Good (view I Q) x y W :=
  h.pull (fun i => (i,I i)) fun _ _ c => congrArg Prod.fst c

lemma flat_change {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (v : X ≃ Y) (f : Y → ℝ) :
    (flat X).mean (fun x => f (v x)) = (flat Y).mean f := by
  rw [flat_mean,flat_mean,unif,unif,Fintype.card_congr v,Equiv.sum_comp]

variable [NeZero n]

lemma good_bound (I : Type) [Fintype I] [DecidableEq I] (x y : Fin n) (W : Finset (Fin n)) :
    (flat (I → Fin n)).prob (fun P => ¬Good P x y W) ≤
    ((Fintype.card I:ℝ)^2 + 4*(Fintype.card I:ℝ))*(n:ℝ)⁻¹ := by
  let ν := flat (I → Fin n)
  let a (P : I → Fin n) := x ∈ univ.image P
  let b (P : I → Fin n) := y ∈ univ.image P
  let c (P : I → Fin n) := W.card < 2*(W ∩ univ.image P).card
  refine (ν.split_le (P:=fun P => ¬Function.Injective P)
    (Q:=fun P => a P ∨ b P ∨ c P) ?_).trans ?_
  · intro P _ h
    by_contra! d
    exact h ⟨d.1,d.2.1,d.2.2.1,le_of_not_gt d.2.2.2⟩
  have e := ν.split_le (P:=a) (Q:=fun P => b P ∨ c P) (fun _ _ h => h)
  have f := ν.split_le (P:=b) (Q:=c) (fun _ _ h => h)
  refine (add_le_add (noninjective n I)
    (e.trans (add_le_add (hit_label I x)
      (f.trans (add_le_add (hit_label I y) (cross_labels I W)))))).trans_eq (by ring)

lemma grid_bound (a : ℕ) (x y : Fin n) (W : Finset (Fin n)) :
    (flat (Grid (Fin n) a Slots)).prob (fun Q => ¬Good (entries Q) x y W) ≤
    ((Fintype.card (Site a):ℝ)^2 + 4*(Fintype.card (Site a):ℝ))*(n:ℝ)⁻¹ := by
  exact (flat_change (Equiv.curry _ _ _).symm (fun P => bit (¬ Good P x y W))).le.trans
    (good_bound (Site a) x y W)

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotCharge
/-! A good sample detects a given moved pair with high probability. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot

def Pins (g : A n) (T : Finset (Fin n)) := ∀ x ∈ T, g.val x = x

def Edge (S : Finset (A n)) (R : ℝ) (T : Finset (Fin n)) (x y : Fin n) :=
  ∃ g ∈ ball S (2*R), Pins g T ∧ g.val x = y

variable [NeZero n]

def Charge (μ : Law B) (k a : ℕ) (S : Finset (A n)) (R : ℝ)
    (T W : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∃ F : Test n a, Probe μ k F ∧ ∀ P, Good P x y W →
    ((2:ℝ)^k)⁻¹ ≤ (randomPerm n).mean (F P) ∧
    (Edge S R (T ∪ univ.image P) x y → ∀ g ∈ B, F P g.val ≤ 0)

abbrev Mat (n a : ℕ) := Grid (Fin n) a Slots
def error (n k : ℕ) := ((2:ℝ)^k)⁻¹ + exp (-log (n:ℝ)/2)

omit [NeZero n] in
lemma collision_rate (hn : Large n) (ha : a ≤ first n) :
    ((Fintype.card (Site a):ℝ)^2 + 4*(Fintype.card (Site a):ℝ))*(n:ℝ)⁻¹ ≤
    exp (-log (n:ℝ)/2) := by
  have l := hn.plus
  have p := hn.pos
  have m : (Fintype.card (Site a):ℝ) ≤ log (n:ℝ)^6 := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Slots,Nat.cast_ofNat]
    have u := (Nat.cast_le.mpr (ha.trans (first_stage hn).top)).trans hn.start_le
    linarith only [u,mul_le_mul_of_nonneg_right hn.log (show 0 ≤ log (n:ℝ)^5 by positivity)]
  have y : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have z : (Fintype.card (Site a):ℝ)^2 + 4*(Fintype.card (Site a):ℝ) ≤ log (n:ℝ)^13 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) m 2,m,
      pow_le_pow_right₀ y (show 6 ≤ (12:ℕ) by decide),mul_le_mul_of_nonneg_right hn.L
        (show 0 ≤ log (n:ℝ)^12 by positivity)]
  refine (mul_le_mul_of_nonneg_right z (inv_nonneg.mpr p.le)).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity)
    (by positivity),log_pow,log_inv,log_exp]
  push_cast
  linarith only [hn.small,hn.ll]

lemma Charge.likely (h : Charge μ k a S R T W x y)
    (hn : Large n) (hk : 100 ≤ k) (ha : a ≤ first n) (u : a ≤ 2*k) :
    (flat (Mat n a)).prob
      (fun Q => Edge S R (T ∪ univ.image (entries Q)) x y) ≤ error n k := by
  obtain ⟨F,f,w⟩ := h
  refine (Law.split_le _ ?_).trans (add_le_add
    (f.test (by have := hn.size;omega) hk u)
    ((grid_bound a x y W).trans (collision_rate hn ha)))
  intro Q _ q
  by_cases d : Good (entries Q) x y W
  · left
    apply le_abs.mpr
    right
    rw [le_neg]
    unfold statistic
    apply Law.cap
    intro I _
    obtain ⟨l,r⟩ := w _ (d.sample I)
    have e : Edge S R (T ∪ univ.image (view I Q)) x y := by
      obtain ⟨g,hg,p,m⟩ := q
      refine ⟨g,hg,fun z hz => p _ ?_,m⟩
      rcases mem_union.mp hz with a|a
      · exact mem_union_left _ a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ (i,I i)))
    unfold gap
    linarith only [l,μ.cap (fun g => F _ g.val) 0 (r e)]
  exact Or.inr d

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotUnion
/-! Simultaneous exclusion of every ordered pair outside an exceptional set. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot

abbrev Family (n a k : ℕ) := Fin (trials n k) → Mat n a
def allPins (Q : Family n a k) :=
  univ.image (fun i : Fin (trials n k) × Site a => entries (Q i.1) i.2)

lemma allPins_size (hn : Large n) (hk : 100 ≤ k) (ht : k ≤ first n) (ha : a ≤ 2*k)
    (Q : Family n a k) : ((allPins Q).card:ℝ) ≤ 10^36 * log (n:ℝ) := by
  unfold allPins
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  simp only [card_univ,Fintype.card_prod,Site,Fintype.card_fin,Nat.cast_mul,Slots,Nat.cast_ofNat]
  exact (le_of_eq (mul_assoc _ _ _).symm).trans (trial_cost hn hk ht ha)

variable [NeZero n]

lemma Charge.power (h : Charge μ k a S R T W x y)
    (hn : Large n) (hk : 100 ≤ k) (ha : a ≤ first n) (u : a ≤ 2*k) :
    (flat (Family n a k)).prob
      (fun Q => Edge S R (T ∪ allPins Q) x y) ≤ (error n k)^(trials n k) := by
  let e (Z : Mat n a) := Edge S R (T ∪ univ.image (entries Z)) x y
  refine (Law.prob_mono _ (Q:=fun Q => ∀ i, e (Q i)) ?_).trans ?_
  · rintro Q _ ⟨g,hg,p,m⟩ i
    refine ⟨g,hg,fun z hz => p _ ?_,m⟩
    rcases mem_union.mp hz with d|d
    · exact mem_union_left _ d
    obtain ⟨j,_,rfl⟩ := mem_image.mp d
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ (i,j)))
  rw [flat_iid (fun _ => e),prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (Law.prob_nonneg _ _) (h.likely hn hk ha u) _

lemma exclude (hn : Large n) (hk : 100 ≤ k) (ht : k ≤ first n)
    (ha : a ≤ first n) (u : a ≤ 2*k)
    (h : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → Charge μ k a S R T W x y) :
    ∃ D : Finset (Fin n), (D.card:ℝ) ≤ 10^36 * log (n:ℝ) ∧
      ∀ x ∉ W, ∀ y ∉ W, x ≠ y → ¬Edge S R (T ∪ D) x y := by
  let e (i : Fin n × Fin n) (Q : Family n a k) :=
    i.1 ∉ W ∧ i.2 ∉ W ∧ i.1 ≠ i.2 ∧ Edge S R (T ∪ allPins Q) i.1 i.2
  let ν := flat (Family n a k)
  have p : 0 ≤ error n k := by unfold error;positivity
  have q (i : Fin n × Fin n) (_ : i ∈ univ) :
      ν.prob (e i) ≤ (error n k)^(trials n k) := by
    by_cases b : 0 < ν.prob (e i)
    · obtain ⟨_,_,s,t,v,_⟩ := ν.occurs b
      exact (ν.prob_mono (fun _ _ w => w.2.2.2)).trans
        ((h i.1 s i.2 t v).power hn hk ha u)
    exact (le_of_not_gt b).trans (pow_nonneg p _)
  have v := ν.union_bound univ e (P:=fun Q => ∃ i ∈ univ, e i Q) (fun _ _ w => w) q
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,←sq] at v
  obtain ⟨Q,_,s⟩ := ν.avoid (v.trans_lt (boosted hn hk p le_rfl))
  exact ⟨allPins Q,allPins_size hn hk ht u Q,
    fun x hx y hy d m => s ⟨(x,y),mem_univ _,hx,hy,d,m⟩⟩

end Babai.Alt.Slot
end
