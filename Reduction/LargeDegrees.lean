import Reduction.SmallDegrees

noncomputable section -- Babai.BuildExchange
/-! Exchange of two unused input labels, even after conditioning on a long pinned list. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

open Equiv

def mask (T : Finset (Fin n)) (σ : Sym n) := bit (∀ i ∈ T, σ i = i)

lemma mask_query (T : Finset (Fin n)) : Queries T (mask T) := by
  intro σ τ e
  apply congrArg bit
  exact propext (forall_congr' fun i => forall_congr' fun hi => by rw [e i hi])

lemma mask_pos (T : Finset (Fin n)) : 0 < (randomPerm n).mean (mask T) := by
  have q : 0 < (Fintype.card (Sym n):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine lt_of_lt_of_le (inv_pos.mpr q) ?_
  rw [←flat_point (1 : Sym n)]
  exact Law.mono _ (fun _ _ => bit_mono fun e i _ => by rw [e];rfl)

lemma observed (h : Window S R r k j ν) (c : T.card ≤ k) :
    0 < ν.prob (fun w => Pins w T) := by
  have a := (abs_le.mp (query_diff h.mix h.toArena.room c (mask_query T)
    (fun _ => bit_pos _))).1
  have b := precision_lt (by have := h.low;omega : 1 ≤ k) (by have := h.size;omega : 2 ≤ n)
  change 0 < ν.mean (fun w => mask T w.val)
  linarith only [a,mul_lt_mul_of_pos_right b (mask_pos T)]

lemma precision_tiny (h : Window S R r k j ν) : 10*precision n k ≤ tiny n 100 := by
  have e := pow_le_pow_right₀ h.toLarge.one.le (by have := h.low;omega : 1 ≤ 10*k)
  rw [pow_one] at e
  have y := (inv_anti₀ h.toLarge.pos e).trans h.reciprocal
  unfold precision
  linarith only [y,h.tiny_small (by decide : 100 < 100000),tiny_pos n 100000]

lemma ratio_approx {a b c e x : ℝ} (u : |a-c| ≤ e*c) (v : |b-c| ≤ e*c)
    (p : 0 ≤ c) (d : 10*e ≤ x) (m : x ≤ 1) (y : 0 ≤ x) :
    a ≤ (1+x)*b := by
  have l := (abs_le.mp v).1
  have t := mul_le_mul_of_nonneg_right d p
  have w : c ≤ 2*b := by linarith only [l,t,mul_le_of_le_one_left p m,p]
  linarith only [(abs_le.mp u).2,l,t,mul_le_mul_of_nonneg_left w y,mul_nonneg y p]

def weightAt (T : Finset (Fin n)) (F : Sym n → ℝ) (f : Fin n → ℝ) (x : Fin n)
    (σ : Sym n) := mask T σ * (F σ*f (σ x))

lemma weight_query {F : Sym n → ℝ} (c : T ⊆ U) (l : Queries U F) (f : Fin n → ℝ) (x : Fin n) :
    Queries (insert x U) (weightAt T F f x) := by
  intro σ τ b
  have d : ∀ i ∈ U, σ i = τ i := fun i hi => b _ (mem_insert_of_mem hi)
  unfold weightAt
  rw [mask_query T σ τ (fun i hi => d _ (c hi)),l _ _ d,b _ (mem_insert_self _ _)]

lemma weight_same {F : Sym n → ℝ} (c : T ⊆ U) (l : Queries U F) (f : Fin n → ℝ)
    (b : x ∉ U) (d : y ∉ U) :
    (randomPerm n).mean (weightAt T F f x) = (randomPerm n).mean (weightAt T F f y) := by
  refine Eq.trans ?_ (Pair.right_shift (swap y x) (weightAt T F f y))
  apply Law.congr
  intro σ _
  have s := Pair.swap_fixed d b σ
  unfold weightAt
  rw [mask_query T _ σ (fun i hi => s i (c hi)),l _ σ s,Perm.mul_apply,swap_apply_left]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildDraw
/-! A conditional law on short words and its two-image comparison. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

structure Draw (S : Finset (A n)) (r : ℝ) (k : ℕ) (T : Finset (Fin n)) (μ : Law B) : Prop where
  count : T.card+2 = k
  valid : ∀ g ∈ B, g ∈ ball S r ∧ Pins g T
  exchange : ∀ {U : Finset (Fin n)}, T ⊆ U → U.card < k →
    ∀ {F : Sym n → ℝ}, Queries U F → (∀ σ, 0 ≤ F σ) →
    ∀ {f : Fin n → ℝ}, (∀ i, 0 ≤ f i) → ∀ {x y : Fin n}, x ∉ U → y ∉ U →
      μ.mean (fun v => F v.val*f (v.val x)) ≤
        (1+tiny n 100)*μ.mean (fun v => F v.val*f (v.val y))

lemma draw (h : Window S R r k j ν) (c : T.card+2 = k) :
    ∃ B : Finset (A n), ∃ μ : Law B, Draw S r k T μ := by
  have p := observed h (by omega : T.card ≤ k)
  refine ⟨_,ν.givenEvent p,c,fun v hv => mem_filter.mp hv,?_⟩
  intro U b l F q a f y x z hx hz
  have w (x : Fin n) : ∀ σ, 0 ≤ weightAt T F f x σ :=
    fun σ => mul_nonneg (bit_pos _) (mul_nonneg (a _) (y _))
  have t (x : Fin n) := query_diff h.mix h.toArena.room
    (by have := card_insert_le x U;omega : (insert x U).card ≤ k)
    (weight_query b q f x) (w x)
  have d := t z
  rw [←weight_same b q f hx hz] at d
  have e := ratio_approx (t x) d (Law.lower _ _ _ (fun σ _ => w x σ))
    (precision_tiny h) (h.tiny_one _) (tiny_pos _ _).le
  let P (v : A n) := Pins v T
  change (ν.prob P)⁻¹*ν.mean (fun v => weightAt T F f x v.val) ≤
    (1+tiny n 100)*((ν.prob P)⁻¹*ν.mean (fun v => weightAt T F f z v.val))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (inv_nonneg.mpr p.le)

lemma Draw.move (h : Draw S r k T μ) (x₀ : x ∉ T) (y₀ : y ∉ T)
    (f : Fin n → ℝ) (v : ∀ i, 0 ≤ f i) :
    μ.mean (fun w => f (w.val x)) ≤ (1+tiny n 100)*μ.mean (fun w => f (w.val y)) := by
  have e := h.exchange (Subset.refl T) (by have := h.count;omega)
    (F:=fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one) v x₀ y₀
  simpa only [one_mul] using e

lemma Draw.free (h : Draw S r k T μ) (hv : g₀ ∈ B) (q : x ∉ T) : g₀.val x ∉ T := by
  intro e
  have w := g₀.val.injective ((h.valid _ hv).2 _ e)
  exact q (w ▸ e)

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildUnused
/-! Comparison factors after deleting fewer than k labels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

lemma few (h : Window S R r k j ν) (b : U.card < k) :
    (U.card:ℝ) ≤ tiny n 100*n := by
  have a : (U.card:ℝ) ≤ scale n := by
    linarith only [h.arity (b.le.trans h.top)]
  have e : (U.card:ℝ)*(n:ℝ)⁻¹ ≤ tiny n 99999 :=
    (mul_le_mul a h.reciprocal (inv_nonneg.mpr h.toLarge.pos.le)
      (scale_pos n).le).trans_eq (by simpa only [pow_one] using scale_tiny n 1 99999)
  rw [←div_eq_mul_inv,div_le_iff₀ h.toLarge.pos] at e
  exact e.trans (mul_le_mul_of_nonneg_right (h.tiny_le (by decide)) h.toLarge.pos.le)

lemma many_free (h : Window S R r k j ν) (b : U.card < k) :
    (1+tiny n 100)*n ≤ (1+tiny n 90)*(Uᶜ).card := by
  have e : (U.card:ℝ) + (Uᶜ).card = n := by
    exact_mod_cast (by rw [card_add_card_compl,Fintype.card_fin] : U.card+(Uᶜ).card=n)
  have l : 2*U.card ≤ n := by
    have y := h.top.trans (first_stage h.toLarge).top
    have q := h.toLarge.spare
    omega
  have t : (n:ℝ) ≤ 2*(Uᶜ).card := by
    linarith only [e,show 2*(U.card:ℝ) ≤ n by exact_mod_cast l]
  have z := h.tiny_small (by decide : 90 < 100)
  linarith only [e,few h b,mul_le_mul_of_nonneg_left t (tiny_pos n 100).le,
    mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) (Uᶜ).card),
    mul_nonneg (tiny_pos n 100).le (Nat.cast_nonneg (α:=ℝ) (Uᶜ).card)]

variable [NeZero n]

lemma label_sum (f : Fin n → ℝ) :
    ∑ x, f x = (n:ℝ)*(labels n).mean f := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [flat_mean,unif,Fintype.card_fin,mul_inv_cancel_left₀ p.ne']

lemma label_images (f : Fin n → ℝ) (p : ∀ x, 0 ≤ f x) (σ : Sym n) (U : Finset (Fin n)) :
    ∑ y ∈ U, f (σ y) ≤ (n:ℝ)*(labels n).mean f := by
  rw [←label_sum]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun x _ _ => p (σ x))).trans_eq
    (Equiv.sum_comp σ f)

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildMean
/-! One and two image estimates under the pinned law. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Draw.upper (d : Draw S r k T μ) (h : Window S R r k j ν)
    (a : T ⊆ U) (b : U.card < k) (c : x ∉ U) {F : Sym n → ℝ}
    (q : Queries U F) (p₀ : ∀ σ, 0 ≤ F σ) {f : Fin n → ℝ} (p : ∀ i, 0 ≤ f i) :
    μ.mean (fun w => F w.val*f (w.val x)) ≤
      (1+tiny n 90)*(labels n).mean f*μ.mean (fun w => F w.val) := by
  let A (i : Fin n) (w : Alt.A n) := F w.val*f (w.val i)
  have w : ((Uᶜ).card:ℝ) * μ.mean (A x) ≤
      (1+tiny n 100)*μ.mean (fun v => ∑ i ∈ Uᶜ, A i v) := by
    rw [←nsmul_eq_mul,←sum_const,μ.linear_sum Uᶜ A,mul_sum]
    exact sum_le_sum fun i hi => d.exchange a b q p₀ p c (mem_compl.mp hi)
  have y : μ.mean (fun v => ∑ i ∈ Uᶜ, A i v) ≤
      ((n:ℝ)*(labels n).mean f)*μ.mean (fun w => F w.val) := by
    rw [←Law.scale]
    apply Law.mono
    intro v _
    unfold A
    rw [←mul_sum,mul_comm _ (F v.val)]
    exact mul_le_mul_of_nonneg_left (label_images f p v.val _) (p₀ _)
  have u := w.trans (mul_le_mul_of_nonneg_left y (add_nonneg zero_le_one (tiny_pos _ _).le))
  have z := mul_le_mul_of_nonneg_right (many_free h b)
    (mul_nonneg ((labels n).lower f 0 fun i _ => p i)
      (μ.lower (fun v => F v.val) 0 fun _ _ => p₀ _))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨x,mem_compl.mpr c⟩) : 0 < ((Uᶜ).card:ℝ))
  linarith only [u,z]

lemma Draw.one_upper (d : Draw S r k T μ) (h : Window S R r k j ν) (c : x ∉ T)
    {f : Fin n → ℝ} (p : ∀ i, 0 ≤ f i) :
    μ.mean (fun w => f (w.val x)) ≤ (1+tiny n 90)*(labels n).mean f := by
  have b := d.upper h (Subset.refl T) (by have := d.count;omega) c
    (F:=fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one) p
  simpa only [one_mul,Law.const,mul_one] using b

lemma Draw.one_lower (d : Draw S r k T μ) (c : x ∉ T)
    {f : Fin n → ℝ} (p : ∀ i, 0 ≤ f i) (z : ∀ i ∈ T, f i = 0) :
    (labels n).mean f ≤ (1+tiny n 100)*μ.mean (fun w => f (w.val x)) := by
  have e : (labels n).mean f = (labels n).mean fun y => μ.mean fun w => f (w.val y) := by
    rw [Law.swap]
    symm
    refine Eq.trans ?_ (μ.const ((labels n).mean f))
    exact μ.congr fun w _ => flat_shift _ w.val.injective f
  rw [e]
  apply Law.cap
  intro y _
  by_cases b : y ∈ T
  · have a : μ.mean (fun w => f (w.val y)) ≤ 0 :=
      μ.cap _ _ fun w hw => by rw [(d.valid w hw).2 _ b,z _ b]
    exact a.trans (mul_nonneg (add_nonneg zero_le_one (tiny_pos _ _).le)
      (μ.lower _ _ fun _ _ => p _))
  exact d.move b c _ p

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildCount
/-! Expected row and column intersection counts under the pinned law. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

def arr (I : Finset (Fin n)) (x : Fin n) (v : A n) := bit (v.val x ∈ I)
def loadAt (W I : Finset (Fin n)) (v : A n) := ∑ x ∈ W, arr I x v
def expected (W I : Finset (Fin n)) := (W.card:ℝ)*((I.card:ℝ)/n)

lemma arr_pos (I : Finset (Fin n)) (x : Fin n) (v : A n) : 0 ≤ arr I x v :=
  bit_pos _

lemma load_card (W I : Finset (Fin n)) (v : A n) :
    loadAt W I v = (((W.image v.val) ∩ I).card:ℝ) := by
  have b : (W.image v.val).filter (fun i => i ∈ I) = W.image v.val ∩ I := by ext;simp
  rw [←b,←bit_sum,sum_image v.val.injective.injOn]
  rfl

lemma load_pos (W I : Finset (Fin n)) (v : A n) : 0 ≤ loadAt W I v := by
  rw [load_card];positivity

variable [NeZero n]

lemma Draw.load_upper (d : Draw S r k T μ) (h : Window S R r k j ν)
    (c : Disjoint W T) (I : Finset (Fin n)) :
    μ.mean (loadAt W I) ≤ (1+tiny n 90)*expected W I := by
  have b (x : Fin n) (hx : x ∈ W) :
      μ.mean (arr I x) ≤ (1+tiny n 90)*((I.card:ℝ)/n) := by
    rw [←label_prob]
    exact d.one_upper h (disjoint_left.mp c hx) (f:=fun i => bit (i ∈ I)) (fun _ => bit_pos _)
  unfold loadAt
  rw [Law.linear_sum _ W (arr I)]
  exact (sum_le_card_nsmul W _ _ b).trans_eq (by rw [nsmul_eq_mul,expected];ring)

lemma Draw.load_lower (d : Draw S r k T μ) (c : Disjoint W T) (z : Disjoint I T) :
    expected W I ≤ (1+tiny n 100)*μ.mean (loadAt W I) := by
  have b (x : Fin n) (hx : x ∈ W) : (I.card:ℝ)/n ≤ (1+tiny n 100)*μ.mean (arr I x) := by
    rw [←label_prob]
    exact d.one_lower (disjoint_left.mp c hx) (f:=fun i => bit (i ∈ I)) (fun _ => bit_pos _)
      (fun _ e => bit_no (disjoint_right.mp z e))
  unfold loadAt expected
  rw [Law.linear_sum _ W (arr I),mul_sum,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum b

lemma Draw.load_pair (d : Draw S r k T μ) (h : Window S R r k j ν)
    (m : y ∉ T) (e : x ≠ y) (I : Finset (Fin n)) :
    μ.mean (fun v => arr I x v * arr I y v) ≤
      (1+tiny n 90)*((I.card:ℝ)/n)*μ.mean (arr I x) := by
  rw [←label_prob]
  apply d.upper h (subset_insert x T)
    (by have := d.count;have := card_insert_le x T;omega) (by simp [m,e.symm])
    (F:=fun σ => bit (σ x ∈ I)) _ (fun _ => bit_pos _)
    (f:=fun i => bit (i ∈ I)) (fun _ => bit_pos _)
  intro σ τ a
  exact congrArg (fun i => bit (i ∈ I)) (a x (mem_insert_self _ _))

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildFactorial
/-! Factorial second moments and the cost of collisions. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Draw.load_column (d : Draw S r k T μ) (h : Window S R r k j ν)
    (c : Disjoint W T) (hx : x ∈ W) (I : Finset (Fin n)) :
    μ.mean (fun v => arr I x v * loadAt W I v) ≤
      (1+(1+tiny n 90)*expected W I)*μ.mean (arr I x) := by
  let J (y : Fin n) (v : A n) := arr I x v * arr I y v
  have e : μ.mean (J x) ≤ μ.mean (arr I x) :=
    μ.mono fun v _ => mul_le_of_le_one_right (arr_pos _ _ _) (bit_le _)
  have m (y : Fin n) (hy : y ∈ W.erase x) :
      μ.mean (J y) ≤ (1+tiny n 90)*((I.card:ℝ)/n)*μ.mean (arr I x) :=
    d.load_pair h (disjoint_left.mp c (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm _
  simp only [loadAt,mul_sum]
  rw [Law.linear_sum _ W J,←sum_erase_add _ _ hx]
  refine (add_le_add (sum_le_card_nsmul _ _ _ m) e).trans ?_
  rw [nsmul_eq_mul]
  have a : ((W.erase x).card:ℝ) ≤ W.card := Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  have q : 0 ≤ μ.mean (arr I x) := μ.lower _ _ fun _ _ => arr_pos _ _ _
  have u := tiny_pos n 90
  unfold expected
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ (1+tiny n 90)*((I.card:ℝ)/n)*μ.mean (arr I x) by positivity)]

lemma Draw.load_square (d : Draw S r k T μ) (h : Window S R r k j ν)
    (c : Disjoint W T) (I : Finset (Fin n)) :
    μ.mean (fun v => loadAt W I v ^ 2) ≤
      (1+(1+tiny n 90)*expected W I)*μ.mean (loadAt W I) := by
  have e (v : A n) : loadAt W I v ^ 2 = ∑ x ∈ W, arr I x v * loadAt W I v := by
    rw [←sum_mul,sq];rfl
  simp_rw [e]
  rw [Law.linear_sum _ W (fun x v => arr I x v * loadAt W I v)]
  have q : μ.mean (loadAt W I) = ∑ x ∈ W, μ.mean (arr I x) := μ.linear_sum _ _
  rw [q,mul_sum]
  exact sum_le_sum fun _ hx => d.load_column h c hx _

lemma Draw.load_collisions (d : Draw S r k T μ) (h : Window S R r k j ν)
    (c : Disjoint W T) (I : Finset (Fin n)) :
    μ.mean (fun v => loadAt W I v ^ 2 - loadAt W I v) ≤ 4 * (expected W I)^2 := by
  have a : 0 ≤ expected W I := by unfold expected;positivity
  have b : 0 ≤ μ.mean (loadAt W I) := μ.lower _ _ fun _ _ => load_pos _ _ _
  have q : (1+tiny n 90)*expected W I ≤ 2*expected W I :=
    mul_le_mul_of_nonneg_right (by linarith only [h.tiny_one 90]) a
  rw [Law.mean_sub]
  linarith only [d.load_square h c I,mul_le_mul q ((d.load_upper h c I).trans q) b
    (show 0 ≤ 2*expected W I by positivity)]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildVariance
/-! Concentration of the number of sampled labels in an unpinned row. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Draw.load_variance (d : Draw S r k T μ) (h : Window S R r k j ν)
    (c : Disjoint W T) (e : Disjoint I T) :
    μ.mean (fun v => (loadAt W I v - expected W I)^2) ≤
      2*expected W I + 4*tiny n 90*(expected W I)^2 := by
  let x := expected W I
  let y := μ.mean (loadAt W I)
  have p : 0 ≤ x := by unfold x expected;positivity
  have q : 0 ≤ y := μ.lower _ _ fun _ _ => load_pos _ _ _
  have r₀ : y ≤ 2*x := (d.load_upper h c I).trans
    (mul_le_mul_of_nonneg_right (by linarith only [h.tiny_one 90]) p)
  have m : x ≤ (1+tiny n 90)*y :=
    (d.load_lower c e).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (h.tiny_le (by decide : 90 ≤ 100)) _) q)
  have w : μ.mean (fun v => (loadAt W I v - x)^2) =
      μ.mean (fun v => loadAt W I v ^ 2) - 2*x*y + x^2 := by
    have f (v : A n) : (loadAt W I v-x)^2 = loadAt W I v ^ 2 - 2*x*loadAt W I v + x^2 :=
      by ring
    simp only [f,Law.mean_add,Law.mean_sub,Law.scale,Law.const,y]
  change μ.mean (fun v => (loadAt W I v - x)^2) ≤ 2*x + 4*tiny n 90*x^2
  rw [w]
  have z : μ.mean (fun v => loadAt W I v ^ 2) ≤ (1+(1+tiny n 90)*x)*y :=
    d.load_square h c I
  linarith only [r₀,z,mul_le_mul_of_nonneg_left m p,
    mul_le_mul_of_nonneg_left r₀ (mul_nonneg (tiny_pos n 90).le p)]

lemma Draw.load_absolute (d : Draw S r k T μ) (h : Window S R r k j ν)
    (c : Disjoint W T) (e : Disjoint I T) :
    μ.mean (fun v => |loadAt W I v - expected W I|) ≤
      2*√(expected W I) + 2*tiny n 45*expected W I := by
  have a : 0 ≤ expected W I := by unfold expected;positivity
  have q := tiny_pos n 45
  have r := square μ (fun v => |loadAt W I v - expected W I|)
  simp only [sq_abs] at r
  apply le_of_sq_le_sq _ (by positivity)
  refine (r.trans (d.load_variance h c e)).trans ?_
  have b : tiny n 45 ^ 2 = tiny n 90 := (sq _).trans (tiny_mul _ _ _)
  linarith only [sq_sqrt a,a,congrArg (· * (expected W I)^2) b,
    show 0 ≤ √(expected W I)*tiny n 45*expected W I by positivity]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildFrame
/-! Selecting the two graphs, one input row and the fixed part of the list. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

def discrepancy (H : Rel n (a+2)) (p : ℝ) (P : Listing n a) (x : Fin n) :=
  |degree H P x - p*n|

structure Fit (H : Rel n (a+2)) (p : ℝ) (P : Listing n a) (x : Fin n) : Prop where
  avg : (labels n).mean (discrepancy H p P) ≤ tiny n 40*(p*n)
  point : discrepancy H p P x ≤ tiny n 40*(p*n)

lemma fits (h : Window S R r k j ν) (l : Layers S r j p G H D) :
    ∃ P x, Fit H p P x ∧ Fit D p P x := by
  let A (P : Listing n a) := (labels n).mean (discrepancy H p P)
  let B (P : Listing n a) := (labels n).mean (discrepancy D p P)
  have e : (lists n a).mean (fun P => A P + B P) ≤ tiny n 40*(p*n) := by
    rw [Law.mean_add]
    have v := mul_pos l.pos h.toLarge.pos
    refine (add_le_add l.main.mean_row l.outer.mean_row).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (h.tiny_small (by decide : 40 < 50)) v.le,
      mul_pos (tiny_pos n 50) v]
  obtain ⟨P,_,d⟩ := Law.choose_le _ e
  have q : (labels n).mean (fun x => discrepancy H p P x + discrepancy D p P x) ≤
      tiny n 40*(p*n) := by rw [Law.mean_add];exact d
  obtain ⟨x,_,u⟩ := Law.choose_le _ q
  refine ⟨P,x,⟨?_,?_⟩,?_,?_⟩
  · exact (le_add_of_nonneg_right ((labels n).lower _ _ fun _ _ => abs_nonneg _)).trans d
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans u
  · exact (le_add_of_nonneg_left ((labels n).lower _ _ fun _ _ => abs_nonneg _)).trans d
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans u

lemma Fit.injective (b : Fit H p P₀ x) (h : Window S R r k j ν)
    (q : 0 < p) (l : Regular H p) : Function.Injective P₀ := by
  have z : 0 < degree H P₀ x := by
    have w := mul_pos q h.toLarge.pos
    have t : tiny n 40 ≤ 1/2 := by
      linarith only [h.tiny_small (by decide : 1 < 40),h.tiny_one 1]
    have y := (abs_le.mp b.point).1
    linarith only [y,w,mul_le_mul_of_nonneg_right t w.le]
  obtain ⟨v,d⟩ := Finset.card_pos.mp (Nat.cast_pos.mp
    (show (0:ℝ) < (row H P₀ x).card from z))
  exact ((put_inj _ _).mp ((put_inj _ _).mp (l.valid _ (mem_row.mp d))).2).2

lemma anchors (h : Window S R r k j ν) (kt : k < a+2) (l : Layers S r j p G H D) :
    ∃ P : Listing n a, ∃ x T, Fit H p P x ∧ Fit D p P x ∧
      T ⊆ univ.image P ∧ T.card+2 = k := by
  obtain ⟨P,x,b,c⟩ := fits h l
  have y : (univ.image P).card = a := by
    rw [card_image_of_injective _ (b.injective h l.pos l.main),card_univ,Fintype.card_fin]
  obtain ⟨T,d,f⟩ := exists_subset_card_eq (show k-2 ≤ (univ.image P).card by omega)
  exact ⟨P,x,T,b,c,d,by have := h.low;omega⟩

lemma avoids (c : T ⊆ univ.image P₀) (l : Regular H p) (x : Fin n) :
    Disjoint (row H P₀ x) T := by
  refine disjoint_left.mpr (fun z hz b => ?_)
  have u := (put_inj _ _).mp (l.valid _ (mem_row.mp hz))
  exact u.1 (by rw [put_image];exact mem_insert_of_mem (c b))

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildShrink
/-! Intersection with a row gives the division step at large reciprocal mass. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Fit.target (b : Fit H p P₀ x) (W : Finset (Fin n)) :
    |expected W (row H P₀ x) - (W.card:ℝ)*p| ≤ tiny n 40*(W.card*p) := by
  have q : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have m : expected W (row H P₀ x) - (W.card:ℝ)*p =
      (W.card:ℝ)/n*(degree H P₀ x - p*n) := by
    unfold expected degree
    field_simp
  rw [m,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (W.card:ℝ)/n)]
  refine (mul_le_mul_of_nonneg_left b.point (by positivity : 0 ≤ (W.card:ℝ)/n)).trans_eq ?_
  field_simp

lemma Fit.hit (b : Fit H p P₀ x) (d : Draw S r k T μ) (h : Window S R r k j ν)
    (q : 0 < p) (v : Regular H p) (a : T ⊆ univ.image P₀) (c : Disjoint W T) :
    μ.mean (fun u => |loadAt W (row H P₀ x) u - (W.card:ℝ)*p|) ≤
      4*√(W.card*p) + 5*tiny n 40*(W.card*p) := by
  let I := row H P₀ x
  let z := (W.card:ℝ)*p
  have y : 0 ≤ z := by unfold z;positivity
  have w : |expected W I-z| ≤ tiny n 40*z := b.target W
  have e : expected W I ≤ 2*z := by
    linarith only [(abs_le.mp w).2,mul_le_of_le_one_left y (h.tiny_one 40)]
  have s : √(expected W I) ≤ 2*√z := Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow,sq_sqrt y];linarith only [e,y]⟩
  refine (μ.mono (g:=fun v => |loadAt W I v-expected W I|+|expected W I-z|)
    (fun v _ => abs_sub_le _ _ _)).trans ?_
  rw [Law.mean_add,Law.const]
  have t := d.load_absolute h c (avoids a v x)
  have p₀ := mul_le_mul (h.tiny_le (by decide : 40 ≤ 45)) e
    (show 0 ≤ expected W I by unfold expected;positivity) (tiny_pos n 40).le
  linarith only [t,p₀,s,w]

omit [NeZero n] in
lemma choose_two {X : Type} {U : Finset X} (μ : Law U) {f g : X → ℝ}
    (p : μ.mean (fun x => |f x-u|) ≤ d) (q : μ.mean (fun x => |g x-u|) ≤ d) :
    ∃ x ∈ U, u - 2*d ≤ f x ∧ g x ≤ u + 2*d := by
  obtain ⟨x,hx,e⟩ := μ.choose_le (f:=fun x => |f x-u|+|g x-u|) (e:=2*d)
    (by rw [Law.mean_add,two_mul];exact add_le_add p q)
  exact ⟨x,hx,by linarith only [e,abs_nonneg (g x-u),neg_le_abs (f x-u)],
    by linarith only [e,abs_nonneg (f x-u),le_abs_self (g x-u)]⟩

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildEdges
/-! Counting edges and the possible loss when neighbours coincide. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

def total (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) (v : A n) :=
  ∑ x ∈ W, degree H P (v.val x)

def imageSize (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) (v : A n) : ℝ :=
  (outputs H P (W.image v.val)).card

def waste (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) (v : A n) :=
  ∑ z, (loadAt W (col H P z) v ^ 2 - loadAt W (col H P z) v)

lemma row_total (H : Rel n (a+2)) (P : Listing n a) (x : Fin n) :
    degree H P x = ∑ z, bit (arc H P x z) := by
  rw [bit_sum];rfl

lemma total_cols (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) (v : A n) :
    total H P W v = ∑ z, loadAt W (col H P z) v := by
  simp only [total,row_total,loadAt,arr,mem_col]
  rw [sum_comm]

lemma total_loss (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) (v : A n) :
    total H P W v - imageSize H P W v ≤ waste H P W v := by
  let Q := outputs H P (W.image v.val)
  have e : imageSize H P W v = ∑ z, bit (z ∈ Q) := by
    rw [bit_sum,show univ.filter (fun z => z ∈ Q) = Q by ext;simp];rfl
  rw [e,total_cols,←sum_sub_distrib]
  apply sum_le_sum
  intro z _
  let I := W.image v.val ∩ col H P z
  have i : loadAt W (col H P z) v = (I.card:ℝ) := load_card _ _ _
  rw [i]
  rcases I.eq_empty_or_nonempty with y|y
  · rw [y,card_empty,Nat.cast_zero]
    linarith only [bit_pos (z ∈ Q)]
  obtain ⟨x,hx⟩ := y
  have b : z ∈ Q := mem_outputs.mpr
    ⟨x,(mem_inter.mp hx).1,mem_col.mp (mem_inter.mp hx).2⟩
  rw [bit_yes b]
  linarith only [sq_nonneg ((I.card:ℝ)-1)]

lemma image_error (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) (v : A n)
    (z : ℝ) :
    |imageSize H P W v - z| ≤ |total H P W v - z| + waste H P W v := by
  have c : imageSize H P W v ≤ total H P W v := by
    have a := sum_rows H P (W.image v.val)
    rwa [sum_image v.val.injective.injOn] at a
  have b := total_loss H P W v
  exact abs_le.mpr ⟨by linarith only [b,neg_le_abs (total H P W v-z)],
    by linarith only [c,b,le_abs_self (total H P W v-z)]⟩

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildExpand
/-! Expansion by a randomised output neighbourhood, with dimension-free relative error. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Fit.edge_error (b : Fit H p P₀ x) (d : Draw S r k T μ) (h : Window S R r k j ν)
    (c : Disjoint W T) :
    μ.mean (fun v => |total H P₀ W v - W.card*p*n|) ≤
      2*tiny n 40*(W.card*p*n) := by
  have u (v : A n) : |total H P₀ W v - W.card*p*n| ≤
      ∑ w ∈ W, discrepancy H p P₀ (v.val w) := by
    have e := abs_sum_le_sum_abs (fun w => degree H P₀ (v.val w)-p*n) W
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_assoc] at e
    exact e
  refine (μ.mono (fun v _ => u v)).trans ?_
  rw [μ.linear_sum W (fun w v => discrepancy H p P₀ (v.val w))]
  have y (w : Fin n) (e : w ∈ W) :
      μ.mean (fun v => discrepancy H p P₀ (v.val w)) ≤ 2*(tiny n 40*(p*n)) :=
    (d.one_upper h (disjoint_left.mp c e) (f:=discrepancy H p P₀) (fun _ => abs_nonneg _)).trans
      (mul_le_mul (by linarith only [h.tiny_one 90]) b.avg
        ((labels n).lower _ _ fun _ _ => abs_nonneg _) (by norm_num))
  exact (sum_le_card_nsmul W _ _ y).trans_eq (by rw [nsmul_eq_mul];ring)

lemma Draw.waste_bound (d : Draw S r k T μ) (h : Window S R r k j ν)
    (b : Regular H p) (c : Disjoint W T) (P : Listing n a) :
    μ.mean (waste H P W) ≤ 16*W.card*p*(W.card*p*n) := by
  have e (z : Fin n) : expected W (col H P z) ≤ 2*(W.card:ℝ)*p := by
    have w := (div_le_iff₀ h.toLarge.pos).mpr (b.col_cap P z)
    exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) W.card)).trans_eq (by ring)
  have u (z : Fin n) (_ : z ∈ univ) : μ.mean (fun v =>
      loadAt W (col H P z) v ^ 2 - loadAt W (col H P z) v) ≤ 4*(2*(W.card:ℝ)*p)^2 :=
    (d.load_collisions h c (col H P z)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold expected;positivity)
        (e z) 2) (by norm_num))
  unfold waste
  rw [Law.linear_sum _ univ (fun z v => loadAt W (col H P z) v ^ 2 - loadAt W (col H P z) v)]
  exact (sum_le_card_nsmul univ _ _ u).trans_eq
    (by rw [nsmul_eq_mul,card_univ,Fintype.card_fin];ring)

lemma Fit.image_error (b : Fit H p P₀ x) (d : Draw S r k T μ) (h : Window S R r k j ν)
    (v : Regular H p) (c : Disjoint W T) :
    μ.mean (fun v => |imageSize H P₀ W v - W.card*p*n|) ≤
      (2*tiny n 40+16*W.card*p)*(W.card*p*n) := by
  refine (μ.mono (fun v _ => Build.image_error H P₀ W v (W.card*p*n))).trans ?_
  rw [Law.mean_add,add_mul]
  exact add_le_add (b.edge_error d h c) (d.waste_bound h v c _)

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildOperation
/-! The two possible operations on an invariant set, after relabelling. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

def operation (shrink : Bool) (H : Rel n (a+2)) (P : Listing n a)
    (x : Fin n) (V : Finset (Fin n)) :=
  if shrink then V ∩ row H P x else outputs H P V

def targetSize (shrink : Bool) (n : ℕ) (z : ℝ) :=
  if shrink then z else z*n

def slackSize (shrink : Bool) (n : ℕ) (z : ℝ) :=
  if shrink then 4*√z+5*tiny n 40*z else (2*tiny n 40+16*z)*(z*n)

lemma apply_op (c : Carries S r H D) (hw : w₀ ∈ ball S (3*r)) (i : w₀.val x = x)
    (p : move w₀.val P₀ = P₀) (m : ∀ y ∈ V, w₀.val y ∈ V)
    {shrink : Bool} (d : z ∈ operation shrink H P₀ x V) :
    w₀.val z ∈ operation shrink D P₀ x V := by
  cases shrink
  · have b := output_move c hw m (show z ∈ outputs H P₀ V from d)
    rw [p] at b
    exact b
  obtain ⟨e,f⟩ := mem_inter.mp (show z ∈ V ∩ row H P₀ x from d)
  have g := arc_move c hw (mem_row.mp f)
  rw [p,i] at g
  exact mem_inter.mpr ⟨m z e,mem_row.mpr g⟩

variable [NeZero n]

lemma op_avoids (h : Regular H p) (x : Fin n) (c : T ⊆ univ.image P₀)
    (V : Finset (Fin n)) (shrink : Bool) : Disjoint (operation shrink H P₀ x V) T := by
  cases shrink
  · refine disjoint_left.mpr ?_
    intro z hz
    obtain ⟨w,_,q⟩ := mem_outputs.mp (show z ∈ outputs H P₀ V from hz)
    exact disjoint_left.mp (avoids c h w) (mem_row.mpr q)
  exact (avoids c h x).mono_left inter_subset_right

lemma op_error (h : Window S R r k j ν) (d : Draw S r k T μ) (q : 0 < p)
    (b : Fit H p P₀ x) (l : Regular H p) (a : T ⊆ univ.image P₀) (c : Disjoint W T)
    (shrink : Bool) :
    μ.mean (fun v => |((operation shrink H P₀ x (W.image v.val)).card:ℝ) -
      targetSize shrink n (W.card*p)|) ≤ slackSize shrink n (W.card*p) := by
  cases shrink
  · simpa only [operation,imageSize,targetSize,slackSize,Bool.false_eq_true,ite_false,mul_assoc] using b.image_error d h l c
  simpa only [operation,targetSize,slackSize,ite_true,load_card] using b.hit d h q l a c

lemma choose_op (h : Window S R r k j ν) (d : Draw S r k T μ)
    (l : Layers S r j p G H D)
    (b : Fit H p P₀ x) (b' : Fit D p P₀ x)
    (a : T ⊆ univ.image P₀) (c : Disjoint W T) (shrink : Bool) :
    ∃ v ∈ B, targetSize shrink n (W.card*p) - 2 * slackSize shrink n (W.card*p) ≤
        ((operation shrink H P₀ x (W.image v.val)).card:ℝ) ∧
      ((operation shrink D P₀ x (W.image v.val)).card:ℝ) ≤
        targetSize shrink n (W.card*p) + 2 * slackSize shrink n (W.card*p) :=
  choose_two μ (op_error h d l.pos b l.main a c shrink)
    (op_error h d l.pos b' l.outer a c shrink)

end Babai.Alt.Slot.Build
end
