import Reduction.Terminal

noncomputable section -- Babai.BootSupport
/-! In a possibly proper subgroup the small-support exit gives a level law directly. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)}
  {μ : Law B}

open Equiv Equiv.Perm

lemma every_cycle {w v : A n} (hs : 0 ≤ s) (hl : Level S s 3)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hc : (moved w).card = 3)
    (hv : (moved v).card = 3) : v ∈ ball S (r+2*s) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := cycle_form hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he'⟩ := cycle_form hv
  obtain ⟨u,hu,heq⟩ := hl.transport (by decide) (triple a b c hab hac hbc) (triple x y z hxy hxz hyz)
  obtain ⟨ha,hb,hc'⟩ := triple_eq.mp heq
  have h : v = u*w*u⁻¹ := by
    apply Subtype.ext
    change v.val = u.val*w.val*u.val⁻¹
    rw [he,he',←mul_assoc,mul_swap_eq_swap_mul u.val,ha,hb,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u.val,hb,hc']
    group
  rw [h]
  exact conjugate_length hr (by positivity) hw hu

theorem small (hn : Large n) {g : A n} (hr : 1 ≤ r) (hl : Level S r 3)
    (hw : g ∈ ball S r) (hne : g ≠ 1) (hc : 4*(moved g).card ≤ n) :
    Level S ((n:ℝ)^32*r) (start n) := by
  have hr' := zero_lt_one.trans_le hr
  have np := hn.pos
  obtain ⟨v,hv,h3⟩ := cycle_of_small hn.size hl hr'.le hr'.le hw hne hc
  have hm : ((moved g).card:ℝ) ≤ n := Nat.cast_le.mpr (support_bound g)
  have reach : Reaches (ball S ((n:ℝ)^21*r)) (Tuples n (start n)) := by
    intro X u
    refine ⟨u,?_,rfl⟩
    have e := product_of_cycles (S:=S)
      (show 0 ≤ ((moved g).card:ℝ)^16*(r+2*r)+2*r by positivity)
      (fun _ h => every_cycle hr'.le hl (by positivity) hv h3 h) u
    apply ball_mono _ e
    have hu : ((moved u).card:ℝ) ≤ n := Nat.cast_le.mpr (support_bound u)
    calc
      _ ≤ (n:ℝ)*((n:ℝ)^16*(r+2*r)+2*r) := by gcongr
      _ ≤ _ := by
        have p : (5:ℝ) ≤ (n:ℝ)^4 := (show (5:ℝ) ≤ n by
          exact_mod_cast (by have := hn.size;omega : 5 ≤ n)).trans
          (le_self_pow₀ hn.one.le (by decide))
        linarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ (n:ℝ)^17*r by positivity),
          mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=16) hn.one.le) (show 0 ≤ (n:ℝ)*r by positivity)]
  exact (transport_to_level (hn.room le_rfl) (by positivity) reach).radius (le_of_eq (by ring))

open Nest Cube

lemma fixers (hn : Large n) (hr : 1 ≤ R) (hl : Level S (2*R) 3)
    (he : u*log (n:ℝ) < volume S R) (hD : ¬Level S ((n:ℝ)^32*(2*R)) (start n)) :
    ∃ h, Fixers S (2*R) u h := by
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by have := hn.size;omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small hn (by linarith) hl hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem volume_step (hn : Large n) (hs : r ≤ 2*R)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (l : Level S r k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    Level S ((n:ℝ)^32*(2*R)) (start n) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*r))) (Tuples n t) := by
  by_cases c : Level S ((n:ℝ)^32*(2*R)) (start n)
  · exact .inl c
  obtain ⟨h,e⟩ := fixers hn hR ((l.restrict (by omega)).radius hs) he c
  have hn' := hn.size
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn.size (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

end Babai.Alt.Boot
end

noncomputable section -- Babai.SlotArena
/-! The pinning contradiction in a large ball with no small-support word. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)}

/-- A positive lower cutoff for the stride and concentration scales. -/
def height (n : ℕ) := max 1000000 (Real.log (Real.log (n:ℝ)))

lemma height_ge (n : ℕ) : 1000000 ≤ height n := le_max_left _ _
lemma height_log (n : ℕ) : Real.log (Real.log (n:ℝ)) ≤ height n := le_max_right _ _
lemma height_one (n : ℕ) : 1 ≤ height n := (by norm_num : (1:ℝ) ≤ 1000000).trans (height_ge n)

lemma height_small (hn : Large n) : 10^8*height n ≤ Real.log (n:ℝ) := by
  unfold height
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^8)]
  exact max_le (by linarith only [hn.log]) hn.small

structure Arena (S : Finset (A n)) (R r : ℝ) (k : ℕ) (ν : Law (ball S r)) : Prop
    extends Large n where
  big : 1000000 ≤ height n
  low : 1000000 ≤ k
  top : k ≤ first n
  rich : 10^60*Real.log (n:ℝ)^2 ≤ volume S R
  base : 1 ≤ R
  radii : 2*(n:ℝ)*R ≤ r
  far : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card
  mix : ν.Mixes (Tuples n k) (precision n k)

lemma outside {g : A n} (far : n < 4*(moved g).card) (small : 10*W.card ≤ n) :
    ∃ x ∉ W, g.val x ∉ W ∧ x ≠ g.val x := by
  by_contra! h
  have a : moved g ⊆ W ∪ W.image g.val.symm := by
    intro x hx
    by_cases b : x ∈ W
    · exact mem_union_left _ b
    have y : g.val x ∈ W := by
      by_contra e
      exact Equiv.Perm.mem_support.mp hx (h x b e).symm
    exact mem_union_right _ (mem_image.mpr ⟨_,y,g.val.symm_apply_apply _⟩)
  have d := (card_le_card a).trans (card_union_le _ _)
  have c : (W.image g.val.symm).card ≤ W.card := card_image_le
  omega

namespace Arena
variable (h : Arena S R r k ν)
include h

lemma room : k+2 ≤ n := h.toLarge.room (h.top.trans (first_stage h.toLarge).top)
lemma start : 2*R ≤ r := (mul_le_mul_of_nonneg_right
  (by linarith only [h.toLarge.one] : (2:ℝ) ≤ 2*n) (zero_le_one.trans h.base)).trans h.radii
lemma rad : 1 ≤ r := by linarith only [h.base,h.start]
lemma level : Level S r k := ⟨h.room,ν,h.mix⟩

lemma impossible [NeZero n] (ha : a ≤ first n) (u : a ≤ 2*k)
    (small : 10*W.card ≤ n) (cost : (T.card:ℝ) ≤ 10^36*log (n:ℝ))
    (q : ∀ x ∉ W, ∀ y ∉ W, x ≠ y → Charge ν k a S R T W x y) : False := by
  obtain ⟨D,c,e⟩ := exclude h.toLarge (by have := h.low;omega) h.top ha u q
  have l := h.toLarge.plus
  have sz : ((T ∪ D).card:ℝ) ≤ 2*10^36*log (n:ℝ) :=
    (Nat.cast_le.mpr (card_union_le T D)).trans (by
      rw [Nat.cast_add];linarith only [cost,c])
  have m : ((T ∪ D).card:ℝ)*log (n:ℝ) < volume S R :=
    (mul_le_mul_of_nonneg_right sz l.le).trans_lt (lt_of_lt_of_le
      (by linarith only [show 0 < log (n:ℝ)^2 by positivity]) h.rich)
  obtain ⟨g,hg,a,p⟩ := nontrivial_fixer (by have := h.size;omega)
    (zero_le_one.trans h.base) rfl m
  obtain ⟨x,b,c,d⟩ := outside (h.far g hg a) small
  exact e _ b _ c d ⟨g,hg,p,rfl⟩

end Arena

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotRelabel
/-! Uniform relabelling of an injective list, and comparison with sampling with replacement. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

abbrev put (x : Fin n) (P : Listing n a) : Listing n (a+1) := Fin.cons x P
abbrev move (v : Sym n) (P : Listing n a) : Listing n a := v ∘ P

lemma put_move (v : Sym n) (x : Fin n) (P : Listing n a) :
    move v (put x P) = put (v x) (move v P) := by
  funext i
  cases i using Fin.cases <;> simp [move,put]

lemma put_inj (x : Fin n) (P : Listing n a) :
    Function.Injective (put x P) ↔ x ∉ univ.image P ∧ Function.Injective P := by
  rw [Fin.cons_injective_iff]
  simp

lemma put_image (x : Fin n) (P : Listing n a) :
    univ.image (put x P) = insert x (univ.image P) := by
  ext i
  simp only [mem_image,mem_univ,true_and,mem_insert]
  change i ∈ Set.range (put x P) ↔ _
  rw [Fin.range_cons]
  rfl

lemma Good.two {P : Listing n a} (h : Good P x y W) (d : x ≠ y) :
    Function.Injective (put x (put y P)) := by
  rw [put_inj,put_inj,put_image]
  exact ⟨fun e => (mem_insert.mp e).elim d h.left,h.right,h.inj⟩

lemma move_inj_iff (v : Sym n) (P : Listing n a) :
    Function.Injective (move v P) ↔ Function.Injective P :=
  ⟨fun h => Function.Injective.of_comp h,v.injective.comp⟩

lemma move_inj (v : Sym n) : Function.Injective (move (a:=a) v) :=
  fun _ _ h => funext fun i => v.injective (congrFun h i)

variable [NeZero n]
abbrev lists (n a : ℕ) [NeZero n] := flat (Listing n a)
abbrev labels (n : ℕ) [NeZero n] := flat (Fin n)

lemma flat_put (f : Listing n (a+1) → ℝ) :
    (lists n (a+1)).mean f = (labels n).mean fun x => (lists n a).mean fun P => f (put x P) := by
  rw [← flat_change (Fin.consEquiv (fun _ : Fin (a+1) => Fin n))]
  have a := Law.uniform_pair (univ_nonempty (α:=Fin n)) (univ_nonempty (α:=Listing n a))
    (fun p => f (put p.1 p.2))
  simp only [univ_product_univ] at a
  exact a

omit [NeZero n] in
lemma relabel {P Q : Listing n a} (hp : Function.Injective P) (hq : Function.Injective Q)
    (f : Listing n a → ℝ) :
    (randomPerm n).mean (fun v => f (move v P)) =
      (randomPerm n).mean (fun v => f (move v Q)) := by
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair Q P hq hp
  have e : P = move v Q := (funext hv).symm
  rw [e]
  exact flat_shift (Equiv.mulRight v) (Equiv.mulRight v).injective (fun w => f (move w Q))

lemma orbit_identity {P : Listing n a} (hp : Function.Injective P) (f : Listing n a → ℝ) :
    (randomPerm n).mean (fun v => f (move v P)) * (lists n a).prob Function.Injective =
      (lists n a).mean (fun Q => bit (Function.Injective Q)*f Q) := by
  let G (Q : Listing n a) := bit (Function.Injective Q)*f Q
  rw [Law.prob,←Law.scale]
  calc
    _ = (lists n a).mean (fun Q => (randomPerm n).mean (fun v => G (move v Q))) := by
      apply Law.congr
      intro Q _
      simp only [G,move_inj_iff,Law.scale]
      by_cases h : Function.Injective Q
      · rw [bit_yes h,one_mul,mul_one,relabel hp h]
      rw [bit_no h,zero_mul,mul_zero]
    _ = _ := by
      rw [Law.swap]
      simp_rw [show ∀ v : Sym n, (lists n a).mean (fun Q => G (move v Q)) =
        (lists n a).mean G from fun v => flat_shift _ (move_inj v) G]
      exact Law.const _ _

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotResample
/-! Tensorisation of mean absolute deviation on all lists by a coordinate path. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable [NeZero n]

def deviation {X : Type} {U : Finset X} (μ : Law U) (g : X → ℝ) :=
  μ.mean fun x => |g x-μ.mean g|

def osc {X : Type} {U : Finset X} (μ : Law U) (g : X → ℝ) :=
  μ.mean fun x => μ.mean fun y => |g x-g y|

lemma mean_abs {X : Type} {U : Finset X} (μ : Law U) (g : X → ℝ) :
    |μ.mean g| ≤ μ.mean fun x => |g x| := by
  rw [abs_le]
  constructor
  · rw [neg_le_iff_add_nonneg,←Law.mean_add]
    exact μ.lower _ _ (fun x _ => by linarith only [neg_le_abs (g x)])
  exact μ.mono (fun _ _ => le_abs_self _)

lemma deviation_osc {X : Type} {U : Finset X} (μ : Law U) (g : X → ℝ) :
    deviation μ g ≤ osc μ g := by
  apply μ.mono
  intro x _
  have h := mean_abs μ (fun y => g x-g y)
  rw [Law.mean_sub,Law.const] at h
  exact h

def mixList (P Q : Listing n a) (j : ℕ) : Listing n a :=
  fun i => if i.val < j then Q i else P i

def mixBoth (j : ℕ) (u : Listing n a × Listing n a) :=
  (mixList u.1 u.2 j,mixList u.2 u.1 j)

omit [NeZero n] in
lemma mixBoth_inj (j : ℕ) : Function.Injective (mixBoth (a:=a) (n:=n) j) := by
  apply Function.Involutive.injective
  rintro ⟨P,Q⟩
  ext i <;> by_cases b : i.val < j <;> simp [mixBoth,mixList,b]

def diff (g : Listing n a → ℝ) (i : Fin a) (P : Listing n a) (x y : Fin n) :=
  |g (Function.update P i x)-g (Function.update P i y)|

def resample (g : Listing n a → ℝ) (i : Fin a) :=
  (labels n).mean fun x => (labels n).mean fun y => (lists n a).mean fun P => diff g i P x y

omit [NeZero n] in
lemma mix_next (i : Fin a) (P Q : Listing n a) :
    mixList P Q (i.val+1) = Function.update (mixList P Q i.val) i (mixList Q P i.val i) := by
  ext j
  by_cases e : j = i
  · simp [e,mixList]
  rw [Function.update_of_ne e]
  have h : j.val ≠ i.val := fun c => e (Fin.ext c)
  simp only [mixList,show (j.val < i.val+1) ↔ (j.val < i.val) by omega]

lemma step_mean (g : Listing n a → ℝ) (i : Fin a) :
    (lists n a).mean (fun P => (lists n a).mean fun Q =>
      |g (mixList P Q i.val)-g (mixList P Q (i.val+1))|) = resample g i := by
  simp_rw [mix_next]
  refine (flat_pair _ (mixBoth_inj i.val)
    (fun P Q : Listing n a => |g P-g (Function.update P i (Q i))|)).trans ?_
  have e (P : Listing n a) := flat_coordinate i (fun y => |g P-g (Function.update P i y)|)
  simp_rw [e]
  rw [← flat_fresh i]
  simp only [Function.update_idem]
  rw [Law.swap _ (labels n)]
  unfold resample
  apply Law.congr
  intro x _
  exact Law.swap _ _ _

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotPath
/-! Controlling the whole list by single-coordinate resampling. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable [NeZero n]

lemma tensor (g : Listing n a → ℝ) {c : ℝ}
    (h : ∀ i, resample g i ≤ c) : osc (lists n a) g ≤ a*c := by
  let ν := lists n a
  let f (j : ℕ) (P Q : Listing n a) := g (mixList P Q j)
  let d (j : ℕ) (P Q : Listing n a) := |f j P Q-f (j+1) P Q|
  have w (P Q : Listing n a) : |g P - g Q| ≤ ∑ j ∈ range a, d j P Q := by
    have p : mixList P Q 0 = P := by funext i;simp [mixList]
    have q : mixList P Q a = Q := by funext i;simp [mixList]
    have e := abs_sum_le_sum_abs (fun j => f j P Q - f (j+1) P Q) (range a)
    rw [sum_range_sub' (fun j => f j P Q)] at e
    simpa only [f,p,q] using e
  refine (ν.mono (g:=fun P => ν.mean fun Q => ∑ j ∈ range a, d j P Q)
    (fun P _ => ν.mono (fun Q _ => w P Q))).trans ?_
  simp_rw [Law.linear_sum _ (range a)]
  have u := sum_le_card_nsmul (range a) (fun j => ν.mean fun P => ν.mean fun Q => d j P Q)
    c (fun j hj => (step_mean g ⟨j,mem_range.mp hj⟩).le.trans (h _))
  rwa [card_range,nsmul_eq_mul] at u

def unroll (F : Listing n a → Fin n → Fin n → ℝ) (P : Listing n (a+2)) :=
  F (Fin.tail (Fin.tail P)) (P 0) (P (Fin.succ 0))

omit [NeZero n] in
@[simp] lemma unroll_put (F : Listing n a → Fin n → Fin n → ℝ) (P : Listing n a) (x y : Fin n) :
    unroll F (put x (put y P)) = F P x y := by simp [unroll,put]

lemma unroll_mean (F : Listing n a → Fin n → Fin n → ℝ) :
    (lists n (a+2)).mean (unroll F) =
      (labels n).mean fun x => (labels n).mean fun y => (lists n a).mean fun P => F P x y := by
  rw [flat_put]
  simp_rw [flat_put (a:=a),unroll_put]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotUnary
/-! A bounded one-coordinate test and its comparison mean. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable [NeZero n]

lemma relabel_lower {P : Listing n a} (hp : Function.Injective P)
    (f : Listing n a → ℝ) (h : ∀ Q, f Q ∈ Set.Icc (0:ℝ) 1) :
    (lists n a).mean f ≤ (randomPerm n).mean (fun v => f (move v P)) +
      (a:ℝ)^2*(n:ℝ)⁻¹ := by
  let ν := lists n a
  have e := noninjective n (Fin a)
  rw [Fintype.card_fin] at e
  have p : 0 ≤ (randomPerm n).mean (fun v => f (move v P)) :=
    Law.lower _ _ _ fun _ _ => (h _).1
  refine le_trans ?_ (add_le_add (mul_le_of_le_one_right p (ν.prob_le_one Function.Injective)) e)
  rw [orbit_identity hp,Law.prob,←Law.mean_add]
  apply Law.mono
  intro Q _
  by_cases b : Function.Injective Q
  · rw [bit_yes b,bit_no (not_not.mpr b),one_mul,add_zero]
  rw [bit_no b,bit_yes b,zero_mul,zero_add]
  exact (h _).2

def unary (g : Listing n a → ℝ) (i : Fin a) (x y : Fin n) (ε : ℝ) : Test n a :=
  fun P v => diff g i (move v P) (v x) (v y) - ε

omit [NeZero n] in
lemma diff_unit {g : Listing n a → ℝ} (b : ∀ P, g P ∈ Set.Icc (0:ℝ) 1)
    (i : Fin a) (P : Listing n a) (x y : Fin n) :
    diff g i P x y ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨l,u⟩ := b (Function.update P i x)
  obtain ⟨l',u'⟩ := b (Function.update P i y)
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma unary_ref {g : Listing n a → ℝ} (b : ∀ P, g P ∈ Set.Icc (0:ℝ) 1)
    (i : Fin a) {P : Listing n a} (h : Good P x y W) (d : x ≠ y) :
    resample g i ≤ (randomPerm n).mean (unary g i x y ε P) + ε +
      ((a:ℝ)+2)^2*(n:ℝ)⁻¹ := by
  have e := relabel_lower (h.two d) (unroll (diff g i))
    (fun _ => diff_unit b i _ _ _)
  rw [unroll_mean] at e
  simp only [put_move,unroll_put,Nat.cast_add,add_assoc,one_add_one_eq_two] at e
  unfold unary
  rw [Law.mean_sub,Law.const,sub_add_cancel]
  exact e

lemma probe_of_one {F : Test n a} (b : ∀ P v, |F P v| ≤ 1)
    (c : Controlled μ F k 1) : Probe μ k F := by
  have w {U : Type} {D : Finset U} (ν : Law D) (v : U → Sym n) :
      cost2 F ν v ≤ (2:ℝ)^k := by
    refine le_trans ?_ (one_le_pow₀ (by norm_num))
    apply Law.cap
    intro P _
    apply Law.cap
    intro z _
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (b P (v z)) 2
  exact ⟨c.weaken (one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.one_le : 1 ≤ n))),w μ _,w _ _⟩

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotStability
/-! Simultaneous pinning bounds the absolute deviation of a nearly invariant function. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot

def Stable (S : Finset (A n)) (r ε : ℝ) (g : Listing n a → ℝ) :=
  ∀ w ∈ ball S (3*r), ∀ P, |g P - g (move w.val P)| ≤ ε

lemma stable_unary {g : Listing n a → ℝ} (e : Stable S r ε g) (hr : 0 ≤ r)
    (u : 0 ≤ R) (c : 2*R ≤ r) (i : Fin a) (P : Listing n a)
    (m : Edge S R (T ∪ univ.image P) x y) (v : A n) (hv : v ∈ ball S r) :
    unary g i x y ε P v.val ≤ 0 := by
  obtain ⟨w,hw,p,z⟩ := m
  let h := v*w*v⁻¹
  have d : h ∈ ball S (3*r) :=
    ball_mono (by linarith only [c] : 2*R+2*r ≤ 3*r)
      (conjugate_length (by positivity) hr hw hv)
  have s (j : Fin n) : h.val (v.val j) = v.val (w.val j) := by
    change v.val (w.val (v.val.symm (v.val j))) = _
    rw [Equiv.symm_apply_apply]
  have l : move h.val (move v.val P) = move v.val P := by
    funext j
    exact (s (P j)).trans (congrArg v.val (p _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ j)))))
  apply sub_nonpos.mpr
  have f := e _ d (Function.update (move v.val P) i (v.val x))
  unfold move at l f
  rw [Function.comp_update,l,s,z] at f
  exact f

variable [NeZero n] {ν : Law (ball S r)} {g : Listing n a → ℝ}

lemma Arena.unary_probe (h : Arena S R r k ν) (b : ∀ P, g P ∈ Set.Icc (0:ℝ) 1)
    (q : ε ∈ Set.Icc (0:ℝ) 1) (i : Fin a) (x y : Fin n) :
    Probe ν k (unary g i x y ε) := by
  have u : Uses (unary g i x y ε) {x,y} := by
    intro P Q v w p t
    unfold unary
    rw [show move v P = move w Q from funext p,t _ (by simp : x ∈ ({x,y} : Finset _)),
      t _ (by simp : y ∈ ({x,y} : Finset _))]
  have c : ({x,y} : Finset _).card ≤ 6 :=
    (card_insert_le x {y}).trans (by simp)
  have f (P : Listing n a) (v : Sym n) : |unary g i x y ε P v| ≤ 1 := by
    obtain ⟨v₁,v₂⟩ := diff_unit b i (move v P) (v x) (v y)
    unfold unary
    exact abs_le.mpr ⟨by linarith only [v₁,q.2],by linarith only [v₂,q.1]⟩
  exact probe_of_one f (u.control c h.room h.mix f)

lemma Arena.osc (h : Arena S R r k ν) (ha : a ≤ first n) (u : a ≤ 2*k)
    (b : ∀ P, g P ∈ Set.Icc (0:ℝ) 1) (q : ε ∈ Set.Icc (0:ℝ) 1) (e : Stable S r ε g) :
    Slot.osc (lists n a) g ≤ a*(((2:ℝ)^k)⁻¹ + ε + ((a:ℝ)+2)^2*(n:ℝ)⁻¹) := by
  apply tensor
  intro i
  by_contra! d
  refine h.impossible ha u (W:=∅) (T:=∅) (by simp)
    (by rw [card_empty,Nat.cast_zero];have := h.toLarge.plus;positivity) ?_
  intro x _ y _ xy
  refine ⟨unary g i x y ε,h.unary_probe b q _ _ _,?_⟩
  intro P t
  exact ⟨by linarith only [d,unary_ref (ε:=ε) b i t xy],
    stable_unary e (zero_le_one.trans h.rad) (zero_le_one.trans h.base) h.start i P⟩

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotScale
/-! Uniform units for the logarithmic bootstrap. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def scale (n : ℕ) := exp (1000 * height n)
def width (j : ℕ) := (j:ℝ)+1000
def spread (j : ℕ) := exp (80 * width j)
def Late (n k : ℕ) := 10^9 * height n ≤ k

structure Window (S : Finset (A n)) (R r : ℝ) (k j : ℕ) (ν : Law (ball S r)) : Prop
    extends Arena S R r k ν where
  narrow : (j:ℝ) ≤ height n+1
  ratio : 100000*j ≤ k

lemma scale_pos (n : ℕ) : 0 < scale n := exp_pos _
lemma log_scale (n : ℕ) : log (scale n) = 1000 * height n := log_exp _
lemma width_low (j : ℕ) : 1000 ≤ width j := by unfold width;linarith only [Nat.cast_nonneg (α:=ℝ) j]
lemma spread_pos (j : ℕ) : 0 < spread j := exp_pos _
lemma log_spread (j : ℕ) : log (spread j) = 80*width j := log_exp _
lemma spread_low (j : ℕ) : 10000 ≤ spread j :=
  (by linarith only [width_low j] : (10000:ℝ) ≤ 80*width j+1).trans (add_one_le_exp _)

namespace Window
variable (h : Window S R r k j ν)
include h

lemma unit : 10^6 ≤ scale n := (by linarith only [h.big] :
  (10:ℝ)^6 ≤ 1000*height n+1).trans (add_one_le_exp _)
lemma unit_one : 1 ≤ scale n := by linarith only [h.unit]

lemma scale_le (ha : a ≤ 100000) : scale n ^ a ≤ n := by
  have u := scale_pos n
  rw [←log_le_log_iff (by positivity) h.toLarge.pos,Real.log_pow,log_scale]
  have b : (a:ℝ) ≤ 100000 := by exact_mod_cast ha
  linarith only [mul_le_mul_of_nonneg_right b (zero_le_one.trans (height_one n)),height_small h.toLarge]

lemma arity (ha : a ≤ first n) : (a:ℝ) + 2 ≤ scale n := by
  have y := h.toLarge.plus
  have u := scale_pos n
  have l := (Nat.cast_le.mpr (ha.trans (first_stage h.toLarge).top)).trans h.toLarge.start_le
  have e : log (n:ℝ)^6 ≤ scale n := by
    rw [←log_le_log_iff (by positivity) u,Real.log_pow,log_scale,Nat.cast_ofNat]
    linarith only [h.big,height_log n]
  linarith only [l,e,one_le_pow₀ (by linarith only [h.toLarge.L] : 1 ≤ log (n:ℝ)) (n:=5),
    mul_le_mul_of_nonneg_right h.toLarge.L (show 0 ≤ log (n:ℝ)^5 by positivity)]

lemma wide : width j ≤ 2 * height n := by
  unfold width
  linarith only [h.big,h.narrow]

lemma budget : 900*width j ≤ (k:ℝ) := by
  unfold width
  have r : 100000*(j:ℝ) ≤ k := by exact_mod_cast h.ratio
  have u : 1000000 ≤ (k:ℝ) := by exact_mod_cast h.low
  linarith only [u,r]

lemma spread_le : spread j ≤ scale n := by
  rw [←log_le_log_iff (spread_pos j) (scale_pos n),log_spread,log_scale]
  linarith only [h.wide,h.big]

lemma wide_scale : exp (400 * width j) ≤ scale n :=
  exp_le_exp.mpr (by linarith only [h.wide,h.big])

omit h in
lemma two_pow (lc : Late n k) : scale n ^ 10000 ≤ (2:ℝ)^k := by
  have u := scale_pos n
  rw [←log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,log_scale]
  unfold Late at lc
  push_cast
  linarith only [lc,mul_le_mul_of_nonneg_left Lengths.log_two_low (Nat.cast_nonneg (α:=ℝ) k),
    Nat.cast_nonneg (α:=ℝ) k]

end Window

end Babai.Alt.Slot
end
